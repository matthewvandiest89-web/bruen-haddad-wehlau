import BHW.Mid.Cert
import BHW.Mid.Digits

/-! # Soundness of the packed weight tables -/

open Finset

namespace BHW

theorem pk_eq (Y : ℤ) : ∀ (n : ℕ) (l : List ℤ), l.length ≤ n → pk Y l = ∑ i ∈ range n, l.getD i 0 * Y ^ i
  | n, [], _ => by simp [pk]
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: l, h => by
    rw [pk, pk_eq Y n l (by simpa using h), sum_range_succ', mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]; congr 1
    exact sum_congr rfl fun i _ => by ring

/-- `Σ f i j Y^(i + 19 j)`. -/
def dbl (f : ℕ → ℕ → ℤ) : ℤ := ∑ i ∈ range 19, ∑ j ∈ range 19, f i j * (Y1 ^ i * Y2 ^ j)

theorem pk_mul {a b : List ℤ} (ha : a.length ≤ 19) (hb : b.length ≤ 19) :
    pk Y1 a * pk Y2 b = dbl fun i j => a.getD i 0 * b.getD j 0 := by
  rw [pk_eq _ 19 a ha, pk_eq _ 19 b hb, sum_mul_sum, dbl]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem dbl_add (f g : ℕ → ℕ → ℤ) : dbl f + dbl g = dbl fun i j => f i j + g i j := by
  simp only [dbl, ← sum_add_distrib, add_mul]

theorem dbl_mul (c : ℤ) (f : ℕ → ℕ → ℤ) : c * dbl f = dbl fun i j => c * f i j := by
  simp only [dbl, mul_sum, mul_assoc]

theorem dbl_congr {f g : ℕ → ℕ → ℤ} (h : ∀ i < 19, ∀ j < 19, f i j = g i j) : dbl f = dbl g :=
  sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
    rw [h i (mem_range.1 hi) j (mem_range.1 hj)]

theorem pg_eq : ∀ (L : List (List ℤ)), (∀ c ∈ L, c.length ≤ 19) → pg L = dbl (gram L)
  | [], _ => by simp [pg, dbl, gram]
  | c :: L, h => by
    rw [pg, pg_eq L fun c hc => h c (by simp [hc]), pk_mul (h c (by simp)) (h c (by simp)), dbl_add]
    exact dbl_congr fun i _ j _ => by simp [gram]

theorem ones_getD : ∀ i < 19, ones.getD i 0 = 1 := by decide

theorem getD_sq (l : List ℤ) (i : ℕ) : (l.map fun x => x * x).getD i 0 = l.getD i 0 * l.getD i 0 := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  · rw [List.getD_eq_default _ _ (not_lt.1 hi), List.getD_eq_default _ _ (by simpa using hi)]; rfl

theorem pd1_eq : ∀ (L : List (List ℤ)), (∀ c ∈ L, c.length ≤ 19) →
    pd Y1 L * pk Y2 ones = dbl fun i _ => gram L i i
  | [], _ => by simp [pd, dbl, gram]
  | c :: L, h => by
    rw [pd, add_mul, pd1_eq L fun c hc => h c (by simp [hc]),
      pk_mul (by simpa using h c (by simp)) (by simp [ones]), dbl_add]
    exact dbl_congr fun i _ j hj => by rw [ones_getD j hj, getD_sq]; simp [gram]

theorem pd2_eq : ∀ (L : List (List ℤ)), (∀ c ∈ L, c.length ≤ 19) →
    pk Y1 ones * pd Y2 L = dbl fun _ j => gram L j j
  | [], _ => by simp [pd, dbl, gram]
  | c :: L, h => by
    rw [pd, mul_add, pd2_eq L fun c hc => h c (by simp [hc]),
      pk_mul (by simp [ones]) (by simpa using h c (by simp)), dbl_add]
    exact dbl_congr fun i hi j _ => by rw [ones_getD i hi, getD_sq]; simp [gram]

theorem ones_eq : (OFF : ℤ) * (pk Y1 ones * pk Y2 ones) = dbl fun _ _ => OFF := by
  rw [pk_mul (by simp [ones]) (by simp [ones]), dbl_mul]
  exact dbl_congr fun i hi j hj => by rw [ones_getD i hi, ones_getD j hj]; ring

theorem sum_range_mul (n : ℕ) (f : ℕ → ℤ) : ∀ M, ∑ x ∈ range (n * M), f x
    = ∑ j ∈ range M, ∑ i ∈ range n, f (n * j + i)
  | 0 => by simp
  | M + 1 => by rw [Nat.mul_succ, sum_range_add, sum_range_mul n f M, sum_range_succ]

/-- Digits of a packed table. -/
theorem dbl_digit {f : ℕ → ℕ → ℤ} (h0 : ∀ i j, 0 ≤ f i j) (h1 : ∀ i j, f i j < 2 ^ 81) {i j : ℕ}
    (hi : i < 19) (hj : j < 19) :
    (((dbl f).toNat >>> (81 * (19 * j + i)) % 2 ^ 81 : ℕ) : ℤ) = f i j := by
  have e : dbl f = (num (2 ^ 81) (fun x => (f (x % 19) (x / 19)).toNat) 361 : ℕ) := by
    rw [num, Nat.cast_sum, show 361 = 19 * 19 from rfl, sum_range_mul, dbl, sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [Nat.cast_mul, show (19 * j + i) % 19 = i by omega, show (19 * j + i) / 19 = j by omega,
      Int.toNat_of_nonneg (h0 i j), pow_add, pow_mul, Y1, Y2]
    have hY : ((2 : ℤ) ^ 1539) = (2 ^ 81) ^ 19 := by rw [← pow_mul]
    simp only [hY, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    generalize (2 : ℤ) ^ 81 = B
    ring
  rw [e, Int.toNat_natCast, Nat.shiftRight_eq_div_pow, pow_mul, num_digit _ (by omega),
    show (19 * j + i) % 19 = i by omega, show (19 * j + i) / 19 = j by omega,
    Int.toNat_of_nonneg (h0 i j)]
  intro x
  have := h1 (x % 19) (x / 19)
  rw [Int.toNat_lt (h0 _ _)]; exact_mod_cast this

/-! ### Bounds -/

def okC (L : List (List ℤ)) : Prop := L.length ≤ 19 ∧ ∀ c ∈ L, c.length ≤ 19 ∧ ∀ x ∈ c, x.natAbs ≤ 2 ^ 25

theorem okL_spec {L : List (List (List ℤ))} (h : okL L = true) (t : ℕ) : okC (L.getD t []) := by
  by_cases ht : t < L.length
  · have := List.all_eq_true.1 h _ (List.getElem_mem ht)
    rw [List.getD_eq_getElem _ _ ht]
    unfold okC
    simpa only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] using this
  · rw [List.getD_eq_default _ _ (not_lt.1 ht)]
    exact ⟨by simp, by simp⟩

theorem getD_le {c : List ℤ} (h : ∀ x ∈ c, x.natAbs ≤ 2 ^ 25) (i : ℕ) : |c.getD i 0| ≤ 2 ^ 25 := by
  by_cases hi : i < c.length
  · rw [List.getD_eq_getElem _ _ hi]
    have := h _ (List.getElem_mem hi)
    rw [Int.abs_eq_natAbs]; exact_mod_cast this
  · rw [List.getD_eq_default _ _ (not_lt.1 hi)]; simp

theorem gram_le {L : List (List ℤ)} (h : okC L) (i j : ℕ) : |gram L i j| ≤ 19 * 2 ^ 50 := by
  have key : ∀ L : List (List ℤ), (∀ c ∈ L, ∀ x ∈ c, x.natAbs ≤ 2 ^ 25) →
      |gram L i j| ≤ L.length * 2 ^ 50 := by
    intro L
    induction L with
    | nil => intro _; simp [gram]
    | cons c L ih =>
      intro h
      have h1 := ih fun c hc => h c (by simp [hc])
      have h2 := getD_le (h c (by simp)) i
      have h3 := getD_le (h c (by simp)) j
      have h4 : |c.getD i 0 * c.getD j 0| ≤ 2 ^ 25 * 2 ^ 25 := by
        rw [abs_mul]; exact mul_le_mul h2 h3 (abs_nonneg _) (by norm_num)
      have h5 : gram (c :: L) i j = c.getD i 0 * c.getD j 0 + gram L i j := by simp [gram]
      rw [h5, List.length_cons]; push_cast
      refine (abs_add_le _ _).trans ?_
      norm_num at *; linarith
  refine (key L fun c hc => (h.2 c hc).2).trans ?_
  have : (L.length : ℤ) ≤ 19 := by exact_mod_cast h.1
  nlinarith

structure CellOK (C : Cell) : Prop where
  okF : okL C.LF = true
  okG : okL C.LL = true
  hp : C.pb ≤ 300

theorem wt_le {C : Cell} (hC : CellOK C) {p : ℕ} (hp : p ≤ 300) (t i j : ℕ) : |wt C p t i j| < 2 ^ 80 := by
  have a := abs_le.1 (gram_le (okL_spec hC.okF t) i j)
  have b := abs_le.1 (gram_le (okL_spec hC.okG t) i j)
  have c := abs_le.1 (gram_le (okL_spec hC.okG t) i i)
  have d := abs_le.1 (gram_le (okL_spec hC.okG t) j j)
  have hp' : (p : ℤ) ≤ 300 := by exact_mod_cast hp
  have hp0 : (0 : ℤ) ≤ p := by positivity
  unfold wt
  generalize gram (C.LF.getD t []) i j = x at *
  generalize gram (C.LL.getD t []) i j = y at *
  generalize gram (C.LL.getD t []) i i = z at *
  generalize gram (C.LL.getD t []) j j = w at *
  rw [abs_lt]
  norm_num at *
  constructor <;> nlinarith

theorem gt_le {C : Cell} (hC : CellOK C) (t i j : ℕ) : |gt C t i j| < 2 ^ 80 := by
  have b := abs_le.1 (gram_le (okL_spec hC.okG t) i j)
  unfold gt
  rw [abs_lt]
  norm_num at *
  constructor <;> linarith

/-- Weights as functions of the position. -/
def wq (C : Cell) (p : ℤ) (q : ℕ) : ℤ := wt C p (q / 361) (q % 361 % 19) (q % 361 / 19)
def gq (C : Cell) (q : ℕ) : ℤ := gt C (q / 361) (q % 361 % 19) (q % 361 / 19)

theorem tabs_getD (f : ℕ → ℕ) {t : ℕ} (ht : t < 11) : (tabs f).getD t 0 = f t := by
  rw [tabs, List.getD_eq_getElem _ _ (by simpa using ht)]; simp

theorem look_eq {T : ℕ → ℕ} {f : ℕ → ℕ → ℕ → ℤ} (hT : ∀ t, T t = (dbl fun i j => OFF + f t i j).toNat)
    (hf : ∀ t i j, |f t i j| < 2 ^ 80) {q : ℕ} (hq : q < 3971) :
    (look (tabs T) q : ℤ) = OFF + f (q / 361) (q % 361 % 19) (q % 361 / 19) := by
  have hO : (OFF : ℤ) = 2 ^ 80 := by unfold OFF; norm_num
  have h := dbl_digit (f := fun i j => OFF + f (q / 361) i j)
    (fun i j => by have := (abs_lt.1 (hf (q / 361) i j)).1; rw [hO]; linarith)
    (fun i j => by have := (abs_lt.1 (hf (q / 361) i j)).2; rw [hO]; norm_num at *; linarith)
    (i := q % 361 % 19) (j := q % 361 / 19) (by omega) (by omega)
  rw [show 19 * (q % 361 / 19) + q % 361 % 19 = q % 361 by omega] at h
  rw [look, tabs_getD _ (by omega), hT]
  exact h

theorem lookW {C : Cell} (hC : CellOK C) {p : ℕ} (hp : p ≤ 300) {q : ℕ} (hq : q < 3971) :
    (look (tabs fun t => tabW (C.LF.getD t []) (C.LL.getD t []) p) q : ℤ) = OFF + wq C p q := by
  refine look_eq (f := wt C p) (fun t => ?_) (wt_le hC hp) hq
  have h1 := fun c hc => ((okL_spec hC.okF t).2 c hc).1
  have h2 := fun c hc => ((okL_spec hC.okG t).2 c hc).1
  rw [tabW, ones_eq, pg_eq _ h1, pg_eq _ h2, pd1_eq _ h2, pd2_eq _ h2]
  simp only [dbl_add, dbl_mul]
  congr 1
  exact dbl_congr fun i _ j _ => by unfold wt; ring

theorem lookG {C : Cell} (hC : CellOK C) {q : ℕ} (hq : q < 3971) :
    (look (tabs fun t => tabG (C.LL.getD t [])) q : ℤ) = OFF + gq C q := by
  refine look_eq (f := gt C) (fun t => ?_) (gt_le hC) hq
  have h2 := fun c hc => ((okL_spec hC.okG t).2 c hc).1
  rw [tabG, ones_eq, pg_eq _ h2]
  simp only [dbl_add, dbl_mul]
  rfl

theorem pairSum_eq {T G : List ℕ} {w g : ℕ → ℤ} (hT : ∀ q < 3971, (look T q : ℤ) = OFF + w q)
    (hG : ∀ q < 3971, (look G q : ℤ) = OFF + g q) : ∀ (l : List ℕ) (s : ℕ), (∀ e ∈ l, eP e < 3971) →
    (pairSum T G l s : ℤ) = s + wL w g (l.map ent) + OFF * szL (l.map ent)
  | [], s, _ => by simp [pairSum, wL, szL]
  | e :: l, s, h => by
    rw [pairSum, pairSum_eq hT hG l _ fun e he => h e (by simp [he])]
    push_cast
    rw [hT _ (h e (by simp)), hG _ (h e (by simp))]
    simp only [wL, szL, List.map_cons, List.sum_cons, ent]; push_cast; ring

/-- If `neg1` succeeds, the certificate is negative. -/
theorem neg1_spec {C : Cell} {p : ℕ} {T G : List ℕ} {P : ℕ} {z : List ℕ} {w g : ℕ → ℤ}
    (hT : ∀ q < 3971, (look T q : ℤ) = OFF + w q) (hG : ∀ q < 3971, (look G q : ℤ) = OFF + g q)
    (hP : ∀ e ∈ unp 400 P, eP e < 3971) (h : neg1 C p T G P z = true) :
    wL w g ((unp 400 P).map ent) + rest C p z < 0 := by
  have h := of_decide_eq_true h
  rw [pairSum_eq hT hG _ 0 hP, tots_eq, zero_add] at h
  push_cast at h; linarith

theorem chk3_spec {C : Cell} {Ta Tb G : List ℕ} : ∀ {l : List (ℕ × List ℕ)}, chk3 C Ta Tb G l = true →
    ∀ x ∈ l, neg1 C C.pa Ta G x.1 x.2 = true ∧ neg1 C C.pb Tb G x.1 x.2 = true
  | [], _, x, hx => by simp at hx
  | (P, z) :: l, h, x, hx => by
    rw [chk3, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact chk3_spec h.2 x hx

/-- The certificate `C` is negative at both ends for the cap with data `x`. -/
theorem chkC_spec {C : Cell} (hC : CellOK C) (hab : C.pa ≤ C.pb) {l : List (ℕ × List ℕ)}
    (h : chkC C l = true) {x : ℕ × List ℕ} (hx : x ∈ l) {H : ℕ} (hH : H < 2 ^ 64)
    (h1 : chk1 H x.1 = true) :
    wL (wq C C.pa) (gq C) ((masks H).flatMap trip) + rest C C.pa x.2 < 0 ∧
      wL (wq C C.pb) (gq C) ((masks H).flatMap trip) + rest C C.pb x.2 < 0 := by
  obtain ⟨n1, n2⟩ := chk3_spec h x hx
  have hb := hC.hp
  constructor
  · rw [(chk1_spec hH h1 _ _).1]
    exact neg1_spec (fun q hq => lookW hC (hab.trans hb) hq) (fun q hq => lookG hC hq) (chk1_spec hH h1 0 0).2 n1
  · rw [(chk1_spec hH h1 _ _).1]
    exact neg1_spec (fun q hq => lookW hC hb hq) (fun q hq => lookG hC hq) (chk1_spec hH h1 0 0).2 n2

end BHW
