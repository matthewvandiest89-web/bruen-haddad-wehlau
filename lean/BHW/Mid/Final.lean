import BHW.Mid.Weights
import BHW.Mid.Moment
import BHW.Mid.ZeroCheck

/-! # One certificate excludes all caps with density in its cell -/

open Finset Matrix

namespace BHW
variable {k : ℕ}

theorem gram_symm (L : List (List ℤ)) (i j : ℕ) : gram L i j = gram L j i := by
  unfold gram; congr 1; exact List.map_congr_left fun c _ => mul_comm _ _

/-- The weight for real `p`. -/
noncomputable def wR (C : Cell) (p : ℝ) (t i j : ℕ) : ℝ :=
  1000 * (gram (C.LF.getD t []) i j : ℝ) + (2000 - 32 * p) * (gram (C.LL.getD t []) i j : ℝ) +
    (8 * p - 1000) * ((gram (C.LL.getD t []) i i : ℝ) + (gram (C.LL.getD t []) j j : ℝ))

theorem wR_int (C : Cell) (p : ℕ) (t i j : ℕ) : wR C p t i j = (wt C p t i j : ℝ) := by
  unfold wR wt; push_cast; ring

def fI (f f' : Flag) : ℕ := loc (tI f.1) f'.2.1 f'.2.2

/-- The pair function of a certificate. -/
noncomputable def Gp (C : Cell) (p : ℝ) (f f' : Flag) (n : ℕ) : ℝ :=
  wR C p (tI f.1) (fI f f) (fI f f') + (gt C (tI f.1) (fI f f) (fI f f') : ℝ) * n

/-- The part of a certificate that does not come from pairs of flags. -/
noncomputable def rR (C : Cell) (p n z4 z5 z6 z7 : ℝ) : ℝ :=
  C.m.getD 0 0 * (8000 * 0 + (8 * p - 1000) * (2222080 * n)) +
  C.m.getD 1 0 * (8000 * (14336 * z4) + (8 * p - 1000) * 0) +
  C.m.getD 2 0 * (8000 * (1280 * z5) + (8 * p - 1000) * (14336 * z4)) +
  C.m.getD 3 0 * (8000 * (160 * z6) + (8 * p - 1000) * (1280 * z5)) +
  C.m.getD 4 0 * (8000 * (35 * z7) + (8 * p - 1000) * (160 * z6)) +
  1000 * n * (C.y0 + C.y1 * p) + C.u + C.v * p

theorem rR_int (C : Cell) (p : ℕ) (z : List ℕ) : (rest C p z : ℝ) =
    rR C p (z.getD 0 0 : ℕ) (z.getD 1 0 : ℕ) (z.getD 2 0 : ℕ) (z.getD 3 0 : ℕ) (z.getD 4 0 : ℕ) := by
  unfold rest rR; push_cast; ring

/-! ### Positivity -/

theorem list_pos {α : Type*} (L : List α) (h : α → V k → V k → ℝ)
    (h0 : ∀ c ∈ L, 0 ≤ ∑ y, ∑ w, h c y w) : 0 ≤ ∑ y, ∑ w, (L.map fun c => h c y w).sum := by
  induction L with
  | nil => simp
  | cons c L ih =>
    simp only [List.map_cons, List.sum_cons, sum_add_distrib]
    exact add_nonneg (h0 c (by simp)) (ih fun c hc => h0 c (by simp [hc]))

theorem gram_cast (L : List (List ℤ)) (i j : ℕ) :
    (gram L i j : ℝ) = (L.map fun c => (c.getD i 0 : ℝ) * (c.getD j 0 : ℝ)).sum := by
  unfold gram; push_cast [List.map_map]; congr 1
  exact List.map_congr_left fun c _ => by simp

theorem Gp_pos (C : Cell) (S : Finset (V k)) (p : ℝ) (hp : (#S : ℝ) = p / 1000 * 2 ^ k) (hp0 : 125 ≤ p)
    (hs : ∀ a : V k, a ≠ 0 → 2 ^ k ≤ 16 * sec S a) (r : Fin 4 → V k) :
    0 ≤ ∑ y, ∑ w, pv (Gp C p) S r y w := by
  set t := tI (en (sl S r 0) (sl S r 0)) with ht
  let φ : List ℤ → Flag → ℝ := fun c f => c.getD (loc t f.2.1 f.2.2) 0
  have e : ∀ y w, pv (Gp C p) S r y w =
      1000 * ((C.LF.getD t []).map fun c => φ c (fl S r y) * φ c (fl S r w)).sum +
      1000 * ((C.LL.getD t []).map fun c => φ c (fl S r y) * φ c (fl S r w) *
        (#(sl S r (y + w)) + 2 - 32 * (p / 1000)) + (8 * (p / 1000) - 1) *
          (φ c (fl S r y) ^ 2 + φ c (fl S r w) ^ 2)).sum := by
    intro y w
    have h1 : ∀ v, tI (fl S r v).1 = t := fun v => rfl
    simp only [pv, Gp, wR, gt, fI, h1]
    push_cast
    simp only [gram_cast]
    generalize C.LL.getD t [] = L
    have h2 : ∀ L : List (List ℤ), (L.map fun c => φ c (fl S r y) * φ c (fl S r w) *
        ((#(sl S r (y + w)) : ℝ) + 2 - 32 * (p / 1000)) + (8 * (p / 1000) - 1) *
          (φ c (fl S r y) ^ 2 + φ c (fl S r w) ^ 2)).sum =
        ((#(sl S r (y + w)) : ℝ) + 2 - 32 * (p / 1000)) * (L.map fun c => φ c (fl S r y) * φ c (fl S r w)).sum
        + (8 * (p / 1000) - 1) * ((L.map fun c => φ c (fl S r y) * φ c (fl S r y)).sum +
          (L.map fun c => φ c (fl S r w) * φ c (fl S r w)).sum) := by
      intro L
      induction L with
      | nil => simp
      | cons c L ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [h2]
    simp only [φ]
    ring
  simp only [e, sum_add_distrib, ← mul_sum]
  have h1 := list_pos (C.LF.getD t []) (fun c y w => φ c (fl S r y) * φ c (fl S r w))
    fun c _ => flag_form S r (φ c)
  have h2 := list_pos (C.LL.getD t []) (fun c y w => φ c (fl S r y) * φ c (fl S r w) *
        (#(sl S r (y + w)) + 2 - 32 * (p / 1000)) + (8 * (p / 1000) - 1) *
          (φ c (fl S r y) ^ 2 + φ c (fl S r w) ^ 2))
    fun c _ => spec_form S (p / 1000) hp (by linarith) hs r (φ c)
  linarith

/-! ### The value at a mask -/

theorem wt_symm (C : Cell) (p : ℤ) (t i j : ℕ) : wt C p t i j = wt C p t j i := by
  unfold wt; rw [gram_symm _ i j, gram_symm (C.LL.getD t []) i j]; ring

theorem gt_symm (C : Cell) (t i j : ℕ) : gt C t i j = gt C t j i := by
  unfold gt; rw [gram_symm]

theorem at_pos {f : ℕ → ℕ → ℕ → ℤ} (hf : ∀ t i j, f t i j = f t j i) {t i j : ℕ} (hi : i < 19)
    (hj : j < 19) : f (pos t i j / 361) (pos t i j % 361 % 19) (pos t i j % 361 / 19) = f t i j := by
  unfold pos
  split_ifs
  · rw [show (361 * t + 19 * i + j) / 361 = t by omega, show (361 * t + 19 * i + j) % 361 = 19 * i + j by omega,
      show (19 * i + j) % 19 = j by omega, show (19 * i + j) / 19 = i by omega, hf]
  · rw [show (361 * t + 19 * j + i) / 361 = t by omega, show (361 * t + 19 * j + i) % 361 = 19 * j + i by omega,
      show (19 * j + i) % 19 = i by omega, show (19 * j + i) / 19 = j by omega]

theorem val6_eq (C : Cell) (p : ℕ) (L : ℕ) :
    val6 (Gp C p) L = 2 * (wL (wq C p) (gq C) (trip L) : ℤ) := by
  have h1 : ∀ i j, wq C p (pos (tI (ee L 0)) (lI L i) (lI L j)) = wt C p (tI (ee L 0)) (lI L i) (lI L j) :=
    fun i j => at_pos (wt_symm C p) (lI_lt _ _) (lI_lt _ _)
  have h2 : ∀ i j, gq C (pos (tI (ee L 0)) (lI L i) (lI L j)) = gt C (tI (ee L 0)) (lI L i) (lI L j) :=
    fun i j => at_pos (gt_symm C) (lI_lt _ _) (lI_lt _ _)
  have h3 : ∀ i < 4, ∀ j < 4, ∀ l < 4, Gp C p (fl (ms L) r0 (pt 6 (16 * i))) (fl (ms L) r0 (pt 6 (16 * j)))
      #(sl (ms L) r0 (pt 6 (16 * l))) = (wt C p (tI (ee L 0)) (lI L i) (lI L j) : ℝ) +
        (gt C (tI (ee L 0)) (lI L i) (lI L j) : ℝ) * lane L l := by
    intro i hi j hj l hl
    rw [fl_ms hi, fl_ms hj, card_sl_ms hl, Gp, wR_int]; rfl
  have q0 : pq 0 = (1, 2) := rfl
  have q1 : pq 1 = (1, 3) := rfl
  have q2 : pq 2 = (2, 1) := rfl
  have q3 : pq 3 = (2, 3) := rfl
  have q4 : pq 4 = (3, 1) := rfl
  have q5 : pq 5 = (3, 2) := rfl
  rw [val6, Fin.sum_univ_six, q0, q1, q2, q3, q4, q5]
  simp only [show 1 ^^^ 2 = 3 from rfl, show 1 ^^^ 3 = 2 from rfl, show 2 ^^^ 1 = 3 from rfl,
    show 2 ^^^ 3 = 1 from rfl, show 3 ^^^ 1 = 2 from rfl, show 3 ^^^ 2 = 1 from rfl]
  rw [h3 1 (by norm_num) 2 (by norm_num) 3 (by norm_num), h3 1 (by norm_num) 3 (by norm_num) 2 (by norm_num),
    h3 2 (by norm_num) 1 (by norm_num) 3 (by norm_num), h3 2 (by norm_num) 3 (by norm_num) 1 (by norm_num),
    h3 3 (by norm_num) 1 (by norm_num) 2 (by norm_num), h3 3 (by norm_num) 2 (by norm_num) 1 (by norm_num),
    wt_symm C p _ (lI L 2) (lI L 1), wt_symm C p _ (lI L 3) (lI L 1), wt_symm C p _ (lI L 3) (lI L 2),
    gt_symm C _ (lI L 2) (lI L 1), gt_symm C _ (lI L 3) (lI L 1), gt_symm C _ (lI L 3) (lI L 2)]
  simp only [wL, trip, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1, h2]
  push_cast; ring

theorem sum_val6 (C : Cell) (p : ℕ) : ∀ l : List ℕ,
    (l.map (val6 (Gp C p))).sum = 2 * (wL (wq C p) (gq C) (l.flatMap trip) : ℤ)
  | [] => by simp [wL]
  | L :: l => by
    have : wL (wq C p) (gq C) ((L :: l).flatMap trip)
        = wL (wq C p) (gq C) (trip L) + wL (wq C p) (gq C) (l.flatMap trip) := by simp [wL]
    rw [this, List.map_cons, List.sum_cons, val6_eq, sum_val6 C p l]; push_cast; ring

theorem val6_conv (C : Cell) {p a b s r : ℝ} (hp : p = s * a + r * b) (h1 : s + r = 1) (L : ℕ) :
    val6 (Gp C p) L = s * val6 (Gp C a) L + r * val6 (Gp C b) L := by
  have : r = 1 - s := by linarith
  subst this
  simp only [val6, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Gp, wR, hp]; ring

/-- The certificate as a function of a cap of `F₂^6`. -/
noncomputable def Psi (C : Cell) (p : ℝ) (K : Finset (V 6)) : ℝ :=
  tot (Gp C p) K / 10321920 + rR C p #K (zs K 4) (zs K 5) (zs K 6) (zs K 7)

/-- What the kernel has checked for the representative `H`. -/
def Good (C : Cell) (H : ℕ) : Prop := ∃ z : List ℕ, chk2 H z = true ∧
  wL (wq C C.pa) (gq C) ((masks H).flatMap trip) + rest C C.pa z < 0 ∧
  wL (wq C C.pb) (gq C) ((masks H).flatMap trip) + rest C C.pb z < 0

theorem Psi_neg {C : Cell} {H : ℕ} (hH : H < 2 ^ 64) (h : Good C H) (hab : C.pa < C.pb) {p : ℝ}
    (ha : (C.pa : ℝ) ≤ p) (hb : p ≤ C.pb) : Psi C p (ms H) < 0 := by
  obtain ⟨z, h2, n1, n2⟩ := h
  obtain ⟨z0, z4, z5, z6, z7⟩ := chk2_spec hH h2
  have hab' : (C.pa : ℝ) < C.pb := by exact_mod_cast hab
  have hw : (0 : ℝ) < C.pb - C.pa := by linarith
  set s := ((C.pb : ℝ) - p) / (C.pb - C.pa) with hs
  set r := (p - (C.pa : ℝ)) / (C.pb - C.pa) with hr
  have hsr : s + r = 1 := by rw [hs, hr]; field_simp; ring
  have hp : p = s * C.pa + r * C.pb := by rw [hs, hr]; field_simp; ring
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hw.le
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hw.le
  have e : ∀ q : ℕ, Psi C q (ms H) =
      ((wL (wq C q) (gq C) ((masks H).flatMap trip) + rest C q z : ℤ) : ℝ) := by
    intro q
    rw [Psi, tot_eq _ hH, sum_val6, z0, z4, z5, z6, z7, Int.cast_add, rR_int]; ring
  have e1 : Psi C p (ms H) = s * Psi C C.pa (ms H) + r * Psi C C.pb (ms H) := by
    have h3 : ((masks H).map (val6 (Gp C p))).sum = s * ((masks H).map (val6 (Gp C C.pa))).sum
        + r * ((masks H).map (val6 (Gp C C.pb))).sum := by
      induction masks H with
      | nil => simp
      | cons L l ih => simp only [List.map_cons, List.sum_cons, ih, val6_conv C hp hsr]; ring
    simp only [Psi, tot_eq _ hH, h3]
    have : r = 1 - s := by linarith
    rw [this] at hp ⊢
    simp only [rR, hp]; ring
  have n1' : Psi C C.pa (ms H) < 0 := by rw [e]; exact_mod_cast n1
  have n2' : Psi C C.pb (ms H) < 0 := by rw [e]; exact_mod_cast n2
  rw [e1]
  rcases hs0.eq_or_lt with h0 | h0
  · rw [← h0, zero_add] at hsr; rw [← h0, hsr]; linarith
  · nlinarith [mul_pos_of_neg_of_neg n1' (neg_neg_of_pos h0), mul_nonneg hr0 (neg_nonneg.2 n2'.le)]

/-- The constant polynomial of the certificate, times `10^18`. -/
def cf (C : Cell) : List ℤ :=
  let D : ℤ := 139991040
  let m (s : ℕ) : ℤ := C.m.getD s 0
  [10 ^ 18 * C.u, 10 ^ 18 * (C.v + 63 * C.y0), 10 ^ 18 * 63 * C.y1 - D * 1000 * m 0 * 10 ^ 12,
    D * (16 * m 0 * 10 ^ 12 - 1000 * m 1 * 10 ^ 9), D * (16 * m 1 * 10 ^ 9 - 1000 * m 2 * 10 ^ 6),
    D * (16 * m 2 * 10 ^ 6 - 1000 * m 3 * 10 ^ 3), D * (16 * m 3 * 10 ^ 3 - 1000 * m 4), D * 16 * m 4]

/-- The checks that do not involve the caps. -/
def cellB (C : Cell) : Bool := okL C.LF && okL C.LL && Nat.ble C.pb 300 && Nat.ble 125 C.pa && Nat.blt C.pa C.pb &&
  bernB (cf C) C.pa C.pb && (List.range 5).all fun s => decide (C.m.getD s 0 = mOf C.LM s)

theorem cell_false {C : Cell} (hB : cellB C = true) (hg : ∀ H ∈ reps, Good C H)
    (hcl : ∀ H ∈ reps, ∃ es, chkR H pts es = true) (S : Finset (V k)) (hS : IsCap S) {p : ℝ}
    (hp : (#S : ℝ) = p / 1000 * 2 ^ k) (ha : (C.pa : ℝ) ≤ p) (hb : p ≤ C.pb)
    (hs : ∀ a : V k, a ≠ 0 → 2 ^ k ≤ 16 * sec S a) : False := by
  simp only [cellB, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hB
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, h125⟩, hab⟩, hbern⟩, hm⟩ := hB
  have hp0 : (125 : ℝ) ≤ p := le_trans (by exact_mod_cast h125) ha
  set N : ℝ := 2 ^ k with hN
  have hNpos : 0 < N := by positivity
  -- every pattern has a negative value
  have neg : ∀ z : Fin 6 → V k, Psi C p (pat S z) < 0 := by
    intro z
    obtain ⟨H, hH, hE⟩ := complete hcl _ _ rfl (pat_isCap hS z)
    have hH64 := reps_ok.2.2 H hH
    have hz := zs_equiv hE
    obtain ⟨g, hg'⟩ := hE
    have h1 : ({v | g v ∈ pat S z} : Finset (V 6)) = ms H := by ext v; simp only [mem_filter, mem_univ, true_and, hg']
    have h2 : tot (Gp C p) (pat S z) = tot (Gp C p) (ms H) := by rw [← h1, tot_equiv]
    have h3 : #(pat S z) = #(ms H) := (card_equiv g.toEquiv fun v => (hg' v).symm).symm
    have := Psi_neg hH64 (hg H hH) hab ha hb
    rw [Psi] at this ⊢
    rwa [h2, h3, ← hz, ← hz, ← hz, ← hz]
  have hsum : ∑ z : Fin 6 → V k, Psi C p (pat S z) < 0 :=
    sum_neg (fun z _ => neg z) ⟨0, mem_univ _⟩
  -- the sum is nonnegative
  have h0 : (0 : V k) ∉ S := ((isCap_iff S).1 hS).1
  have a0 : (∑ z : Fin 6 → V k, (#(pat S z) : ℝ)) = N ^ 6 * (63 * (p / 1000)) := by
    have : (∑ z : Fin 6 → V k, (#(pat S z) : ℝ)) = 63 * (N ^ 5 * #S) := by
      rw [hN]; exact_mod_cast sum_card_pat h0
    rw [this, hp]; ring
  have c4 := sum_zs (l := 3) (c := 9765) hS (m := 3) (by norm_num) (by norm_num)
    (by rw [card_Bas (by norm_num)]; decide +kernel)
  have c5 := sum_zs (l := 2) (c := 109368) hS (m := 4) (by norm_num) (by norm_num)
    (by rw [card_Bas (by norm_num)]; decide +kernel)
  have c6 := sum_zs (l := 1) (c := 874944) hS (m := 5) (by norm_num) (by norm_num)
    (by rw [card_Bas (by norm_num)]; decide +kernel)
  have c7 := sum_zs (l := 0) (c := 3999744) hS (m := 6) (by norm_num) (by norm_num)
    (by rw [card_Bas (by norm_num)]; decide +kernel)
  norm_num at c4 c5 c6 c7
  rw [← hN] at c4 c5 c6 c7
  have ht : 0 ≤ ∑ z : Fin 6 → V k, tot (Gp C p) (pat S z) := by
    rw [sum_tot]
    exact mul_nonneg (by positivity) (sum_nonneg fun r _ => Gp_pos C S p hp hp0 hs r)
  have hr : ∑ z : Fin 6 → V k, rR C p #(pat S z) (zs (pat S z) 4) (zs (pat S z) 5) (zs (pat S z) 6)
      (zs (pat S z) 7) = N ^ 6 * rR C p (63 * (p / 1000)) (9765 * Mz S 4) (109368 * Mz S 5)
        (874944 * Mz S 6) (3999744 * Mz S 7) := by
    have hcard : (∑ _z : Fin 6 → V k, (1 : ℝ)) = N ^ 6 := by simp [ZMod.card, hN]
    have hlin : ∀ n z4 z5 z6 z7 : ℝ, rR C p n z4 z5 z6 z7 = rR C p 0 0 0 0 0 * 1
        + (rR C p 1 0 0 0 0 - rR C p 0 0 0 0 0) * n + (rR C p 0 1 0 0 0 - rR C p 0 0 0 0 0) * z4
        + (rR C p 0 0 1 0 0 - rR C p 0 0 0 0 0) * z5 + (rR C p 0 0 0 1 0 - rR C p 0 0 0 0 0) * z6
        + (rR C p 0 0 0 0 1 - rR C p 0 0 0 0 0) * z7 := by intros; unfold rR; ring
    simp only [fun z : Fin 6 → V k => hlin #(pat S z) (zs (pat S z) 4) (zs (pat S z) 5) (zs (pat S z) 6)
      (zs (pat S z) 7), sum_add_distrib, ← mul_sum]
    rw [hcard, a0, c4, c5, c6, c7, hlin (63 * (p / 1000))]; ring
  have hmom := mform_nonneg S (p / 1000) hp (by linarith) hs C.LM
  have hev := ev_nonneg hbern ha hb
  have hR : 0 ≤ rR C p (63 * (p / 1000)) (9765 * Mz S 4) (109368 * Mz S 5)
        (874944 * Mz S 6) (3999744 * Mz S 7) := by
    have key : rR C p (63 * (p / 1000)) (9765 * Mz S 4) (109368 * Mz S 5)
        (874944 * Mz S 6) (3999744 * Mz S 7)
        = 8000 * 139991040 * mform S (p / 1000) (mOf C.LM) + ev (cf C) p / 10 ^ 18 := by
      simp only [mform, sum_range_succ, sum_range_zero, ← hm 0 (by norm_num), ← hm 1 (by norm_num),
        ← hm 2 (by norm_num), ← hm 3 (by norm_num), ← hm 4 (by norm_num)]
      norm_num only [zt_two, zt_three hS]
      rw [hp, ← hN, mul_div_assoc, div_self hNpos.ne']
      simp only [ev, cf, List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil, List.nil_append, List.getD_cons_zero, List.getD_cons_succ]
      unfold rR
      push_cast
      ring
    rw [key]
    have := div_nonneg hev (by positivity : (0 : ℝ) ≤ 10 ^ 18)
    linarith
  have : 0 ≤ ∑ z : Fin 6 → V k, Psi C p (pat S z) := by
    simp only [Psi, sum_add_distrib, ← sum_div]
    rw [hr]
    exact add_nonneg (div_nonneg ht (by norm_num)) (mul_nonneg (by positivity) hR)
  linarith

end BHW
