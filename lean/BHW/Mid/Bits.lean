import Mathlib

/-! # Bit operations on 64-bit masks -/

namespace BHW

/-- Delta swap: exchanges the bits at positions `i` and `i + s` for every `i` in the mask `m`. -/
def tv (m s L : ℕ) : ℕ :=
  let t := ((L >>> s) ^^^ L) &&& m
  (L ^^^ t) ^^^ (t <<< s)

/-- Decidable condition under which `tv m s` permutes the 64 positions by `f`. -/
def tvOK (m s : ℕ) (f : ℕ → ℕ) : Bool :=
  decide (m <<< s < 2 ^ 64) && decide (m < 2 ^ 64) && (List.range 64).all fun c =>
    if m.testBit c then f c == c + s && !(decide (s ≤ c) && m.testBit (c - s))
    else if decide (s ≤ c) && m.testBit (c - s) then f c == c - s else f c == c

theorem testBit_tv {m s : ℕ} {f : ℕ → ℕ} (h : tvOK m s f = true) (L : ℕ) {c : ℕ} (hc : c < 64) :
    (tv m s L).testBit c = L.testBit (f c) := by
  simp only [tvOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have h1 := h.2 c hc
  simp only [tv, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  by_cases hm : m.testBit c
  · simp only [hm, ite_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1
    rw [h1.1, add_comm s c]
    by_cases hs : s ≤ c
    · have h3 : m.testBit (c - s) = false := by simpa [hs] using h1.2
      simp only [hm, h3, hs]
      cases L.testBit c <;> cases L.testBit (c + s) <;> simp
    · simp only [hm, hs]
      cases L.testBit c <;> cases L.testBit (c + s) <;> simp
  · simp only [hm] at h1
    by_cases hs : s ≤ c
    · by_cases h3 : m.testBit (c - s)
      · simp only [hs, h3] at h1
        have h4 : f c = c - s := by simpa using h1
        simp [hm, hs, h3, h4]
      · simp only [hs, h3] at h1
        have h4 : f c = c := by simpa using h1
        simp [hm, h3, h4]
    · simp only [hs] at h1
      have h4 : f c = c := by simpa using h1
      simp [hm, hs, h4]

theorem tv_lt {m s : ℕ} {f : ℕ → ℕ} (h : tvOK m s f = true) {L : ℕ} (hL : L < 2 ^ 64) :
    tv m s L < 2 ^ 64 := by
  simp only [tvOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : ((L >>> s) ^^^ L) &&& m ≤ m := Nat.and_le_right
  unfold tv
  refine Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hL (h1.trans_lt h.1.2)) ?_
  refine lt_of_le_of_lt ?_ h.1.1
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  exact Nat.mul_le_mul_right _ h1

/-! ### Digits -/

/-- The number with digits `c 0, …, c (M-1)` in base `B`. -/
def num (B : ℕ) (c : ℕ → ℕ) (M : ℕ) : ℕ := ∑ i ∈ Finset.range M, c i * B ^ i

theorem num_lt {B : ℕ} {c : ℕ → ℕ} (hc : ∀ i, c i < B) (M : ℕ) : num B c M < B ^ M := by
  induction M with
  | zero => simp [num]
  | succ M ih =>
    have h1 := hc M
    have : c M * B ^ M + B ^ M ≤ B * B ^ M := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
    simp only [num, Finset.sum_range_succ, pow_succ] at *
    nlinarith

theorem num_digit {B : ℕ} {c : ℕ → ℕ} (hc : ∀ i, c i < B) {M i : ℕ} (hi : i < M) :
    num B c M / B ^ i % B = c i := by
  have hB : 0 < B := (Nat.zero_le _).trans_lt (hc 0)
  obtain ⟨l, rfl⟩ : ∃ l, M = i + 1 + l := ⟨M - (i + 1), by omega⟩
  have h1 : num B c (i + 1 + l) = num B c i + B ^ i * (c i + B * num B (fun j => c (i + 1 + j)) l) := by
    have h2 : ∑ j ∈ Finset.range l, c (i + 1 + j) * B ^ (i + 1 + j)
        = B ^ i * (B * ∑ j ∈ Finset.range l, c (i + 1 + j) * B ^ j) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add, pow_succ]; ring
    simp only [num]
    rw [Finset.sum_range_add, Finset.sum_range_succ, h2]; ring
  rw [h1, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (num_lt hc i), zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc i)]

/-! ### Counting bits in the four lanes of 16 bits -/

/-- Adds neighbouring fields of `w` bits. -/
def hv (w m x : ℕ) : ℕ := (x &&& m) + ((x >>> w) &&& m)

/-- Number of one bits in each of the four lanes of 16 bits. -/
def cnt (x : ℕ) : ℕ :=
  hv 8 0x00ff00ff00ff00ff (hv 4 0x0f0f0f0f0f0f0f0f (hv 2 0x3333333333333333
    (hv 1 0x5555555555555555 x)))

def pairs : List ℕ → List ℕ
  | a :: b :: l => (a + b) :: pairs l
  | _ => []

def maskL (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (2 ^ w - 1) + 2 ^ (2 * w) * maskL w n

theorem and_split (n a b x y : ℕ) (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    (a + 2 ^ n * x) &&& (b + 2 ^ n * y) = (a &&& b) + 2 ^ n * (x &&& y) := by
  have hab : a &&& b < 2 ^ n := Nat.and_lt_two_pow _ hb
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  simp only [add_comm _ (2 ^ n * _)]
  rw [Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ hab]
  split_ifs <;> simp [Nat.testBit_and]

theorem hv_ofDigits (w : ℕ) : ∀ (n : ℕ) (l : List ℕ), l.length = 2 * n → (∀ d ∈ l, d < 2 ^ w) →
    hv w (maskL w n) (Nat.ofDigits (2 ^ w) l) = Nat.ofDigits (2 ^ (2 * w)) (pairs l) := by
  intro n
  induction n with
  | zero => intro l hl _; simp at hl; subst hl; simp [hv, pairs, Nat.ofDigits, maskL]
  | succ n ih =>
    intro l hl hd
    match l, hl, hd with
    | a :: b :: l, hl, hd =>
      have ha := hd a (by simp)
      have hb := hd b (by simp)
      have ih' := ih l (by simp at hl; omega) fun d hm => hd d (by simp [hm])
      set x := Nat.ofDigits (2 ^ w) l with hx
      have hp : (2 : ℕ) ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [two_mul, pow_add]
      have hpos : 0 < 2 ^ w := by positivity
      have e1 : Nat.ofDigits (2 ^ w) (a :: b :: l) = (a + 2 ^ w * b) + 2 ^ (2 * w) * x := by
        simp only [Nat.ofDigits_cons, hp, ← hx]; ring
      have hab : a + 2 ^ w * b < 2 ^ (2 * w) := by rw [hp]; nlinarith
      have hm : 2 ^ w - 1 < 2 ^ (2 * w) := by rw [hp]; have := Nat.mul_le_mul_left (2 ^ w) hpos; omega
      have e2 : Nat.ofDigits (2 ^ w) (a :: b :: l) >>> w = b + 2 ^ w * x := by
        rw [e1, Nat.shiftRight_eq_div_pow, hp, show a + 2 ^ w * b + 2 ^ w * 2 ^ w * x
          = a + 2 ^ w * (b + 2 ^ w * x) by ring, Nat.add_mul_div_left _ _ hpos,
          Nat.div_eq_of_lt ha, zero_add]
      have e3 : b + 2 ^ w * x = (b + 2 ^ w * (x % 2 ^ w)) + 2 ^ (2 * w) * (x >>> w) := by
        have := Nat.mod_add_div x (2 ^ w)
        rw [Nat.shiftRight_eq_div_pow, hp]; nlinarith
      have hbx : b + 2 ^ w * (x % 2 ^ w) < 2 ^ (2 * w) := by
        have := Nat.mod_lt x hpos; rw [hp]; nlinarith
      have e4 : (a + 2 ^ w * b) &&& (2 ^ w - 1) = a := by
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      have e5 : (b + 2 ^ w * (x % 2 ^ w)) &&& (2 ^ w - 1) = b := by
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
      unfold hv at ih' ⊢
      rw [e2, e3, e1, maskL, and_split _ _ _ _ _ hab hm, and_split _ _ _ _ _ hbx hm, e4, e5]
      simp only [pairs, Nat.ofDigits_cons]
      rw [← ih']; ring

theorem pairs_le {M : ℕ} : ∀ l : List ℕ, (∀ d ∈ l, d ≤ M) → ∀ d ∈ pairs l, d ≤ 2 * M
  | [], _ => by simp [pairs]
  | [_], _ => by simp [pairs]
  | a :: b :: l, h => by
    intro d hd
    simp only [pairs, List.mem_cons] at hd
    rcases hd with rfl | hd
    · have := h a (by simp); have := h b (by simp); omega
    · exact pairs_le l (fun d hm => h d (by simp [hm])) d hd

/-- The bits of `x`. -/
def bt (x i : ℕ) : ℕ := (x.testBit i).toNat

theorem bt_le (x i : ℕ) : bt x i ≤ 1 := by unfold bt; cases x.testBit i <;> simp

theorem ofDigits_bits (x : ℕ) : ∀ n, Nat.ofDigits 2 ((List.range n).map (bt x)) = x % 2 ^ n := by
  intro n
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, ih]
    simp only [List.map_cons, List.map_nil, List.length_map, List.length_range,
      Nat.ofDigits_singleton, bt]
    rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    have := Nat.mod_two_eq_zero_or_one (x / 2 ^ n)
    rcases this with h | h <;> simp [h]

/-- The sum of the bits in lane `j`. -/
def lane (x j : ℕ) : ℕ := ∑ i ∈ Finset.range 16, bt x (16 * j + i)

theorem lane_le (x j : ℕ) : lane x j ≤ 16 := by
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => bt_le _ _).trans ?_
  simp

theorem cnt_eq {x : ℕ} (hx : x < 2 ^ 64) :
    cnt x = lane x 0 + 2 ^ 16 * (lane x 1 + 2 ^ 16 * (lane x 2 + 2 ^ 16 * lane x 3)) := by
  set l := (List.range 64).map (bt x) with hl
  have h0 : ∀ d ∈ l, d ≤ 1 := by
    intro d hd; obtain ⟨i, -, rfl⟩ := List.mem_map.1 hd; exact bt_le _ _
  have e0 : x = Nat.ofDigits (2 ^ 1) l := by
    rw [pow_one, hl, ofDigits_bits, Nat.mod_eq_of_lt hx]
  have h1 := pairs_le l h0
  have h2 := pairs_le _ h1
  have h3 := pairs_le _ h2
  have e1 := hv_ofDigits 1 32 l (by simp [hl]) fun d hd => (h0 d hd).trans_lt (by norm_num)
  have e2 := hv_ofDigits 2 16 (pairs l) (by rw [hl]; rfl)
    fun d hd => (h1 d hd).trans_lt (by norm_num)
  have e3 := hv_ofDigits 4 8 (pairs (pairs l)) (by rw [hl]; rfl)
    fun d hd => (h2 d hd).trans_lt (by norm_num)
  have e4 := hv_ofDigits 8 4 (pairs (pairs (pairs l))) (by rw [hl]; rfl)
    fun d hd => (h3 d hd).trans_lt (by norm_num)
  have m1 : maskL 1 32 = 0x5555555555555555 := by decide +kernel
  have m2 : maskL 2 16 = 0x3333333333333333 := by decide +kernel
  have m3 : maskL 4 8 = 0x0f0f0f0f0f0f0f0f := by decide +kernel
  have m4 : maskL 8 4 = 0x00ff00ff00ff00ff := by decide +kernel
  rw [m1, ← e0] at e1; rw [m2] at e2; rw [m3] at e3; rw [m4] at e4
  unfold cnt
  rw [e1, e2, e3, e4]
  have h5 : pairs (pairs (pairs (pairs l))) = [lane x 0, lane x 1, lane x 2, lane x 3] := by
    simp only [hl, lane, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [List.range, List.range.loop, List.map, pairs]
    simp only [List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring_nf
  rw [h5]; simp only [Nat.ofDigits_cons, Nat.ofDigits_nil]; norm_num

end BHW
