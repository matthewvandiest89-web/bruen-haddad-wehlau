import BHW.Mid.Expect
import BHW.Mid.Bits

/-! # Subsets of `F₂^6` as 64-bit masks, and their flags -/

open Finset

namespace BHW

/-- The point of `F₂^n` with binary code `c`. -/
def pt (n c : ℕ) : V n := fun i => if c.testBit i then 1 else 0

theorem pt_xor (n a b : ℕ) : pt n (a ^^^ b) = pt n a + pt n b := by
  ext i
  simp only [pt, Pi.add_apply, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

@[simp] theorem pt_zero (n : ℕ) : pt n 0 = 0 := by ext i; simp [pt]

theorem pt_inj {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (h : pt n a = pt n b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have := congrFun h ⟨i, hi⟩
    simp only [pt] at this
    revert this
    cases a.testBit i <;> cases b.testBit i <;> simp
  · have h2 : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (ha.trans_le h2), Nat.testBit_lt_two_pow (hb.trans_le h2)]

theorem image_pt (n : ℕ) : (range (2 ^ n)).image (pt n) = univ := by
  apply eq_univ_of_card
  rw [card_image_of_injOn fun a ha b hb h => pt_inj (by simpa using ha) (by simpa using hb) h]
  simp [ZMod.card]

theorem exists_pt {n : ℕ} (v : V n) : ∃ c < 2 ^ n, pt n c = v := by
  have : v ∈ (range (2 ^ n)).image (pt n) := by rw [image_pt]; exact mem_univ _
  simpa using this

theorem sum_pt {n : ℕ} {M : Type*} [AddCommMonoid M] (f : V n → M) :
    ∑ v, f v = ∑ c ∈ range (2 ^ n), f (pt n c) := by
  rw [← image_pt, sum_image fun a ha b hb h => pt_inj (by simpa using ha) (by simpa using hb) h]

/-- The set of points with mask `L`. -/
def ms (L : ℕ) : Finset (V 6) := ((range 64).filter fun c => L.testBit c).image (pt 6)

theorem mem_ms {L c : ℕ} (hc : c < 64) : pt 6 c ∈ ms L ↔ L.testBit c := by
  simp only [ms, mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨d, ⟨hd, h⟩, e⟩
    rwa [← pt_inj (n := 6) (by simpa using hd) (by simpa using hc) e]
  · exact fun h => ⟨c, ⟨hc, h⟩, rfl⟩

theorem ms_ext {L : ℕ} {K : Finset (V 6)} (h : ∀ c < 64, L.testBit c = true ↔ pt 6 c ∈ K) :
    ms L = K := by
  ext v
  obtain ⟨c, hc, rfl⟩ := exists_pt v
  rw [mem_ms (by simpa using hc), h c (by simpa using hc)]

/-- The first four unit vectors. -/
def r0 : Fin 4 → V 6 := fun i => Pi.single (Fin.castLE (by norm_num) i) 1

theorem lin_r0 {u : ℕ} (hu : u < 16) : lin r0 (pt 4 u) = pt 6 u := by
  have h : ∀ u : Fin 16, lin r0 (pt 4 u) = pt 6 u := by
    simp only [lin_apply, r0]; decide +kernel
  exact h ⟨u, hu⟩

theorem mem_sl_ms {L j u : ℕ} (hj : j < 4) (hu : u < 16) :
    pt 4 u ∈ sl (ms L) r0 (pt 6 (16 * j)) ↔ L.testBit (16 * j + u) := by
  have h : 16 * j ^^^ u = 16 * j + u := by
    have : ∀ j : Fin 4, ∀ u : Fin 16, 16 * j.val ^^^ u.val = 16 * j.val + u.val := by decide
    exact this ⟨j, hj⟩ ⟨u, hu⟩
  rw [sl, mem_filter_univ, lin_r0 hu, ← pt_xor, h, mem_ms (by omega)]

theorem card_sl_ms {L j : ℕ} (hj : j < 4) : #(sl (ms L) r0 (pt 6 (16 * j))) = lane L j := by
  classical
  have : #(sl (ms L) r0 (pt 6 (16 * j))) =
      ∑ v : V 4, if v ∈ sl (ms L) r0 (pt 6 (16 * j)) then 1 else 0 := by simp
  rw [this, sum_pt, lane]
  refine sum_congr rfl fun u hu => ?_
  simp only [mem_sl_ms hj (show u < 16 by simpa using hu), bt]
  cases L.testBit (16 * j + u) <;> simp

/-- Correlation of lane `j` at shift `t`. -/
def lc (L t j : ℕ) : ℕ := ∑ i ∈ range 16, bt L (16 * j + i) * bt L ((16 * j + i) ^^^ t)

theorem xor_lane {j u t : ℕ} (hj : j < 4) (hu : u < 16) (ht : t < 16) :
    u ^^^ t < 16 ∧ (16 * j + u) ^^^ t = 16 * j + (u ^^^ t) := by
  have : ∀ j : Fin 4, ∀ u t : Fin 16, u.val ^^^ t.val < 16 ∧
      (16 * j.val + u.val) ^^^ t.val = 16 * j.val + (u.val ^^^ t.val) := by decide +kernel
  exact this ⟨j, hj⟩ ⟨u, hu⟩ ⟨t, ht⟩

theorem corr_sl_ms {L j t : ℕ} (hj : j < 4) (ht : t < 16) :
    corr (sl (ms L) r0 (pt 6 (16 * j))) (pt 4 t) = lc L t j := by
  classical
  set A := sl (ms L) r0 (pt 6 (16 * j)) with hA
  have : corr A (pt 4 t) = ∑ v : V 4, if v ∈ A ∧ v + pt 4 t ∈ A then 1 else 0 := by
    have h : ({a ∈ A | a + pt 4 t ∈ A} : Finset (V 4)) = ({v | v ∈ A ∧ v + pt 4 t ∈ A} : Finset _) := by
      ext v; simp
    rw [corr, h, card_filter]
  rw [this, sum_pt, lc]
  refine sum_congr rfl fun u hu => ?_
  have hu : u < 16 := by simpa using hu
  obtain ⟨h1, h2⟩ := xor_lane hj hu ht
  simp only [← pt_xor, hA, mem_sl_ms hj hu, mem_sl_ms hj h1, h2, bt]
  cases L.testBit (16 * j + u) <;> cases L.testBit (16 * j + (u ^^^ t)) <;> simp

/-- `e(A_0, A_j)` in terms of bits. -/
def ee (L j : ℕ) : ℕ := ∑ t ∈ range 16, lc L t 0 * lc L t j

theorem en_sl_ms {L j : ℕ} (hj : j < 4) :
    en (sl (ms L) r0 0) (sl (ms L) r0 (pt 6 (16 * j))) = ee L j := by
  rw [en, sum_pt, ee]
  refine sum_congr rfl fun t ht => ?_
  have ht : t < 16 := by simpa using ht
  rw [corr_sl_ms hj ht]
  have := corr_sl_ms (L := L) (j := 0) (by norm_num) ht
  rw [mul_zero, pt_zero] at this
  rw [this]

theorem fl_ms {L j : ℕ} (hj : j < 4) :
    fl (ms L) r0 (pt 6 (16 * j)) = (ee L 0, lane L j, ee L j) := by
  have := en_sl_ms (L := L) (j := 0) (by norm_num)
  rw [mul_zero, pt_zero] at this
  rw [fl, en_sl_ms hj, card_sl_ms hj, this]

/-! ### Fast evaluation -/

def pl (c : ℕ) : ℕ := c % 65536 * c

/-- Masks for exchanging the points `c` and `c + s`, `s = 1, 2, 4, 8`. -/
def gm : ℕ → ℕ
  | 1 => 0x5555555555555555
  | 2 => 0x3333333333333333
  | 4 => 0x0f0f0f0f0f0f0f0f
  | _ => 0x00ff00ff00ff00ff

def e2go (L : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | s :: l, M, acc => let M := tv (gm s) s M; e2go L l M (acc + pl (cnt (L &&& M)))

def gray : List ℕ := [1, 2, 1, 4, 1, 2, 1, 8, 1, 2, 1, 4, 1, 2, 1]

/-- The summand of `e2` at shift `t`. -/
def tm (L t : ℕ) : ℕ := lc L t 0 * (lc L t 0 + 2 ^ 16 * (lc L t 1 + 2 ^ 16 * (lc L t 2
      + 2 ^ 16 * lc L t 3)))

/-- The numbers `e(A_0, A_j)` in four fields of 16 bits. -/
def e2 (L : ℕ) : ℕ := e2go L gray L (pl (cnt L))

theorem lc_le (L t j : ℕ) : lc L t j ≤ 16 := by
  refine (sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  exact Nat.mul_le_mul (bt_le _ _) (bt_le _ _)

theorem ee_le (L j : ℕ) : ee L j ≤ 4096 := by
  refine (sum_le_card_nsmul _ _ 256 fun i _ => ?_).trans (by simp)
  exact Nat.mul_le_mul (lc_le _ _ _) (lc_le _ _ _)

theorem pl_eq (a x : ℕ) (h : a ≤ 16) : pl (a + 2 ^ 16 * x) = a * (a + 2 ^ 16 * x) := by
  unfold pl; congr 1; omega

attribute [local irreducible] lc lane ee pl cnt


def shifted (L M t : ℕ) : Prop := M < 2 ^ 64 ∧ ∀ c < 64, M.testBit c = L.testBit (c ^^^ t)

theorem pl_cnt {L M t : ℕ} (hL : L < 2 ^ 64) (h : shifted L M t) :
    pl (cnt (L &&& M)) = tm L t := by
  unfold tm
  have h1 : ∀ j < 4, lane (L &&& M) j = lc L t j := by
    intro j hj
    rw [lane, lc]
    refine sum_congr rfl fun i hi => ?_
    have hi : i < 16 := by simpa using hi
    rw [bt, Nat.testBit_and, h.2 _ (by omega), bt, bt]
    cases L.testBit (16 * j + i) <;> cases L.testBit ((16 * j + i) ^^^ t) <;> rfl
  rw [cnt_eq (Nat.and_le_left.trans_lt hL), h1 0 (by norm_num), h1 1 (by norm_num),
    h1 2 (by norm_num), h1 3 (by norm_num)]
  exact pl_eq _ _ (lc_le L t 0)

theorem gm_ok : ∀ s ∈ gray, tvOK (gm s) s (· ^^^ s) = true ∧ s < 64 := by decide +kernel

theorem shifted_step {L M t s : ℕ} (hs : s ∈ gray) (h : shifted L M t) :
    shifted L (tv (gm s) s M) (t ^^^ s) := by
  obtain ⟨h1, h2⟩ := gm_ok s hs
  refine ⟨tv_lt h1 h.1, fun c hc => ?_⟩
  rw [testBit_tv h1 _ hc, h.2 _ (Nat.xor_lt_two_pow (n := 6) hc h2), Nat.xor_assoc,
    Nat.xor_comm s t]

def scan : ℕ → List ℕ → List ℕ
  | _, [] => []
  | t, s :: l => (t ^^^ s) :: scan (t ^^^ s) l

theorem e2go_eq {L : ℕ} (hL : L < 2 ^ 64) : ∀ (l : List ℕ) (M t acc : ℕ), (∀ s ∈ l, s ∈ gray) →
    shifted L M t → e2go L l M acc = acc + ((scan t l).map (tm L)).sum := by
  intro l
  induction l with
  | nil => intro M t acc _ _; simp [e2go, scan]
  | cons s l ih =>
    intro M t acc hl h
    have h1 := shifted_step (hl s (by simp)) h
    simp only [e2go, scan, List.map_cons, List.sum_cons]
    rw [ih _ _ _ (fun s hs => hl s (by simp [hs])) h1, pl_cnt hL h1]; ring

theorem scan_perm : (0 :: scan 0 gray).Perm (List.range 16) := by decide +kernel

theorem sum_scan (f : ℕ → ℕ) : f 0 + ((scan 0 gray).map f).sum = ∑ t ∈ range 16, f t := by
  have h4 := (scan_perm.map f).sum_eq
  rw [List.map_cons, List.sum_cons] at h4
  rw [h4, Finset.sum_range, ← List.sum_ofFn]; rfl

theorem e2_sum {L : ℕ} (hL : L < 2 ^ 64) : e2 L = ∑ t ∈ range 16, tm L t := by
  have h0 : shifted L L 0 := ⟨hL, fun c _ => by rw [Nat.xor_zero]⟩
  have h1 := pl_cnt hL h0
  rw [Nat.and_self] at h1
  unfold e2
  rw [e2go_eq hL gray L 0 _ (fun s hs => hs) h0, h1]
  exact sum_scan _

theorem e2_eq {L : ℕ} (hL : L < 2 ^ 64) :
    e2 L = ee L 0 + 2 ^ 16 * (ee L 1 + 2 ^ 16 * (ee L 2 + 2 ^ 16 * ee L 3)) := by
  rw [e2_sum hL]
  unfold tm ee
  generalize hB : 2 ^ 16 = B
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun t _ => by ring

end BHW
