import BHW.Mid.Poly
import BHW.Mid.Zero
import BHW.Mid.Closure

/-! # The averages of the numbers of points and of zero-sum subsets, and the moment inequality -/

open Finset Matrix

namespace BHW
variable {k : ℕ}

theorem sum_card_pat {S : Finset (V k)} (h0 : (0 : V k) ∉ S) :
    ∑ z : Fin 6 → V k, #(pat S z) = 63 * ((2 ^ k) ^ 5 * #S) := by
  classical
  have h1 : ∀ z : Fin 6 → V k, #(pat S z) = ∑ v : V 6, if lin z v ∈ S then 1 else 0 := fun z => by
    rw [pat, card_filter]
  simp only [h1]
  rw [sum_comm]
  have h2 : ∀ v : V 6, (∑ z : Fin 6 → V k, if lin z v ∈ S then 1 else 0)
      = if v = 0 then 0 else (2 ^ k) ^ 5 * #S := by
    intro v
    by_cases hv : v = 0
    · subst hv; simp [h0]
    · rw [ite_eq_right hv]
      have hi : Function.Injective (lin (fun _ : Fin 1 => (v : V (1 + 5)))) := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        rw [lin_apply, Fin.sum_univ_one] at hx
        ext i
        rw [Subsingleton.elim i 0]
        exact (smul_eq_zero.1 hx).resolve_right hv
      obtain ⟨g, hg⟩ := exists_equiv' (l := 5) _ hi
      change ∑ z : Fin (1 + 5) → V k, (if lin z v ∈ S then 1 else 0) = _
      rw [← sum_act g.symm]
      have h3 : ∀ z : Fin (1 + 5) → V k, lin (act g.symm z) v = z (Fin.castAdd 5 0) := by
        intro z; rw [lin_act, ← hg 0, g.symm_apply_apply, lin_single]
      simp only [h3]
      rw [← (Fin.appendEquiv 1 5).sum_comp, Fintype.sum_prod_type_right]
      simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_left, sum_const, card_univ]
      have h4 : ∑ x : Fin 1 → V k, (if x 0 ∈ S then 1 else 0) = #S := by
        have := Fintype.sum_equiv (Equiv.funUnique (Fin 1) (V k)) (fun x => if x 0 ∈ S then 1 else 0)
          (fun x => if x ∈ S then 1 else 0) fun x => rfl
        rw [this]; simp
      rw [h4]; simp [ZMod.card]
  simp only [h2]
  have h5 : ∀ c : ℕ, (∑ v : V 6, if v = 0 then 0 else c) = 63 * c := by
    intro c
    rw [← sum_filter_add_sum_filter_not univ (fun v : V 6 => v = 0)]
    have : #{v : V 6 | ¬ v = 0} = 63 := by decide +kernel
    rw [sum_congr rfl fun v hv => ite_eq_left (mem_filter.1 hv).2,
      sum_congr (s₁ := univ.filter fun v : V 6 => ¬ v = 0) rfl
        fun v hv => ite_eq_right (mem_filter.1 hv).2]
    simp [this]
  exact h5 _

/-- `M_j = zt S j / N^(j-1)`. -/
noncomputable def Mz (S : Finset (V k)) (j : ℕ) : ℝ := zt S j / (2 ^ k) ^ (j - 1)

theorem sum_zs {S : Finset (V k)} (hS : IsCap S) {m l c : ℕ} (hm : 2 ≤ m) (h6 : m ≤ 6)
    (hc : Fintype.card (Bas m (m + l)) = (m + 1).factorial * c) :
    (∑ z : Fin (m + l) → V k, (zs (pat S z) (m + 1) : ℝ)) =
      (2 ^ k) ^ (m + l) * (c * Mz S (m + 1)) := by
  have h1 := sum_zi (l := l) hS hm h6
  simp only [zi_eq] at h1
  rw [← mul_sum, hc, mul_assoc] at h1
  have h2 := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) h1
  have h3 : (∑ z : Fin (m + l) → V k, (zs (pat S z) (m + 1) : ℝ))
      = c * ((2 ^ k) ^ l * zt S (m + 1)) := by exact_mod_cast h2
  rw [h3, Mz, Nat.add_sub_cancel, pow_add]
  field_simp

theorem zt_two (S : Finset (V k)) : Mz S 2 = #S / 2 ^ k := by
  have h1 := sum_lam_pow S 2
  rw [sum_lam_sq] at h1
  have h2 : (zt S 2 : ℝ) = #S := (mul_left_cancel₀ (by positivity) h1).symm
  simp [Mz, h2]

theorem zt_three {S : Finset (V k)} (hS : IsCap S) : Mz S 3 = 0 := by
  have : zt S 3 = 0 := by
    rw [zt, card_eq_zero, filter_eq_empty_iff]
    rintro x - ⟨h1, h2⟩
    rw [Fin.sum_univ_three] at h2
    refine hS _ (h1 0) _ (h1 1) ?_
    have : x 0 + x 1 = x 2 := by
      have := congrArg (· + x 2) h2
      simpa [add_assoc, add_self_V] using this
    rw [this]; exact h1 2
  simp [Mz, this]

/-- Coefficient of `x^s` in `(c_0 + c_1 x + c_2 x²)²`. -/
def colm (c : List ℤ) : ℕ → ℤ
  | 0 => c.getD 0 0 * c.getD 0 0
  | 1 => 2 * c.getD 0 0 * c.getD 1 0
  | 2 => 2 * c.getD 0 0 * c.getD 2 0 + c.getD 1 0 * c.getD 1 0
  | 3 => 2 * c.getD 1 0 * c.getD 2 0
  | 4 => c.getD 2 0 * c.getD 2 0
  | _ => 0

def mOf (L : List (List ℤ)) (s : ℕ) : ℤ := (L.map fun c => colm c s).sum

/-- The moment inequality in terms of the coefficients `m`. -/
noncomputable def mform (S : Finset (V k)) (d : ℝ) (m : ℕ → ℤ) : ℝ :=
  ∑ s ∈ range 5, (m s : ℝ) * (Mz S (s + 3) + (d - 1 / 8) * Mz S (s + 2) - d ^ 2 * (2 * d - 1 / 8) * d ^ s)

theorem mform_col (S : Finset (V k)) (d : ℝ) (hd : (#S : ℝ) = d * 2 ^ k) (hd0 : 1 / 8 ≤ d)
    (hs : ∀ a : V k, a ≠ 0 → 2 ^ k ≤ 16 * sec S a) (c : List ℤ) : 0 ≤ mform S d (colm c) := by
  have hN : (0 : ℝ) < 2 ^ k := by positivity
  set N : ℝ := 2 ^ k with hNdef
  have h1 := moment S ((d - 1 / 8) * N) (by nlinarith) (fun a ha => by
    have : N ≤ 16 * sec S a := by rw [hNdef]; exact_mod_cast hs a ha
    rw [lam_eq, hd]; linarith) fun x => c.getD 0 0 + c.getD 1 0 * (x / N) + c.getD 2 0 * (x / N) ^ 2
  have e1 : ∀ x : ℝ, x ^ 2 * (x + (d - 1 / 8) * N) *
      (c.getD 0 0 + c.getD 1 0 * (x / N) + c.getD 2 0 * (x / N) ^ 2) ^ 2
      = ∑ s ∈ range 5, (colm c s : ℝ) * (x ^ (s + 3) / N ^ s + (d - 1 / 8) * N * (x ^ (s + 2) / N ^ s)) := by
    intro x
    simp only [sum_range_succ, sum_range_zero, colm]
    push_cast
    field_simp
    ring
  simp only [e1] at h1
  rw [sum_comm] at h1
  simp only [← mul_sum, sum_add_distrib, ← sum_div, sum_lam_pow] at h1
  have e2 : N ^ 3 * mform S d (colm c) = ∑ s ∈ range 5, (colm c s : ℝ) *
      (2 ^ k * zt S (s + 3) / N ^ s + (d - 1 / 8) * N * (2 ^ k * zt S (s + 2) / N ^ s)) -
      ∑ s ∈ range 5, (colm c s : ℝ) *
        ((#S : ℝ) ^ (s + 3) / N ^ s + (d - 1 / 8) * N * ((#S : ℝ) ^ (s + 2) / N ^ s)) := by
    rw [mform, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [Mz, Mz, hd, ← hNdef, show s + 3 - 1 = s + 2 by omega, show s + 2 - 1 = s + 1 by omega]
    field_simp
    ring
  have : 0 ≤ N ^ 3 * mform S d (colm c) := by rw [e2]; linarith
  exact nonneg_of_mul_nonneg_right this (by positivity)

theorem mform_nonneg (S : Finset (V k)) (d : ℝ) (hd : (#S : ℝ) = d * 2 ^ k) (hd0 : 1 / 8 ≤ d)
    (hs : ∀ a : V k, a ≠ 0 → 2 ^ k ≤ 16 * sec S a) : ∀ L : List (List ℤ), 0 ≤ mform S d (mOf L)
  | [] => by simp [mform, mOf]
  | c :: L => by
    have h1 := mform_col S d hd hd0 hs c
    have h2 := mform_nonneg S d hd hd0 hs L
    have : mform S d (mOf (c :: L)) = mform S d (colm c) + mform S d (mOf L) := by
      simp only [mform, ← sum_add_distrib, ← add_mul]
      refine sum_congr rfl fun s _ => ?_
      simp [mOf]
    rw [this]; exact add_nonneg h1 h2

end BHW
