import BHW.Basic

/-! # Third and fifth moment -/

open Finset Matrix

namespace BHW

variable {k : ℕ}

theorem add_eq_zero_V {x y : V k} : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    have := congrArg (· + y) h
    simpa [add_assoc, add_self_V] using this
  · rintro rfl; exact add_self_V _

theorem t_le_sec (S : Finset (V k)) {a : V k} (ha : a ≠ 0) : t S ≤ sec S a :=
  ciInf_le (OrderBot.bddBelow _) (⟨a, ha⟩ : {a : V k // a ≠ 0})

theorem le_t (hk : 0 < k) (S : Finset (V k)) {n : ℕ} (h : ∀ a : V k, a ≠ 0 → n ≤ sec S a) :
    n ≤ t S := by
  have : Nonempty {a : V k // a ≠ 0} :=
    ⟨⟨fun _ => 1, fun h => one_ne_zero (congrFun h ⟨0, hk⟩)⟩⟩
  exact le_ciInf fun a => h a a.2

theorem sum_lam_cube (S : Finset (V k)) (hS : IsCap S) : ∑ a, lam S a ^ 3 = 0 := by
  have h : ∀ a, lam S a ^ 3 = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, chi a (x + y + z) := by
    intro a
    simp only [chi_add_right, ← mul_sum, ← sum_mul]
    unfold lam; ring
  simp only [h]
  rw [sum_comm]
  refine sum_eq_zero fun x hx => ?_
  rw [sum_comm]
  refine sum_eq_zero fun y hy => ?_
  rw [sum_comm]
  refine sum_eq_zero fun z hz => ?_
  rw [sum_chi_left, ite_eq_right]
  intro e
  exact hS x hx y hy (add_eq_zero_V.1 e ▸ hz)

theorem sum_lam_five (S : Finset (V k))
    (hS : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ u ∈ S, x + y + z + u ∉ S) :
    ∑ a, lam S a ^ 5 = 0 := by
  have h : ∀ a, lam S a ^ 5 =
      ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, ∑ u ∈ S, ∑ v ∈ S, chi a (x + y + z + u + v) := by
    intro a
    simp only [chi_add_right, ← mul_sum, ← sum_mul]
    unfold lam; ring
  simp only [h]
  rw [sum_comm]
  refine sum_eq_zero fun x hx => ?_
  rw [sum_comm]
  refine sum_eq_zero fun y hy => ?_
  rw [sum_comm]
  refine sum_eq_zero fun z hz => ?_
  rw [sum_comm]
  refine sum_eq_zero fun u hu => ?_
  rw [sum_comm]
  refine sum_eq_zero fun v hv => ?_
  rw [sum_chi_left, ite_eq_right]
  intro e
  exact hS x hx y hy z hz u hu (add_eq_zero_V.1 e ▸ hv)

/-- The eigenvalue bound for a set all of whose sections have at least `2^k/16` points. -/
theorem lam_ge (S : Finset (V k)) (h : 2 ^ k ≤ 16 * t S) {a : V k} (ha : a ≠ 0) :
    0 ≤ lam S a + (#S - (2 : ℝ) ^ k / 8) := by
  have h1 : 2 ^ k ≤ 16 * sec S a := h.trans (Nat.mul_le_mul_left _ (t_le_sec S ha))
  have h2 : (2 : ℝ) ^ k ≤ 16 * sec S a := by exact_mod_cast h1
  rw [lam_eq]; linarith

/-- Low densities. -/
theorem low_density (S : Finset (V k)) (hS : IsCap S) (h : 2 ^ k ≤ 16 * t S) (h0 : 0 < #S) :
    19 * 2 ^ k < 125 * #S := by
  have h1 : 0 ≤ ∑ a ∈ univ.erase (0 : V k), lam S a ^ 2 * (lam S a + (#S - (2 : ℝ) ^ k / 8)) :=
    sum_nonneg fun a ha => mul_nonneg (sq_nonneg _) (lam_ge S h (ne_of_mem_erase ha))
  have h2 := sum_lam_cube S hS
  have h3 := sum_lam_sq S
  rw [← add_sum_erase _ _ (mem_univ (0 : V k))] at h2 h3
  have h4 : ∑ a ∈ univ.erase (0 : V k), lam S a ^ 2 * (lam S a + (#S - (2 : ℝ) ^ k / 8)) =
      ∑ a ∈ univ.erase (0 : V k), lam S a ^ 3 +
        (∑ a ∈ univ.erase (0 : V k), lam S a ^ 2) * (#S - (2 : ℝ) ^ k / 8) := by
    rw [sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun a _ => by ring
  rw [h4] at h1
  rw [lam_zero] at h2 h3
  have hN : (0 : ℝ) < 2 ^ k := by positivity
  have hs : (0 : ℝ) < #S := by exact_mod_cast h0
  by_contra hc
  have hc' : (125 : ℝ) * #S ≤ 19 * 2 ^ k := by exact_mod_cast not_lt.1 hc
  generalize (2 : ℝ) ^ k = N at *
  generalize (#S : ℝ) = s at *
  rw [show ∑ a ∈ univ.erase (0 : V k), lam S a ^ 3 = -s ^ 3 by linarith,
    show ∑ a ∈ univ.erase (0 : V k), lam S a ^ 2 = N * s - s ^ 2 by linarith] at h1
  have h5 : 0 ≤ s * (-(16 * s ^ 2 - 9 * s * N + N ^ 2)) := by nlinarith
  have h6 := nonneg_of_mul_nonneg_right h5 hs
  nlinarith [mul_nonneg (sub_nonneg.2 hc') hs.le, mul_nonneg (sub_nonneg.2 hc') hN.le, mul_pos hN hN]

/-- No five-term relation forces a small section. -/
theorem exists_five (S : Finset (V k)) (h : 2 ^ k ≤ 16 * t S) (h0 : 0 < #S) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, ∃ u ∈ S, x + y + z + u ∈ S := by
  by_contra hc
  push Not at hc
  have h2 := sum_lam_five S hc
  have h3 := sum_lam_sq S
  rw [← add_sum_erase _ _ (mem_univ (0 : V k)), lam_zero] at h2 h3
  have hN : (0 : ℝ) < 2 ^ k := by positivity
  have hs : (0 : ℝ) < #S := by exact_mod_cast h0
  have hl := fun a (ha : a ∈ univ.erase (0 : V k)) => lam_ge S h (ne_of_mem_erase ha)
  generalize (2 : ℝ) ^ k = N at *
  generalize (#S : ℝ) = s at *
  set c := s - N / 8 with hcdef
  have hc0 : 0 ≤ c := by
    by_contra hneg
    have : 0 ≤ ∑ a ∈ univ.erase (0 : V k), lam S a ^ 5 :=
      sum_nonneg fun a ha => pow_nonneg (by linarith [hl a ha]) 5
    have := pow_pos hs 5
    linarith
  have h1 : ∑ a ∈ univ.erase (0 : V k), (-c ^ 3) * lam S a ^ 2 ≤
      ∑ a ∈ univ.erase (0 : V k), lam S a ^ 5 := by
    refine sum_le_sum fun a ha => ?_
    have h5 := hl a ha
    have h6 : -c ^ 3 ≤ lam S a ^ 3 := by
      rw [← Odd.neg_pow (by decide : Odd 3)]
      exact (Odd.strictMono_pow (by decide : Odd 3)).monotone (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.2 h6) (sq_nonneg (lam S a))]
  rw [← mul_sum] at h1
  rw [show ∑ a ∈ univ.erase (0 : V k), lam S a ^ 5 = -s ^ 5 by linarith,
    show ∑ a ∈ univ.erase (0 : V k), lam S a ^ 2 = N * s - s ^ 2 by linarith] at h1
  have h7 : 0 ≤ s * (c ^ 3 * (N - s) - s ^ 4) := by nlinarith
  have h8 := nonneg_of_mul_nonneg_right h7 hs
  obtain ⟨e, he⟩ : ∃ e, e = N / 8 := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  have hsc : s = c + e := by rw [he, hcdef]; ring
  have hNe : N = 8 * e := by rw [he]; ring
  rw [hsc, hNe] at h8
  -- `(c+e)^4 - 7 e c^3 + c^4 > 0`
  have h9 : c ^ 3 * (8 * e - (c + e)) - (c + e) ^ 4 =
      -(2 * (c ^ 2 - 3 / 4 * c * e) ^ 2 + 39 / 8 * (c * e) ^ 2 + 4 * c * e ^ 3 + e ^ 4) := by ring
  rw [h9] at h8
  have : 0 < e ^ 4 := by positivity
  have : 0 ≤ 4 * c * e ^ 3 := by positivity
  nlinarith [sq_nonneg (c ^ 2 - 3 / 4 * c * e), sq_nonneg (c * e)]

end BHW
