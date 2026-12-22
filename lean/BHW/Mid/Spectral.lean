import BHW.Basic

/-! # The two inequalities that use the hyperplane sections

`S` is a set in `F₂^k`, `N = 2^k`, and `c` satisfies `λ_a + c ≥ 0` for all `a ≠ 0`.
* `spectral`: for every `f`, `Σ_{y,w ∈ ...} f(y) f(w) 1_S(y+w) + c Σ f² ≥ (|S| + c)/N (Σ f)²`.
* `moment`: `Σ_a λ_a² (λ_a + c) p(λ_a)² ≥ |S|² (|S| + c) p(|S|)²`. -/

open Finset Matrix

namespace BHW
variable {k : ℕ}

/-- Indicator of `S` with real values. -/
def ind (S : Finset (V k)) (x : V k) : ℝ := if x ∈ S then 1 else 0

/-- Fourier transform. -/
def ft (f : V k → ℝ) (a : V k) : ℝ := ∑ x, f x * chi a x

theorem ft_ind (S : Finset (V k)) (a : V k) : ft (ind S) a = lam S a := by
  simp [ft, ind, lam, Finset.sum_ite_mem]

theorem ft_zero (f : V k → ℝ) : ft f 0 = ∑ x, f x := by simp [ft]

private theorem add_eq_zero_V {x y : V k} : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    have := congrArg (· + y) h
    simpa [add_assoc, add_self_V] using this
  · rintro rfl; exact add_self_V x

/-- Plancherel. -/
theorem sum_ft_sq (f : V k → ℝ) : ∑ a, ft f a ^ 2 = 2 ^ k * ∑ x, f x ^ 2 := by
  have h : ∀ a, ft f a ^ 2 = ∑ x, ∑ y, f x * f y * chi a (x + y) := by
    intro a; rw [sq, ft, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [chi_add_right]; ring
  simp only [h]
  rw [sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, sum_chi_left, add_eq_zero_V]
  simp; ring

/-- The quadratic form of the Cayley graph in Fourier coordinates. -/
theorem sum_lam_ft_sq (S : Finset (V k)) (f : V k → ℝ) :
    ∑ a, lam S a * ft f a ^ 2 = 2 ^ k * ∑ y, ∑ w, f y * f w * ind S (y + w) := by
  have h : ∀ a, lam S a * ft f a ^ 2
      = ∑ y, ∑ w, ∑ s ∈ S, f y * f w * chi a (s + (y + w)) := by
    intro a; rw [sq, ft, sum_mul_sum, lam, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [chi_add_right, chi_add_right]; ring
  simp only [h]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, sum_chi_left, add_eq_zero_V, ind]
  simp only [Finset.sum_ite_eq']
  split_ifs <;> ring

theorem spectral (S : Finset (V k)) (c : ℝ) (hc0 : 0 ≤ c) (hc : ∀ a ≠ 0, 0 ≤ lam S a + c) (f : V k → ℝ) :
    (#S + c) * (∑ x, f x) ^ 2 ≤
      2 ^ k * (∑ y, ∑ w, f y * f w * ind S (y + w)) + c * 2 ^ k * ∑ x, f x ^ 2 := by
  have h1 : ∑ a, (lam S a + c) * ft f a ^ 2 =
      2 ^ k * (∑ y, ∑ w, f y * f w * ind S (y + w)) + c * 2 ^ k * ∑ x, f x ^ 2 := by
    simp only [add_mul, sum_add_distrib, sum_lam_ft_sq, ← mul_sum, sum_ft_sq]; ring
  rw [← h1]
  have h2 := single_le_sum (f := fun a => (lam S a + c) * ft f a ^ 2) (s := univ) (fun a _ => ?_)
    (mem_univ 0)
  · simpa [ft_zero] using h2
  · by_cases h0 : a = 0
    · subst h0
      have : 0 ≤ lam S 0 + c := by rw [lam_zero]; positivity
      exact mul_nonneg this (sq_nonneg _)
    · exact mul_nonneg (hc a h0) (sq_nonneg _)

theorem moment (S : Finset (V k)) (c : ℝ) (hc0 : 0 ≤ c) (hc : ∀ a ≠ 0, 0 ≤ lam S a + c)
    (p : ℝ → ℝ) :
    (#S : ℝ) ^ 2 * (#S + c) * p #S ^ 2 ≤ ∑ a, lam S a ^ 2 * (lam S a + c) * p (lam S a) ^ 2 := by
  have h2 := single_le_sum (f := fun a => lam S a ^ 2 * (lam S a + c) * p (lam S a) ^ 2)
    (s := univ) (fun a _ => ?_) (mem_univ 0)
  · simpa using h2
  · by_cases h0 : a = 0
    · subst h0
      have : 0 ≤ lam S 0 + c := by rw [lam_zero]; positivity
      positivity
    · have := hc a h0
      positivity

/-- Number of zero-sum `j`-tuples of points of `S`. -/
def zt (S : Finset (V k)) (j : ℕ) : ℕ := #{x : Fin j → V k | (∀ i, x i ∈ S) ∧ ∑ i, x i = 0}

theorem chi_sum {j : ℕ} (a : V k) (x : Fin j → V k) : chi a (∑ i, x i) = ∏ i, chi a (x i) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Fin.sum_univ_succ, Fin.prod_univ_succ, chi_add_right, ih]

theorem sum_lam_pow (S : Finset (V k)) (j : ℕ) : ∑ a, lam S a ^ j = 2 ^ k * zt S j := by
  have h : ∀ a, lam S a ^ j = ∑ x ∈ Fintype.piFinset fun _ : Fin j => S, chi a (∑ i, x i) := by
    intro a
    simp only [chi_sum]
    rw [← Finset.prod_univ_sum]; simp [lam]
  simp only [h]
  rw [sum_comm]
  simp only [sum_chi_left]
  rw [← sum_filter, sum_const, zt]
  have : (Fintype.piFinset fun _ : Fin j => S).filter (fun x => ∑ i, x i = 0)
      = univ.filter fun x : Fin j → V k => (∀ i, x i ∈ S) ∧ ∑ i, x i = 0 := by
    ext x; simp [Fintype.mem_piFinset]
  rw [this]; simp [mul_comm]

end BHW
