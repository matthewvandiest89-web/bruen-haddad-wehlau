import BHW.Mid.Cert

/-! # Nonnegativity of a polynomial of degree 7 on an interval (Bernstein coefficients) -/

namespace BHW

/-- Coefficient of `x^(7-i) y^i` in `(A x + B y)^j (x + y)^(7-j)`. -/
def bcf (A B : ℤ) (j i : ℕ) : ℤ := ((List.range (i + 1)).map fun a =>
  (j.choose a * (7 - j).choose (i - a) : ℕ) * B ^ a * A ^ (j - a)).sum

def bern (c : List ℤ) (A B : ℤ) (i : ℕ) : ℤ := ((List.range 8).map fun j => c.getD j 0 * bcf A B j i).sum

def bernB (c : List ℤ) (A B : ℕ) : Bool := Nat.blt A B && (List.range 8).all fun i => decide (0 ≤ bern c A B i)

def ev (c : List ℤ) (p : ℝ) : ℝ := ((List.range 8).map fun j => (c.getD j 0 : ℝ) * p ^ j).sum

theorem bcf_eq (A B : ℤ) (x y : ℝ) (j : ℕ) (hj : j < 8) :
    (A * x + B * y) ^ j * (x + y) ^ (7 - j) =
      ((List.range 8).map fun i => (bcf A B j i : ℝ) * (x ^ (7 - i) * y ^ i)).sum := by
  interval_cases j <;>
    simp [bcf, List.range_succ, Nat.choose] <;> ring

theorem ev_nonneg {c : List ℤ} {A B : ℕ} (h : bernB c A B = true) {p : ℝ} (hA : (A : ℝ) ≤ p)
    (hB : p ≤ B) : 0 ≤ ev c p := by
  simp only [bernB, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨hAB, h⟩ := h
  have hAB' : (A : ℝ) < B := by exact_mod_cast hAB
  set x : ℝ := B - p with hx
  set y : ℝ := p - A with hy
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hw : 0 < x + y := by linarith
  have hp : p * (x + y) = A * x + B * y := by rw [hx, hy]; ring
  have e1 : ∀ j < 8, p ^ j * (x + y) ^ 7 = (((A : ℤ) : ℝ) * x + ((B : ℤ) : ℝ) * y) ^ j * (x + y) ^ (7 - j) := by
    intro j hj
    push_cast
    rw [← hp, mul_pow, mul_assoc, ← pow_add]; congr 2; omega
  have e2 : ev c p * (x + y) ^ 7
      = ((List.range 8).map fun i => (bern c A B i : ℝ) * (x ^ (7 - i) * y ^ i)).sum := by
    have e3 : ∀ j < 8, p ^ j * (x + y) ^ 7 =
      ((List.range 8).map fun i => (bcf A B j i : ℝ) * (x ^ (7 - i) * y ^ i)).sum := fun j hj => by
        rw [e1 j hj, bcf_eq _ _ _ _ _ hj]
    have : ev c p * (x + y) ^ 7 = ((List.range 8).map fun j => (c.getD j 0 : ℝ) * (p ^ j * (x + y) ^ 7)).sum := by
      simp only [ev, ← List.sum_map_mul_right, mul_assoc]
    rw [this]
    have e4 : ∀ (f : ℕ → ℝ), ((List.range 8).map f).sum = ∑ j ∈ Finset.range 8, f j := fun f => by
      rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    have e5 : ∀ (f : ℕ → ℤ), ((List.range 8).map f).sum = ∑ j ∈ Finset.range 8, f j := fun f => by
      rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    simp only [bern, e4, e5] at *
    rw [Finset.sum_congr rfl fun j hj => by rw [e3 j (Finset.mem_range.1 hj)]]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e3 : 0 ≤ ev c p * (x + y) ^ 7 := by
    rw [e2]
    refine List.sum_nonneg fun v hv => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
    have : (0 : ℝ) ≤ bern c A B i := by exact_mod_cast h i (List.mem_range.1 hi)
    positivity
  exact nonneg_of_mul_nonneg_left e3 (by positivity)

end BHW
