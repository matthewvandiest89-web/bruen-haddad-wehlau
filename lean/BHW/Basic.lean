import Mathlib

/-! # Definitions, and characters of `F₂^k` -/

open Finset Matrix

namespace BHW

/-- The space `F₂^k`. -/
abbrev V (k : ℕ) := Fin k → ZMod 2

/-- A cap: no `x, y ∈ S` have `x + y ∈ S`.  See `isCap_iff` for the usual form. -/
def IsCap {k : ℕ} (S : Finset (V k)) : Prop := ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S

/-- Size of the section of `S` by the hyperplane `a^⊥`. -/
def sec {k : ℕ} (S : Finset (V k)) (a : V k) : ℕ := #{x ∈ S | a ⬝ᵥ x = 0}

/-- `t(S)`: the smallest section of `S` by a hyperplane through the origin. -/
noncomputable def t {k : ℕ} (S : Finset (V k)) : ℕ := ⨅ a : {a : V k // a ≠ 0}, sec S a

/-- `τ(k)`: the largest value of `t(S)` over all caps `S` in `F₂^k`. -/
noncomputable def tau (k : ℕ) : ℕ := sSup {n | ∃ S : Finset (V k), IsCap S ∧ t S = n}

/-- The middle densities: every cap with `19/125 ≤ |S|/2^k ≤ 3/10` has a hyperplane section with
fewer than `2^k/16` points. -/
def Middle : Prop := ∀ (k : ℕ) (S : Finset (V k)), IsCap S → 19 * 2 ^ k ≤ 125 * #S →
  10 * #S ≤ 3 * 2 ^ k → ∃ a : V k, a ≠ 0 ∧ 16 * sec S a < 2 ^ k

theorem add_self_V {k : ℕ} (x : V k) : x + x = 0 := by
  ext i; exact CharTwo.add_self_eq_zero (x i)

theorem isCap_iff {k : ℕ} (S : Finset (V k)) :
    IsCap S ↔ 0 ∉ S ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ∉ S := by
  constructor
  · intro h
    exact ⟨fun h0 => h 0 h0 0 h0 (by simpa using h0), fun x hx y hy _ => h x hx y hy⟩
  · rintro ⟨h0, h⟩ x hx y hy
    by_cases hxy : x = y
    · subst hxy; rwa [add_self_V]
    · exact h x hx y hy hxy

/-- The real character `x ↦ (-1)^(a·x)`. -/
def chi {k : ℕ} (a x : V k) : ℝ := if a ⬝ᵥ x = 0 then 1 else -1

section chi
variable {k : ℕ}

private theorem zmod2_cases (u : ZMod 2) : u = 0 ∨ u = 1 := by
  revert u; decide

theorem chi_add_right (a x y : V k) : chi a (x + y) = chi a x * chi a y := by
  unfold chi
  rw [dotProduct_add]
  rcases zmod2_cases (a ⬝ᵥ x) with h | h <;> rcases zmod2_cases (a ⬝ᵥ y) with h' | h' <;>
    simp [h, h', show (1 : ZMod 2) + 1 = 0 from rfl]

theorem chi_comm (a x : V k) : chi a x = chi x a := by
  unfold chi; rw [dotProduct_comm]

theorem chi_add_left (a b x : V k) : chi (a + b) x = chi a x * chi b x := by
  rw [chi_comm, chi_add_right, chi_comm x a, chi_comm x b]

@[simp] theorem chi_zero_left (x : V k) : chi 0 x = 1 := by simp [chi]
@[simp] theorem chi_zero_right (a : V k) : chi a 0 = 1 := by simp [chi]

theorem chi_mul_self (a x : V k) : chi a x * chi a x = 1 := by
  unfold chi; split_ifs <;> norm_num

theorem sum_chi_right (a : V k) : ∑ x, chi a x = if a = 0 then (2 : ℝ) ^ k else 0 := by
  split_ifs with h
  · subst h; simp [ZMod.card]
  · obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra hc; push Not at hc; exact h (funext hc)
    have hi1 : a i = 1 := (zmod2_cases (a i)).resolve_left hi
    have h1 : chi a (Pi.single i 1) = -1 := by simp [chi, hi1]
    have h2 : ∑ x, chi a x = ∑ x, chi a (x + Pi.single i 1) :=
      (Fintype.sum_equiv (Equiv.addRight (Pi.single i 1)) _ _ fun x => rfl).symm
    simp only [chi_add_right, h1, ← Finset.sum_mul] at h2
    linarith

theorem sum_chi_left (x : V k) : ∑ a, chi a x = if x = 0 then (2 : ℝ) ^ k else 0 := by
  simp only [chi_comm _ x]; exact sum_chi_right x

/-- The eigenvalue `λ_a = Σ_{x ∈ S} (-1)^(a·x)` of the Cayley graph of `S`. -/
def lam (S : Finset (V k)) (a : V k) : ℝ := ∑ x ∈ S, chi a x

theorem lam_eq (S : Finset (V k)) (a : V k) : lam S a = 2 * (sec S a : ℝ) - #S := by
  have h : ∀ x ∈ S, chi a x = 2 * (if a ⬝ᵥ x = 0 then (1 : ℝ) else 0) - 1 := by
    intro x _; unfold chi; split_ifs <;> norm_num
  rw [lam, sum_congr rfl h, sum_sub_distrib, ← mul_sum, sum_boole]
  simp [sec]

@[simp] theorem lam_zero (S : Finset (V k)) : lam S 0 = #S := by simp [lam]

theorem sum_lam_sq (S : Finset (V k)) : ∑ a, lam S a ^ 2 = 2 ^ k * #S := by
  have h : ∀ a, lam S a ^ 2 = ∑ x ∈ S, ∑ y ∈ S, chi a (x + y) := by
    intro a; rw [sq, lam, sum_mul_sum]; simp only [chi_add_right]
  simp only [h]
  rw [sum_comm]
  have h2 : ∀ x ∈ S, ∑ a, ∑ y ∈ S, chi a (x + y) = 2 ^ k := by
    intro x hx
    rw [sum_comm]
    simp only [sum_chi_left]
    have h3 : ∀ y, x + y = 0 ↔ y = x := by
      intro y
      constructor
      · intro h; have := congrArg (x + ·) h; simpa [← add_assoc, add_self_V] using this
      · rintro rfl; exact add_self_V _
    simp [h3, hx]
  rw [sum_congr rfl h2]; simp [mul_comm]

end chi

end BHW
