import BHW.Mid.Spectral
import BHW.Mid.Pattern

/-! # Flags and the two positive forms

For four roots `r` and a further point `y` let `A_y = {u ∈ F₂^4 | y + r(u) ∈ S}`.  The flag of `y`
consists of three numbers: `e(A_0, A_0)`, `|A_y|` and `e(A_0, A_y)`, where `e(P, A)` counts the
solutions of `p + p' = a + a'`. -/

open Finset Matrix

namespace BHW
variable {k n : ℕ}

/-- Number of `a ∈ A` with `a + u ∈ A`. -/
def corr (A : Finset (V n)) (u : V n) : ℕ := #{a ∈ A | a + u ∈ A}

/-- Number of solutions of `p + p' = a + a'` with `p, p' ∈ P` and `a, a' ∈ A`. -/
def en (P A : Finset (V n)) : ℕ := ∑ u, corr P u * corr A u

/-- The points `u` of `F₂^4` with `y + r(u) ∈ S`. -/
def sl (S : Finset (V k)) (r : Fin 4 → V k) (y : V k) : Finset (V 4) := {u | y + lin r u ∈ S}

/-- The flag of `y`. -/
def fl (S : Finset (V k)) (r : Fin 4 → V k) (y : V k) : ℕ × ℕ × ℕ :=
  (en (sl S r 0) (sl S r 0), #(sl S r y), en (sl S r 0) (sl S r y))

theorem card_translate (A : Finset (V n)) (v : V n) : #{u | u + v ∈ A} = #A := by
  refine card_bij' (fun u _ => u + v) (fun u _ => u + v) ?_ ?_ ?_ ?_ <;>
    simp [add_assoc, add_self_V]

theorem corr_translate (A : Finset (V n)) (v u : V n) :
    corr {u | u + v ∈ A} u = corr A u := by
  unfold corr
  have h : ∀ a : V n, a + (v + (u + v)) = a + u := fun a => by
    rw [add_comm u v, ← add_assoc v, add_self_V, zero_add]
  refine card_bij' (fun u _ => u + v) (fun u _ => u + v) ?_ ?_ ?_ ?_ <;>
    simp +contextual [add_assoc, add_self_V, add_comm v u, h]

theorem sl_translate (S : Finset (V k)) (r : Fin 4 → V k) (y : V k) (v : V 4) :
    sl S r (y + lin r v) = ({u | u + v ∈ sl S r y} : Finset (V 4)) := by
  ext u; simp [sl, add_assoc, add_comm (lin r v)]

theorem fl_translate (S : Finset (V k)) (r : Fin 4 → V k) (y : V k) (v : V 4) :
    fl S r (y + lin r v) = fl S r y := by
  have h1 : #(sl S r (y + lin r v)) = #(sl S r y) := by
    rw [sl_translate]; exact card_translate _ _
  have h2 : ∀ u, corr (sl S r (y + lin r v)) u = corr (sl S r y) u := fun u => by
    rw [sl_translate]; exact corr_translate _ _ _
  simp only [fl, en, h1, h2]

/-- The flag form. -/
theorem flag_form (S : Finset (V k)) (r : Fin 4 → V k) (φ : ℕ × ℕ × ℕ → ℝ) :
    0 ≤ ∑ y, ∑ w, φ (fl S r y) * φ (fl S r w) := by
  rw [← sum_mul_sum]; exact mul_self_nonneg _

theorem card_sl (S : Finset (V k)) (r : Fin 4 → V k) (y : V k) :
    (#(sl S r y) : ℝ) = ∑ u, ind S (y + lin r u) := by simp [sl, ind]

theorem sum_card_sl (S : Finset (V k)) (r : Fin 4 → V k) (f : V k → ℝ)
    (hf : ∀ y v, f (y + lin r v) = f y) :
    ∑ y, ∑ w, f y * f w * #(sl S r (y + w)) = 16 * ∑ y, ∑ w, f y * f w * ind S (y + w) := by
  simp only [card_sl, mul_sum (s := univ (α := V 4))]
  have h : ∀ u : V 4, ∑ y, ∑ w, f y * f w * ind S (y + w + lin r u)
      = ∑ y, ∑ w, f y * f w * ind S (y + w) := by
    intro u
    refine Fintype.sum_equiv (Equiv.addRight (lin r u)) _ _ fun y => sum_congr rfl fun w _ => ?_
    simp only [Equiv.coe_addRight, hf]
    rw [add_right_comm]
  calc _ = ∑ y, ∑ u : V 4, ∑ w, f y * f w * ind S (y + w + lin r u) :=
        sum_congr rfl fun y _ => sum_comm
    _ = ∑ u : V 4, ∑ y, ∑ w, f y * f w * ind S (y + w + lin r u) := sum_comm
    _ = _ := by simp only [h]; simp [ZMod.card]

/-- The spectral form, for `d = |S|/2^k` and all sections of size at least `2^k/16`. -/
theorem spec_form (S : Finset (V k)) (d : ℝ) (hd : (#S : ℝ) = d * 2 ^ k) (hd0 : 1 / 8 ≤ d)
    (hs : ∀ a : V k, a ≠ 0 → 2 ^ k ≤ 16 * sec S a) (r : Fin 4 → V k) (φ : ℕ × ℕ × ℕ → ℝ) :
    0 ≤ ∑ y, ∑ w, (φ (fl S r y) * φ (fl S r w) * (#(sl S r (y + w)) + 2 - 32 * d)
      + (8 * d - 1) * (φ (fl S r y) ^ 2 + φ (fl S r w) ^ 2)) := by
  have hN : (0 : ℝ) < 2 ^ k := by positivity
  set f : V k → ℝ := fun y => φ (fl S r y) with hf
  have h1 := spectral S ((d - 1 / 8) * 2 ^ k) (by nlinarith) (fun a ha => by
    have : (2 : ℝ) ^ k ≤ 16 * sec S a := by exact_mod_cast hs a ha
    rw [lam_eq, hd]; linarith) f
  have h2 := sum_card_sl S r f fun y v => by simp only [hf, fl_translate]
  have h3 : ∑ y, ∑ w, (f y * f w * (#(sl S r (y + w)) + 2 - 32 * d)
      + (8 * d - 1) * (f y ^ 2 + f w ^ 2)) =
      ∑ y, ∑ w, f y * f w * #(sl S r (y + w)) + (2 - 32 * d) * (∑ x, f x) ^ 2
        + (16 * d - 2) * 2 ^ k * ∑ x, f x ^ 2 := by
    rw [sq (∑ x, f x), sum_mul_sum]
    have e1 : ∑ y : V k, ∑ _w : V k, f y ^ 2 = 2 ^ k * ∑ x, f x ^ 2 := by
      simp [ZMod.card, mul_sum]
    have e2 : ∑ _y : V k, ∑ w : V k, f w ^ 2 = 2 ^ k * ∑ x, f x ^ 2 := by simp [ZMod.card]
    calc _ = ∑ y, ∑ w, (f y * f w * #(sl S r (y + w)) + (2 - 32 * d) * (f y * f w)
          + (8 * d - 1) * f y ^ 2 + (8 * d - 1) * f w ^ 2) :=
          sum_congr rfl fun y _ => sum_congr rfl fun w _ => by ring
      _ = _ := by simp only [sum_add_distrib, ← mul_sum, e1, e2]; ring
  rw [h3, h2]
  rw [hd] at h1
  have h4 : 2 ^ k * 0 ≤ 2 ^ k * (16 * ∑ y, ∑ w, f y * f w * ind S (y + w)
      + (2 - 32 * d) * (∑ x, f x) ^ 2 + (16 * d - 2) * 2 ^ k * ∑ x, f x ^ 2) := by
    linarith
  exact le_of_mul_le_mul_left h4 hN

end BHW
