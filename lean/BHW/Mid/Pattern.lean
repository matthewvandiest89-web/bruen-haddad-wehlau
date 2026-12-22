import BHW.Basic

/-! # Random linear maps `F₂^6 → F₂^k`

A tuple `z` of six points of `F₂^k` is the linear map `lin z`.  The pattern of `S` along `z` is the
set `pat S z = {v | lin z v ∈ S}` in `F₂^6`.  Sums over all `z` do not change under an invertible
change of coordinates of `F₂^6`. -/

open Finset Matrix

namespace BHW
variable {k n : ℕ}

/-- The linear map `F₂^n → F₂^k` that sends the `i`-th unit vector to `z i`. -/
def lin (z : Fin n → V k) : V n →ₗ[ZMod 2] V k := Fintype.linearCombination (ZMod 2) z

theorem lin_apply (z : Fin n → V k) (v : V n) : lin z v = ∑ i, v i • z i :=
  Fintype.linearCombination_apply ..

@[simp] theorem lin_single (z : Fin n → V k) (i : Fin n) : lin z (Pi.single i 1) = z i := by
  simp [lin_apply, Pi.single_apply]

theorem lin_ext {f g : V n →ₗ[ZMod 2] V k} (h : ∀ i, f (Pi.single i 1) = g (Pi.single i 1)) :
    f = g := LinearMap.pi_ext' fun i => LinearMap.ext_ring (h i)

/-- The labelled pattern of `S` along `z`. -/
def pat (S : Finset (V k)) (z : Fin n → V k) : Finset (V n) := {v | lin z v ∈ S}

@[simp] theorem mem_pat {S : Finset (V k)} {z : Fin n → V k} {v : V n} :
    v ∈ pat S z ↔ lin z v ∈ S := by simp [pat]

theorem pat_isCap {S : Finset (V k)} (hS : IsCap S) (z : Fin n → V k) : IsCap (pat S z) := by
  intro x hx y hy
  simp only [mem_pat, map_add] at *
  exact hS _ hx _ hy

/-- Change of coordinates of the parameter `z`. -/
def act (g : V n ≃ₗ[ZMod 2] V n) (z : Fin n → V k) : Fin n → V k := fun i => lin z (g (Pi.single i 1))

theorem lin_act (g : V n ≃ₗ[ZMod 2] V n) (z : Fin n → V k) (v : V n) :
    lin (act g z) v = lin z (g v) := by
  have : lin (act g z) = (lin z).comp g.toLinearMap := lin_ext fun i => by simp [act]
  rw [this]; rfl

def actEquiv (g : V n ≃ₗ[ZMod 2] V n) : (Fin n → V k) ≃ (Fin n → V k) where
  toFun := act g
  invFun := act g.symm
  left_inv z := by ext1 i; simp only [act, lin_act]; simp
  right_inv z := by ext1 i; simp only [act, lin_act]; simp

theorem sum_act {M : Type*} [AddCommMonoid M] (g : V n ≃ₗ[ZMod 2] V n)
    (F : (Fin n → V k) → M) : ∑ z, F (act g z) = ∑ z, F z :=
  Fintype.sum_equiv (actEquiv g) _ _ fun _ => rfl

/-- A family of `n` independent vectors of `F₂^n` is the image of the unit vectors. -/
theorem exists_equiv (v : Fin n → V n) (h : ∀ x, lin v x = 0 → x = 0) :
    ∃ g : V n ≃ₗ[ZMod 2] V n, ∀ x, g x = lin v x := by
  have hi : Function.Injective (lin v) := (injective_iff_map_eq_zero _).2 h
  exact ⟨LinearEquiv.ofInjectiveEndo (lin v) hi, fun x => rfl⟩

end BHW
