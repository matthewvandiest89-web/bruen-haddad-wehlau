import BHW.Mid.Flags

/-! # Averages of pair functions over patterns

`pv G S r y w` is the value of a function `G` at the flags of `y` and `w` and the size of `A_{y+w}`.
`tot G K` is the sum of `pv G K r y w` over all bases `(r, y, w)` of `F₂^6`.  It is invariant under
`GL(6,2)`, and its sum over all patterns of `S` is a positive multiple of `Σ_{r,y,w} pv G S r y w`. -/

open Finset Matrix

namespace BHW
variable {k n m : ℕ}

abbrev Flag := ℕ × ℕ × ℕ

def pv (G : Flag → Flag → ℕ → ℝ) (S : Finset (V k)) (r : Fin 4 → V k) (y w : V k) : ℝ :=
  G (fl S r y) (fl S r w) #(sl S r (y + w))

theorem lin_comp (z : Fin n → V k) (r : Fin m → V n) (u : V m) :
    lin (fun i => lin z (r i)) u = lin z (lin r u) := by
  have : lin (fun i => lin z (r i)) = (lin z).comp (lin r) := lin_ext fun i => by simp
  rw [this]; rfl

theorem sl_pat (S : Finset (V k)) (z : Fin n → V k) (r : Fin 4 → V n) (y : V n) :
    sl (pat S z) r y = sl S (fun i => lin z (r i)) (lin z y) := by
  ext u; simp [sl, lin_comp]

theorem pv_pat (G : Flag → Flag → ℕ → ℝ) (S : Finset (V k)) (z : Fin n → V k)
    (r : Fin 4 → V n) (y w : V n) :
    pv G (pat S z) r y w = pv G S (fun i => lin z (r i)) (lin z y) (lin z w) := by
  simp only [pv, fl, sl_pat, map_add, map_zero]

/-- Six points as four roots and two further points. -/
def six (r : Fin 4 → V k) (y w : V k) : Fin 6 → V k := ![r 0, r 1, r 2, r 3, y, w]

def sixEquiv : (Fin 6 → V k) ≃ (Fin 4 → V k) × V k × V k where
  toFun z := (![z 0, z 1, z 2, z 3], z 4, z 5)
  invFun p := six p.1 p.2.1 p.2.2
  left_inv z := by ext1 i; fin_cases i <;> rfl
  right_inv p := by
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    ext1 i; fin_cases i <;> rfl

/-- The roots and points of a tuple. -/
def pz (G : Flag → Flag → ℕ → ℝ) (S : Finset (V k)) (z : Fin 6 → V k) : ℝ :=
  pv G S ![z 0, z 1, z 2, z 3] (z 4) (z 5)

theorem pz_pat (G : Flag → Flag → ℕ → ℝ) (S : Finset (V k)) (z : Fin n → V k) (v : Fin 6 → V n) :
    pz G (pat S z) v = pz G S fun i => lin z (v i) := by
  rw [pz, pv_pat, pz]
  congr 1
  ext1 i; fin_cases i <;> rfl

theorem sum_pz (G : Flag → Flag → ℕ → ℝ) (S : Finset (V k)) :
    ∑ z, pz G S z = ∑ r, ∑ y, ∑ w, pv G S r y w := by
  have h : ∑ z, pz G S z = ∑ p : (Fin 4 → V k) × V k × V k, pv G S p.1 p.2.1 p.2.2 :=
    Fintype.sum_equiv sixEquiv _ _ fun _ => rfl
  rw [h, Fintype.sum_prod_type]
  exact sum_congr rfl fun r _ => Fintype.sum_prod_type _

/-- The bases of `F₂^n`, as tuples. -/
abbrev Bas (m n : ℕ) : Type := {v : Fin m → V n // Function.Injective (lin v)}

noncomputable instance : Fintype (Bas m n) := Fintype.ofFinite _

theorem card_Bas (h : m ≤ n) : Fintype.card (Bas m n) = ∏ i : Fin m, (2 ^ n - 2 ^ i.val) := by
  have h1 := card_linearIndependent (K := ZMod 2) (V := V n) (k := m) (by simpa using h)
  rw [← Nat.card_eq_fintype_card]
  simp only [ZMod.card, Module.finrank_fin_fun] at h1
  rw [← h1]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun v => ?_)
  exact linearIndependent_iff_injective_fintypeLinearCombination.symm

/-- Sum over all bases of `F₂^6`. -/
noncomputable def tot (G : Flag → Flag → ℕ → ℝ) (K : Finset (V 6)) : ℝ := ∑ v : Bas 6 6, pz G K v.1

theorem sum_tot (G : Flag → Flag → ℕ → ℝ) (S : Finset (V k)) :
    ∑ z : Fin 6 → V k, tot G (pat S z) =
      Fintype.card (Bas 6 6) * ∑ r, ∑ y, ∑ w, pv G S r y w := by
  unfold tot
  rw [sum_comm, ← sum_pz]
  rw [sum_congr rfl fun v _ => ?_, sum_const, card_univ, nsmul_eq_mul]
  obtain ⟨g, hg⟩ := exists_equiv v.1 fun x hx => v.2 (by simpa using hx)
  rw [← sum_act g (pz G S)]
  refine sum_congr rfl fun z _ => ?_
  rw [pz_pat]
  congr 1
  ext1 i
  change _ = lin z (g (Pi.single i 1))
  rw [hg]; simp

/-- `tot` is invariant under `GL(6,2)`. -/
theorem tot_equiv (G : Flag → Flag → ℕ → ℝ) (K : Finset (V 6)) (g : V 6 ≃ₗ[ZMod 2] V 6) :
    tot G ({v | g v ∈ K} : Finset (V 6)) = tot G K := by
  have hp : ({v | g v ∈ K} : Finset (V 6)) = pat K fun i => g (Pi.single i 1) := by
    have : lin (fun i => g (Pi.single i 1)) = g.toLinearMap := lin_ext fun i => by simp
    ext v; simp [pat, this]
  have hl : ∀ v : Fin 6 → V 6, lin (fun i => g (v i)) = g.toLinearMap.comp (lin v) :=
    fun v => lin_ext fun i => by simp
  have hl' : ∀ v : Fin 6 → V 6, lin (fun i => g.symm (v i)) = g.symm.toLinearMap.comp (lin v) :=
    fun v => lin_ext fun i => by simp
  have h1 : ∀ x, lin (fun i => g (Pi.single i 1)) x = g x := fun x => by
    rw [show lin (fun i => g (Pi.single i 1)) = g.toLinearMap from lin_ext fun i => by simp]; rfl
  unfold tot
  rw [hp]
  let e : Bas 6 6 ≃ Bas 6 6 :=
    { toFun := fun v => ⟨fun i => g (v.1 i), by
        rw [hl]; exact g.injective.comp v.2⟩
      invFun := fun v => ⟨fun i => g.symm (v.1 i), by
        rw [hl']; exact g.symm.injective.comp v.2⟩
      left_inv := fun v => Subtype.ext (funext fun i => g.symm_apply_apply _)
      right_inv := fun v => Subtype.ext (funext fun i => g.apply_symm_apply _) }
  refine Fintype.sum_equiv e _ _ fun v => ?_
  rw [pz_pat]; simp only [h1]; rfl

end BHW
