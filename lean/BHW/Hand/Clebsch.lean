import BHW.Basic

/-! # The Clebsch cap, its blow-ups, and the finite facts about it -/

open Finset Matrix

namespace BHW

/-- The Clebsch cap `C = {e₁, e₂, e₃, e₄, e₁+e₂+e₃+e₄}` in `F₂^4`. -/
def clebschCap : Finset (V 4) :=
  {![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 1, 1, 1]}

/-- The first four coordinates of a vector (padded with zeros when `k < 4`). -/
def firstFour {k : ℕ} (x : V k) : V 4 := fun i => if h : (i : ℕ) < k then x ⟨i, h⟩ else 0

/-- `C × F₂^(k-4)`: the vectors whose first four coordinates form a point of `C`. -/
def clebschBlowup (k : ℕ) : Finset (V k) := {x | firstFour x ∈ clebschCap}

theorem clebsch_card : #clebschCap = 5 := by decide

theorem clebsch_sum_not_mem : ∀ a ∈ clebschCap, ∀ b ∈ clebschCap, a + b ∉ clebschCap := by decide

theorem clebsch_compl : ∀ w : V 4, w ∉ clebschCap →
    ∃ a ∈ clebschCap, ∃ b ∈ clebschCap, a + b = w := by decide

theorem clebsch_translate : ∀ s : V 4, (∀ x ∈ clebschCap, x + s ∈ clebschCap) → s = 0 := by decide

theorem clebsch_functional : ∀ c ∈ clebschCap, ∃ a : V 4, a ≠ 0 ∧
    ∀ c' ∈ clebschCap, a ⬝ᵥ c' = 0 → c' = c := by decide +kernel

theorem clebsch_section : ∀ a : V 4, a ≠ 0 → ∃ c ∈ clebschCap, a ⬝ᵥ c = 0 := by decide +kernel

/-- The ten nonzero sums of two points of `C`. -/
def tenSums : Finset (V 4) := {w | w ∉ clebschCap ∧ w ≠ 0}

private theorem petersen : ∀ B ∈ tenSums.powerset,
    (∀ x ∈ B, ∀ y ∈ B, x + y ∉ clebschCap) →
      #B ≤ 4 ∧ (#B = 4 → ∃ f ∈ clebschCap, insert 0 B = clebschCap.image (· + f)) := by
  decide +kernel

/-- An independent set of the Clebsch graph has at most five points, with equality only for the
translates of `C`. -/
theorem clebsch_independent (A : Finset (V 4)) (hA : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ clebschCap) :
    #A ≤ 5 ∧ (#A = 5 → ∃ f : V 4, ∀ x, x ∈ A ↔ x + f ∈ clebschCap) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  have inj : Function.Injective fun x : V 4 => x + p := add_left_injective p
  have hpp : ∀ x : V 4, x + p + p = x := fun x => by rw [add_assoc, add_self_V, add_zero]
  set A' := A.image (· + p) with hA'
  have h0 : (0 : V 4) ∈ A' := mem_image.2 ⟨p, hp, add_self_V p⟩
  have hc : #A' = #A := card_image_of_injective _ inj
  have hind : ∀ x ∈ A', ∀ y ∈ A', x + y ∉ clebschCap := by
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hy
    have : u + p + (v + p) = u + v := by
      rw [add_add_add_comm, add_self_V, add_zero]
    rw [this]; exact hA u hu v hv
  have hB : A'.erase 0 ∈ tenSums.powerset := by
    rw [mem_powerset]
    intro x hx
    have hx' := mem_erase.1 hx
    simp only [tenSums, mem_filter, mem_univ, true_and]
    exact ⟨by simpa using hind x hx'.2 0 h0, hx'.1⟩
  have h := petersen _ hB fun x hx y hy => hind x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
  have hc2 : #(A'.erase 0) + 1 = #A := by rw [card_erase_add_one h0, hc]
  refine ⟨by omega, fun h5 => ?_⟩
  obtain ⟨f, -, hf⟩ := h.2 (by omega)
  rw [insert_erase h0] at hf
  refine ⟨p + f, fun x => ?_⟩
  have h1 : x ∈ A ↔ x + p ∈ A' := by
    rw [hA', mem_image]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, e⟩ => inj e ▸ hy⟩
  rw [h1, hf, mem_image, ← add_assoc]
  constructor
  · rintro ⟨y, hy, e⟩
    rw [← e, add_assoc, add_self_V, add_zero]; exact hy
  · intro hx
    exact ⟨_, hx, by rw [add_assoc, add_self_V, add_zero]⟩

end BHW
