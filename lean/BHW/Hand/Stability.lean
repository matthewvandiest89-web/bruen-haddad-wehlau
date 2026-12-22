import BHW.Hand.Clebsch
import BHW.Hand.Moments

/-! # A large cap containing the Clebsch cap lies in a blow-up of it -/

open Finset Matrix

namespace BHW

variable {m : ℕ}

/-- The fibre of `S ⊆ F₂^4 × F₂^m` over `y`. -/
def fib (S : Finset (V 4 × V m)) (y : V m) : Finset (V 4) := {x | (x, y) ∈ S}

theorem mem_fib {S : Finset (V 4 × V m)} {x : V 4} {y : V m} : x ∈ fib S y ↔ (x, y) ∈ S := by
  simp [fib]

theorem sum_fib (S : Finset (V 4 × V m)) : ∑ y, #(fib S y) = #S := by
  simp only [fib, card_filter]
  rw [sum_comm, ← Fintype.sum_prod_type', ← card_filter]
  simp

/-- Four translates of a set of more than `3/4` of the points have a common point. -/
theorem four_translates (T : Finset (V m)) (hT : 3 * 2 ^ m < 4 * #T) (a b c d : V m) :
    ∃ w, w + a ∈ T ∧ w + b ∈ T ∧ w + c ∈ T ∧ w + d ∈ T := by
  by_contra hn
  push Not at hn
  let N : V m → Finset (V m) := fun a => {w | w + a ∉ T}
  have hN : ∀ a, #(N a) + #T = 2 ^ m := by
    intro a
    have h1 : #({w | w + a ∈ T} : Finset (V m)) = #T :=
      card_bij (fun w _ => w + a) (fun w hw => by simpa using hw)
        (fun _ _ _ _ h => add_left_injective a h)
        fun y hy => ⟨y + a, by simpa [add_assoc, add_self_V] using hy,
          by rw [add_assoc, add_self_V, add_zero]⟩
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (V m))) (fun w => w + a ∈ T)
    rw [h1, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h2
    rw [add_comm]; exact h2
  have hu : (univ : Finset (V m)) ⊆ (N a ∪ N b) ∪ (N c ∪ N d) := by
    intro w _
    simp only [N, mem_union, mem_filter, mem_univ, true_and]
    by_contra h
    push Not at h
    exact hn w h.1.1 h.1.2 h.2.1 h.2.2
  have h3 := card_le_card hu
  rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h3
  have h4 := card_union_le (N a ∪ N b) (N c ∪ N d)
  have h5 := card_union_le (N a) (N b)
  have h6 := card_union_le (N c) (N d)
  have := hN a; have := hN b; have := hN c; have := hN d
  omega

/-- Step 7: a sum-free set in `F₂^4 × F₂^m` that contains `C × 0` and has more than `19/64` of
all points lies in a sheared copy of `C × F₂^m`. -/
theorem stability (S : Finset (V 4 × V m)) (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hC : ∀ c ∈ clebschCap, (c, (0 : V m)) ∈ S) (hcard : 19 * 2 ^ m < 4 * #S) :
    ∃ g : V m →ₗ[ZMod 2] V 4, ∀ x ∈ S, x.1 + g x.2 ∈ clebschCap := by
  have hsum : ∀ {x y a b}, x ∈ fib S a → y ∈ fib S b → x + y ∉ fib S (a + b) := by
    intro x y a b hx hy h
    exact hS _ (mem_fib.1 hx) _ (mem_fib.1 hy) (mem_fib.1 h)
  have hind : ∀ y, ∀ x ∈ fib S y, ∀ x' ∈ fib S y, x + x' ∉ clebschCap := by
    intro y x hx x' hx' h
    have := hsum hx hx'
    rw [add_self_V] at this
    exact this (mem_fib.2 (hC _ h))
  have hfib := fun y => clebsch_independent (fib S y) (hind y)
  have hex : ∀ y, ∃ f : V 4, #(fib S y) = 5 → ∀ x, x ∈ fib S y ↔ x + f ∈ clebschCap := by
    intro y
    by_cases h : #(fib S y) = 5
    · obtain ⟨f, hf⟩ := (hfib y).2 h; exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose f hf using hex
  let T : Finset (V m) := {y | #(fib S y) = 5}
  have hfT : ∀ y ∈ T, ∀ x, x ∈ fib S y ↔ x + f y ∈ clebschCap := fun y hy =>
    hf y (by simpa [T] using hy)
  have hT : 3 * 2 ^ m < 4 * #T := by
    have h1 : #S ≤ ∑ y : V m, (4 + if #(fib S y) = 5 then 1 else 0) := by
      rw [← sum_fib]
      refine sum_le_sum fun y _ => ?_
      have := (hfib y).1
      split_ifs <;> omega
    rw [sum_add_distrib, ← card_filter, sum_const, card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, smul_eq_mul] at h1
    change #S ≤ 2 ^ m * 4 + #T at h1
    omega
  have h4 := four_translates T hT
  -- containment
  have hcont : ∀ v p, p ∈ T → p + v ∈ T → ∀ x ∈ fib S v, x + (f p + f (p + v)) ∈ clebschCap := by
    intro v p hp hpv x hx
    by_contra hn
    obtain ⟨a, ha, b, hb, hab⟩ := clebsch_compl _ hn
    have ha' : a + f p ∈ fib S p := (hfT p hp _).2 (by rwa [add_assoc, add_self_V, add_zero])
    have hb' : b + f (p + v) ∈ fib S (p + v) :=
      (hfT _ hpv _).2 (by rwa [add_assoc, add_self_V, add_zero])
    refine hsum ha' hb' ?_
    rw [← add_assoc, add_self_V, zero_add, add_add_add_comm, hab, add_assoc, add_self_V, add_zero]
    exact hx
  have hfull : ∀ u p, u ∈ T → p ∈ T → p + u ∈ T → f u = f p + f (p + u) := by
    intro u p hu hp hpu
    rw [← add_eq_zero_V]
    refine clebsch_translate _ fun x hx => ?_
    rw [← add_assoc]
    exact hcont u p hp hpu _ ((hfT u hu _).2 (by rwa [add_assoc, add_self_V, add_zero]))
  have e1 : ∀ a b : V m, a + (a + b) = b := fun a b => by rw [← add_assoc, add_self_V, zero_add]
  -- independence of the choice of `p`
  have hwd0 : ∀ v p w, p ∈ T → p + v ∈ T → w ∈ T → w + v ∈ T → w + p ∈ T →
      f p + f (p + v) = f w + f (w + v) := by
    intro v p w hp hpv hw hwv hu
    have h1 := hfull (w + p) w hu hw (by rwa [e1])
    have h2 := hfull (w + p) (w + v) hu hwv
      (by rwa [show w + v + (w + p) = p + v by rw [add_add_add_comm, add_self_V, zero_add, add_comm]])
    rw [e1] at h1
    rw [show w + v + (w + p) = p + v by rw [add_add_add_comm, add_self_V, zero_add, add_comm]] at h2
    have h3 : (f w + f p) + (f (w + v) + f (p + v)) = 0 := add_eq_zero_V.2 (h1.symm.trans h2)
    rw [← add_eq_zero_V, ← h3]; abel
  have hwd : ∀ v p r, p ∈ T → p + v ∈ T → r ∈ T → r + v ∈ T →
      f p + f (p + v) = f r + f (r + v) := by
    intro v p r hp hpv hr hrv
    obtain ⟨w, h0, h1, h2, h3⟩ := h4 0 v p r
    rw [add_zero] at h0
    exact (hwd0 v p w hp hpv h0 h1 h2).trans (hwd0 v r w hr hrv h0 h1 h3).symm
  have hp : ∀ v, ∃ p, p ∈ T ∧ p + v ∈ T := fun v => by
    obtain ⟨w, h0, h1, -, -⟩ := h4 0 v 0 0
    exact ⟨w, by simpa using h0, h1⟩
  choose p hp1 hp2 using hp
  let g0 : V m →+ V 4 := AddMonoidHom.mk' (fun v => f (p v) + f (p v + v)) (by
    intro u v
    obtain ⟨a, h0, h1, h2, -⟩ := h4 0 u (u + v) 0
    rw [add_zero] at h0
    rw [← add_assoc] at h2
    have k1 := hwd u (p u) a (hp1 u) (hp2 u) h0 h1
    have k2 := hwd v (p v) (a + u) (hp1 v) (hp2 v) h1 h2
    have k3 := hwd (u + v) (p (u + v)) a (hp1 _) (hp2 _) h0 (by rwa [← add_assoc])
    have : f (a + u) + f (a + u) = 0 := add_self_V _
    simp only [k1, k2, k3, ← add_assoc a u v]
    calc f a + f (a + u + v) = f a + f (a + u + v) + (f (a + u) + f (a + u)) := by
          rw [this, add_zero]
      _ = _ := by abel)
  refine ⟨g0.toZModLinearMap 2, fun x hx => ?_⟩
  exact hcont x.2 (p x.2) (hp1 _) (hp2 _) x.1 (mem_fib.2 hx)

end BHW
