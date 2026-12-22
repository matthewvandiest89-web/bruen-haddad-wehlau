import BHW.Mid.Expect

/-! # Zero-sum subsets of patterns -/

open Finset Matrix

namespace BHW
variable {k n m : ℕ}

/-- Number of zero-sum `j`-subsets. -/
def zs (K : Finset (V n)) (j : ℕ) : ℕ := #{J ∈ K.powersetCard j | ∑ x ∈ J, x = 0}

/-- Number of injective zero-sum `j`-tuples. -/
def zi (K : Finset (V n)) (j : ℕ) : ℕ :=
  #{v : Fin j → V n | Function.Injective v ∧ (∀ i, v i ∈ K) ∧ ∑ i, v i = 0}

theorem zi_eq (K : Finset (V n)) (j : ℕ) : zi K j = j.factorial * zs K j := by
  classical
  unfold zi zs
  rw [card_eq_sum_card_fiberwise (f := fun v : Fin j → V n => univ.image v)
    (t := {J ∈ K.powersetCard j | ∑ x ∈ J, x = 0})]
  · rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun J hJ => ?_
    rw [mem_filter, mem_powersetCard] at hJ
    obtain ⟨⟨hJK, hJc⟩, hJ0⟩ := hJ
    have e1 : Fintype.card (Fin j ≃ J) = j.factorial := by
      rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hJc]))]; simp
    rw [← e1, ← card_univ]
    symm
    refine card_bij (fun e _ i => (e i : V n)) ?_ ?_ ?_
    · intro e _
      have hi : univ.image (fun i => (e i : V n)) = J := by
        ext x; simp only [mem_image, mem_univ, true_and]
        exact ⟨by rintro ⟨i, rfl⟩; exact (e i).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨⟨Subtype.val_injective.comp e.injective, fun i => hJK (e i).2, ?_⟩, hi⟩
      rw [← hJ0, ← sum_coe_sort J]
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    · intro e _ e' _ h
      exact Equiv.ext fun i => Subtype.ext (congrFun h i)
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv
      obtain ⟨⟨hv1, -, -⟩, hv4⟩ := hv
      have hm : ∀ i, v i ∈ J := fun i => by rw [← hv4]; exact mem_image_of_mem _ (mem_univ _)
      refine ⟨Equiv.ofBijective (fun i => (⟨v i, hm i⟩ : J)) ?_, mem_univ _, rfl⟩
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨fun a b h => hv1 (congrArg Subtype.val h), by simp [hJc]⟩
  · intro v hv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_powersetCard] at hv ⊢
    obtain ⟨h1, h2, h3⟩ := hv
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx; obtain ⟨i, -, rfl⟩ := mem_image.1 hx; exact h2 i
    · rw [card_image_of_injective _ h1]; simp
    · rw [sum_image fun a _ b _ h => h1 h]; exact h3

/-- In a cap, a zero-sum set with at most 7 elements has no nonempty proper zero-sum subset. -/
theorem no_sub {K : Finset (V n)} (hK : IsCap K) {J I : Finset (V n)} (hJ : J ⊆ K)
    (h7 : #J ≤ 7) (h0 : ∑ x ∈ J, x = 0) (hI : I ⊆ J) (hI0 : ∑ x ∈ I, x = 0) (hne : I.Nonempty) :
    I = J := by
  have key : ∀ I' ⊆ K, ∑ x ∈ I', x = 0 → #I' ≤ 3 → I' = ∅ := by
    intro I' hs h0 h3
    have hcap := (isCap_iff K).1 hK
    interval_cases h : #I'
    · exact card_eq_zero.1 h
    · obtain ⟨a, rfl⟩ := card_eq_one.1 h
      simp at h0 hs; exact absurd (h0 ▸ hs) hcap.1
    · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h
      rw [sum_pair hab] at h0
      have := congrArg (· + b) h0
      simp [add_assoc, add_self_V] at this; exact absurd this hab
    · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 h
      rw [sum_insert (by simp [hab, hac]), sum_pair hbc] at h0
      have h1 : a = b + c := by
        have := congrArg (· + (b + c)) h0
        simpa [add_assoc, add_self_V, add_left_comm] using this
      simp only [insert_subset_iff, singleton_subset_iff] at hs
      exact absurd (h1 ▸ hs.1) (hK b hs.2.1 c hs.2.2)
  have hs := sum_sdiff (f := fun x : V n => x) hI
  rw [hI0, h0, add_zero] at hs
  have hc := card_sdiff_add_card_eq_card hI
  by_cases h : #I ≤ 3
  · exact absurd (key I (hI.trans hJ) hI0 h) hne.ne_empty
  · have := key (J \ I) (sdiff_subset.trans hJ) hs (by omega)
    exact hI.antisymm (sdiff_eq_empty_iff_subset.1 this)

/-- Zero-sum tuples in a cap correspond to independent tuples whose sum is again in the cap. -/
theorem zi_cap {K : Finset (V n)} (hK : IsCap K) (hm : 2 ≤ m) (h6 : m ≤ 6) :
    zi K (m + 1) = #{v : Bas m n | (∀ i, v.1 i ∈ K) ∧ ∑ i, v.1 i ∈ K} := by
  classical
  symm
  unfold zi
  refine card_bij (fun v _ => Fin.cons (∑ i, v.1 i) v.1) ?_ ?_ ?_
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    refine ⟨?_, ?_, ?_⟩
    · have hi : Function.Injective v.1 := by
        intro a b hab
        have h := @v.2 (Pi.single a 1) (Pi.single b 1) (by simpa using hab)
        by_contra hne
        have := congrFun h a
        simp [hne] at this
      rw [Fin.cons_injective_iff]
      refine ⟨?_, hi⟩
      rintro ⟨a, ha⟩
      have h := @v.2 (Pi.single a 1) (fun _ => 1) (by
        rw [lin_single, ha, lin_apply]; simp)
      obtain ⟨b, hb⟩ : ∃ b : Fin m, b ≠ a := by
        have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
        exact exists_ne a
      have := congrFun h b
      simp [hb] at this
    · intro i; refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hv.2
      · simpa using hv.1 i
    · rw [Fin.sum_univ_succ]; simp [add_self_V]
  · intro v _ v' _ h
    refine Subtype.ext (funext fun i => ?_)
    have := congrFun h i.succ
    simpa using this
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    obtain ⟨h1, h2, h3⟩ := hv
    have h4 : v 0 = ∑ i : Fin m, v i.succ := by
      rw [Fin.sum_univ_succ] at h3
      have := congrArg (· + ∑ i : Fin m, v i.succ) h3
      simpa [add_assoc, add_self_V] using this
    have hinj : Function.Injective (lin fun i : Fin m => v i.succ) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      by_contra hne
      obtain ⟨a, ha⟩ : ∃ a, x a ≠ 0 := by
        by_contra hc; push Not at hc; exact hne (funext hc)
      set I : Finset (V n) := ({i | x i ≠ 0} : Finset (Fin m)).image fun i => v i.succ
      set J : Finset (V n) := univ.image v
      have hIJ : I ⊆ J := by
        intro y hy; obtain ⟨i, -, rfl⟩ := mem_image.1 hy; exact mem_image_of_mem _ (mem_univ _)
      have hI0 : ∑ y ∈ I, y = 0 := by
        rw [sum_image fun a _ b _ h => Fin.succ_injective _ (h1 h), sum_filter]
        rw [lin_apply] at hx
        refine Eq.trans ?_ hx
        refine sum_congr rfl fun i _ => ?_
        have : x i = 0 ∨ x i = 1 := by generalize x i = u; revert u; decide
        rcases this with h | h <;> simp [h]
      have hJ : J ⊆ K := by
        intro y hy; obtain ⟨i, -, rfl⟩ := mem_image.1 hy; exact h2 i
      have hJ0 : ∑ y ∈ J, y = 0 := by rw [sum_image fun a _ b _ h => h1 h]; exact h3
      have hJ7 : #J ≤ 7 := by rw [card_image_of_injective _ h1]; simp; omega
      have he := no_sub hK hJ hJ7 hJ0 hIJ hI0 ⟨v a.succ, mem_image_of_mem _ (by simp [ha])⟩
      have : v 0 ∈ I := by rw [he]; exact mem_image_of_mem _ (mem_univ _)
      obtain ⟨i, -, hi⟩ := mem_image.1 this
      exact Fin.succ_ne_zero _ (h1 hi)
    refine ⟨⟨fun i => v i.succ, hinj⟩, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun i => h2 _, h4 ▸ h2 0⟩
    · ext1 i; refine Fin.cases ?_ (fun i => ?_) i
      · simp [h4]
      · simp

/-- Independent vectors can be moved to the first unit vectors. -/
theorem exists_equiv' {l : ℕ} (v : Fin m → V (m + l)) (h : Function.Injective (lin v)) :
    ∃ g : V (m + l) ≃ₗ[ZMod 2] V (m + l), ∀ i : Fin m, g (Pi.single (Fin.castAdd l i) 1) = v i := by
  set e : Fin m → V (m + l) := fun i => Pi.single (Fin.castAdd l i) 1
  have he : Function.Injective (lin e) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    ext i
    have := congrFun hx (Fin.castAdd l i)
    simpa [lin_apply, e, Pi.single_apply] using this
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((LinearEquiv.ofInjective (lin e) he).symm.trans (LinearEquiv.ofInjective (lin v) h))
  refine ⟨g, fun i => ?_⟩
  have := hg (LinearEquiv.ofInjective (lin e) he (Pi.single i 1))
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.ofInjective_apply, lin_single] at this
  exact this.symm

theorem sum_zi {l : ℕ} {S : Finset (V k)} (hS : IsCap S) (hm : 2 ≤ m) (h6 : m ≤ 6) :
    ∑ z : Fin (m + l) → V k, zi (pat S z) (m + 1) =
      Fintype.card (Bas m (m + l)) * ((2 ^ k) ^ l * zt S (m + 1)) := by
  classical
  simp only [zi_cap (pat_isCap hS _) hm h6, card_filter]
  rw [sum_comm, sum_congr rfl fun v _ => ?_, sum_const, card_univ, smul_eq_mul]
  obtain ⟨g, hg⟩ := exists_equiv' v.1 v.2
  rw [← sum_act g.symm]
  have h1 : ∀ z : Fin (m + l) → V k, ∀ i, lin (act g.symm z) (v.1 i) = z (Fin.castAdd l i) := by
    intro z i; rw [lin_act, ← hg, g.symm_apply_apply, lin_single]
  simp only [mem_pat, map_sum, h1]
  rw [← (Fin.appendEquiv m l).sum_comp, Fintype.sum_prod_type_right]
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_left, sum_const, card_univ]
  have h2 : ∑ x : Fin m → V k, (if (∀ i, x i ∈ S) ∧ ∑ i, x i ∈ S then 1 else 0) = zt S (m + 1) := by
    rw [← card_filter, zt]
    refine card_bij (fun x _ => Fin.cons (∑ i, x i) x) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      refine ⟨fun i => Fin.cases (by simpa using hx.2) (fun i => by simpa using hx.1 i) i, ?_⟩
      rw [Fin.sum_univ_succ]; simp [add_self_V]
    · intro x _ x' _ h
      exact funext fun i => by simpa using congrFun h i.succ
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      rw [Fin.sum_univ_succ] at hx
      have h4 : x 0 = ∑ i : Fin m, x i.succ := by
        have := congrArg (· + ∑ i : Fin m, x i.succ) hx.2
        simpa [add_assoc, add_self_V] using this
      refine ⟨fun i => x i.succ, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]; exact ⟨fun i => hx.1 _, h4 ▸ hx.1 0⟩
      · ext1 i; refine Fin.cases (by simp [h4]) (fun i => by simp) i
  rw [h2]; simp [ZMod.card]

end BHW
