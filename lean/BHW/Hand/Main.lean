import BHW.Hand.Stability

/-! # The theorem of Bruen, Haddad and Wehlau's conjecture, given the middle densities -/

open Finset Matrix

namespace BHW

variable {k m : ℕ}

theorem t_le_functional (S : Finset (V k)) (φ : V k →ₗ[ZMod 2] ZMod 2) (h : φ ≠ 0) :
    t S ≤ #{x ∈ S | φ x = 0} := by
  let a : V k := fun i => φ (Pi.single i 1)
  have ha : ∀ x, a ⬝ᵥ x = φ x := by
    intro x
    conv_rhs => rw [← Finset.univ_sum_single x, map_sum]
    refine sum_congr rfl fun i _ => ?_
    have : (Pi.single i (x i) : V k) = x i • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have h0 : a ≠ 0 := by
    intro h0
    refine h (LinearMap.ext fun x => ?_)
    rw [← ha, h0, zero_dotProduct, LinearMap.zero_apply]
  refine (t_le_sec S h0).trans (le_of_eq ?_)
  simp only [sec, ha]

/-- The copy of `C × F₂^m` belonging to coordinates `e`. -/
def copy (e : V k ≃ₗ[ZMod 2] V 4 × V m) : Finset (V k) := {x | (e x).1 ∈ clebschCap}

theorem mem_copy {e : V k ≃ₗ[ZMod 2] V 4 × V m} {x : V k} :
    x ∈ copy e ↔ (e x).1 ∈ clebschCap := by simp [copy]

theorem isCap_copy (e : V k ≃ₗ[ZMod 2] V 4 × V m) : IsCap (copy e) := by
  intro x hx y hy h
  rw [mem_copy] at hx hy h
  rw [map_add, Prod.fst_add] at h
  exact clebsch_sum_not_mem _ hx _ hy h

/-- Every hyperplane section of `C × F₂^m` has at least `2^m` points. -/
theorem le_t_copy (hk : 0 < k) (e : V k ≃ₗ[ZMod 2] V 4 × V m) : 2 ^ m ≤ t (copy e) := by
  refine le_t hk _ fun a ha => ?_
  have hcard : (2 : ℕ) ^ m = #(univ : Finset (V m)) := by simp [ZMod.card]
  let p : V 4 → ZMod 2 := fun w => a ⬝ᵥ e.symm (w, 0)
  let r : V m → ZMod 2 := fun y => a ⬝ᵥ e.symm (0, y)
  have hpr : ∀ w y, a ⬝ᵥ e.symm (w, y) = p w + r y := by
    intro w y
    rw [← dotProduct_add, ← map_add]; simp
  have hr : ∀ y y', r (y + y') = r y + r y' := by
    intro y y'
    change a ⬝ᵥ _ = a ⬝ᵥ _ + a ⬝ᵥ _
    rw [← dotProduct_add, ← map_add]; simp
  have hmem : ∀ w y, w ∈ clebschCap → p w + r y = 0 →
      e.symm (w, y) ∈ ({x ∈ copy e | a ⬝ᵥ x = 0} : Finset (V k)) := by
    intro w y hw h
    rw [mem_filter, mem_copy, hpr]
    exact ⟨by simpa using hw, h⟩
  have z2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  rw [hcard, sec]
  by_cases h : ∃ y0, r y0 ≠ 0
  · obtain ⟨y0, hy0⟩ := h
    have hy1 : r y0 = 1 := (z2 _).resolve_left hy0
    let c1 : V 4 := ![1, 0, 0, 0]
    let c2 : V 4 := ![0, 1, 0, 0]
    have hc1 : c1 ∈ clebschCap := by decide
    have hc2 : c2 ∈ clebschCap := by decide
    have hc12 : c1 ≠ c2 := by decide
    obtain ⟨d, hd⟩ : ∃ d, r d = p c1 + p c2 + 1 := by
      have hr0 : r 0 = 0 := by simpa using hr 0 0
      rcases z2 (p c1 + p c2 + 1) with h | h
      · exact ⟨0, by rw [hr0, h]⟩
      · exact ⟨y0, by rw [hy1, h]⟩
    refine card_le_card_of_injOn
      (fun y => if p c1 + r y = 0 then e.symm (c1, y) else e.symm (c2, y + d)) ?_ ?_
    · intro y _
      by_cases hy : p c1 + r y = 0
      · simp only [hy, ite_true]
        exact hmem _ _ hc1 hy
      · simp only [hy, ite_false]
        refine hmem _ _ hc2 ?_
        have hy' := (z2 _).resolve_left hy
        rw [hr, hd]
        have key : ∀ u v w : ZMod 2, u + w = 1 → v + (w + (u + v + 1)) = 0 := by decide
        exact key _ _ _ hy'
    · intro y _ y' _ h
      dsimp only at h
      split_ifs at h <;> have h := Prod.mk.inj (e.symm.injective h)
      · exact h.2
      · exact absurd h.1 hc12
      · exact absurd h.1.symm hc12
      · exact add_left_injective d h.2
  · push Not at h
    have hb : (fun i => p (Pi.single i 1) : V 4) ≠ 0 := by
      intro h0
      apply ha
      have hp0 : ∀ w, p w = 0 := by
        intro w
        have h1 : ∀ i, p (Pi.single i 1) = 0 := fun i => congrFun h0 i
        let P : V 4 →ₗ[ZMod 2] ZMod 2 :=
          (dotProductBilin (ZMod 2) (ZMod 2) a) ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.inl _ _ _
        have hP : P = 0 := LinearMap.pi_ext' fun i => LinearMap.ext_ring (h1 i)
        exact congrArg (fun f : V 4 →ₗ[ZMod 2] ZMod 2 => f w) hP
      refine dotProduct_eq_zero _ fun x => ?_
      have := hpr (e x).1 (e x).2
      rw [hp0, h, add_zero, Prod.mk.eta, e.symm_apply_apply] at this
      exact this
    obtain ⟨c, hc, hc0⟩ := clebsch_section _ hb
    have hpc : p c = 0 := by
      rw [← hc0]
      let P : V 4 →ₗ[ZMod 2] ZMod 2 :=
        (dotProductBilin (ZMod 2) (ZMod 2) a) ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.inl _ _ _
      have hP : P = dotProductBilin (ZMod 2) (ZMod 2) (fun i => p (Pi.single i 1) : V 4) := by
        refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
        change p (Pi.single i 1) = (fun i => p (Pi.single i 1) : V 4) ⬝ᵥ Pi.single i 1
        rw [dotProduct_single_one]
      exact congrArg (fun f : V 4 →ₗ[ZMod 2] ZMod 2 => f c) hP
    refine card_le_card_of_injOn (fun y => e.symm (c, y)) (fun y _ => ?_) ?_
    · exact hmem _ _ hc (by rw [hpc, h, add_zero])
    · intro y _ y' _ h
      exact (Prod.mk.inj (e.symm.injective h)).2

/-- A subset of a copy of `C × F₂^m` has `t ≤ 2^m`, and equality forces the whole copy. -/
theorem subset_copy (e : V k ≃ₗ[ZMod 2] V 4 × V m) (S : Finset (V k)) (hS : S ⊆ copy e) :
    t S ≤ 2 ^ m ∧ (2 ^ m ≤ t S → S = copy e) := by
  have key : ∀ c ∈ clebschCap, ∃ U ⊆ S, t S ≤ #U ∧ U ⊆ univ.image (fun y => e.symm (c, y)) := by
    intro c hc
    obtain ⟨a, ha, hac⟩ := clebsch_functional c hc
    let φ : V k →ₗ[ZMod 2] ZMod 2 :=
      (dotProductBilin (ZMod 2) (ZMod 2) a) ∘ₗ LinearMap.fst _ _ _ ∘ₗ e.toLinearMap
    have hφ : ∀ x, φ x = a ⬝ᵥ (e x).1 := fun _ => rfl
    have hne : φ ≠ 0 := by
      intro h0
      apply ha
      refine dotProduct_eq_zero _ fun w => ?_
      have := hφ (e.symm (w, 0))
      rw [h0, e.apply_symm_apply] at this
      exact this.symm
    refine ⟨_, filter_subset _ _, t_le_functional S φ hne, ?_⟩
    intro x hx
    rw [mem_filter, hφ] at hx
    have hc' := hac _ (mem_copy.1 (hS hx.1)) hx.2
    refine mem_image.2 ⟨(e x).2, mem_univ _, ?_⟩
    rw [← hc', Prod.mk.eta, e.symm_apply_apply]
  have hcard : ∀ c : V 4, #(univ.image fun y : V m => e.symm (c, y)) = 2 ^ m := by
    intro c
    rw [card_image_of_injective _ fun y y' h => (Prod.mk.inj (e.symm.injective h)).2]
    simp [ZMod.card]
  constructor
  · obtain ⟨U, -, h1, h2⟩ := key ![1, 0, 0, 0] (by decide)
    exact h1.trans ((card_le_card h2).trans (hcard _).le)
  · intro h
    refine hS.antisymm fun x hx => ?_
    obtain ⟨U, h0, h1, h2⟩ := key _ (mem_copy.1 hx)
    have := eq_of_subset_of_card_le h2 (by rw [hcard]; exact h.trans h1)
    refine h0 (this ▸ mem_image.2 ⟨(e x).2, mem_univ _, ?_⟩)
    rw [Prod.mk.eta, e.symm_apply_apply]

/-- An injective linear image of `F₂^4` can be made the first factor. -/
theorem exists_frame (hk : k = m + 4) (i : V 4 →ₗ[ZMod 2] V k) (hi : Function.Injective i) :
    ∃ e : V k ≃ₗ[ZMod 2] V 4 × V m, ∀ w, e (i w) = (w, 0) := by
  obtain ⟨P, hP⟩ := Submodule.exists_isCompl (LinearMap.range i)
  have h1 := Submodule.finrank_add_eq_of_isCompl hP
  rw [LinearMap.finrank_range_of_inj hi] at h1
  simp only [Module.finrank_fin_fun] at h1
  let j : P ≃ₗ[ZMod 2] V m := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_fin_fun]; omega)
  let e0 := Submodule.prodEquivOfIsCompl _ _ hP
  let e1 : (V 4 × V m) ≃ₗ[ZMod 2] V k :=
    ((LinearEquiv.ofInjective i hi).prodCongr j.symm).trans e0
  refine ⟨e1.symm, fun w => ?_⟩
  rw [LinearEquiv.symm_apply_eq]
  simp [e1, e0, Submodule.coe_prodEquivOfIsCompl']

/-- A zero-sum of five points of a cap gives a copy of `C` inside it. -/
theorem exists_clebsch (S : Finset (V k)) (hS : IsCap S)
    (h : ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, ∃ u ∈ S, x + y + z + u ∈ S) :
    ∃ i : V 4 →ₗ[ZMod 2] V k, Function.Injective i ∧ ∀ c ∈ clebschCap, i c ∈ S := by
  obtain ⟨x, hx, y, hy, z, hz, u, hu, hs⟩ := h
  let i : V 4 →ₗ[ZMod 2] V k := Fintype.linearCombination (ZMod 2) ![x, y, z, u]
  have hi : ∀ w : V 4, i w = w 0 • x + w 1 • y + w 2 • z + w 3 • u := by
    intro w; simp [i, Fintype.linearCombination_apply, Fin.sum_univ_four]
  have h0 : ∀ x ∈ S, x ≠ 0 := fun x hx h => ((isCap_iff S).1 hS).1 (h ▸ hx)
  -- no two and no three of the points are dependent
  have n3 : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + y + z ≠ 0 := fun x hx y hy z hz h =>
    hS x hx y hy (add_eq_zero_V.1 h ▸ hz)
  have n2 : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ u ∈ S, x + y + z + u ∈ S → x + y ≠ 0 := by
    intro x _ y _ z hz u hu h hxy
    rw [hxy, zero_add] at h
    exact hS z hz u hu h
  have z2 : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
  refine ⟨i, (injective_iff_map_eq_zero i).2 fun w hw => ?_, ?_⟩
  · rw [hi] at hw
    have p1 : x + z + y + u ∈ S := by convert hs using 1; abel
    have p2 : x + u + y + z ∈ S := by convert hs using 1; abel
    have p3 : y + z + x + u ∈ S := by convert hs using 1; abel
    have p4 : y + u + x + z ∈ S := by convert hs using 1; abel
    have p5 : z + u + x + y ∈ S := by convert hs using 1; abel
    rcases z2 (w 0) with a | a <;> rcases z2 (w 1) with b | b <;>
      rcases z2 (w 2) with c | c <;> rcases z2 (w 3) with d | d <;>
      simp only [a, b, c, d, zero_smul, one_smul, zero_add, add_zero] at hw
    · ext j; fin_cases j <;> assumption
    · exact absurd hw (h0 u hu)
    · exact absurd hw (h0 z hz)
    · exact absurd hw (n2 z hz u hu x hx y hy p5)
    · exact absurd hw (h0 y hy)
    · exact absurd hw (n2 y hy u hu x hx z hz p4)
    · exact absurd hw (n2 y hy z hz x hx u hu p3)
    · exact absurd hw (n3 y hy z hz u hu)
    · exact absurd hw (h0 x hx)
    · exact absurd hw (n2 x hx u hu y hy z hz p2)
    · exact absurd hw (n2 x hx z hz y hy u hu p1)
    · exact absurd hw (n3 x hx z hz u hu)
    · exact absurd hw (n2 x hx y hy z hz u hu hs)
    · exact absurd hw (n3 x hx y hy u hu)
    · exact absurd hw (n3 x hx y hy z hz)
    · exact absurd hw (h0 _ hs)
  · intro c hc
    rw [hi]
    simp only [clebschCap, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp <;> assumption

/-- A cap whose hyperplane sections all have at least `2^k/16` points is a copy of `C × F₂^m`. -/
theorem extremal (hM : Middle) (hk : k = m + 4) (S : Finset (V k)) (hS : IsCap S)
    (h : 2 ^ m ≤ t S) : t S = 2 ^ m ∧ ∃ e : V k ≃ₗ[ZMod 2] V 4 × V m, S = copy e := by
  have hN : 2 ^ k = 16 * 2 ^ m := by rw [hk, pow_add]; ring
  have h16 : 2 ^ k ≤ 16 * t S := by omega
  have hq : 0 < 2 ^ m := by positivity
  have hpos : 0 < #S := by
    have h1 := t_le_sec S (a := fun _ => 1)
      (fun h0 => one_ne_zero (congrFun h0 ⟨0, by omega⟩))
    have h2 : sec S (fun _ => 1) ≤ #S := card_filter_le _ _
    omega
  have hlow := low_density S hS h16 hpos
  have hbig : 3 * 2 ^ k < 10 * #S := by
    by_contra hc
    obtain ⟨a, ha, h1⟩ := hM k S hS hlow.le (not_lt.1 hc)
    have := t_le_sec S ha
    omega
  obtain ⟨i, hi, hiC⟩ := exists_clebsch S hS (exists_five S h16 hpos)
  obtain ⟨e, he⟩ := exists_frame hk i hi
  let S' : Finset (V 4 × V m) := S.map e.toEquiv.toEmbedding
  have hmem : ∀ x, e x ∈ S' ↔ x ∈ S := fun x => by simp [S']
  have hmem' : ∀ z, z ∈ S' ↔ e.symm z ∈ S := fun z => by
    rw [← hmem, e.apply_symm_apply]
  obtain ⟨g, hg⟩ := stability S'
    (fun x hx y hy hxy => by
      rw [hmem'] at hx hy hxy
      rw [map_add] at hxy
      exact hS _ hx _ hy hxy)
    (fun c hc => by rw [← he]; exact (hmem _).2 (hiC c hc))
    (by rw [card_map]; omega)
  let s : (V 4 × V m) ≃ₗ[ZMod 2] (V 4 × V m) := LinearEquiv.ofInvolutive
    (LinearMap.prod (LinearMap.fst _ _ _ + g ∘ₗ LinearMap.snd _ _ _) (LinearMap.snd _ _ _))
    (fun x => by
      refine Prod.ext ?_ rfl
      change x.1 + g x.2 + g x.2 = x.1
      rw [add_assoc, add_self_V, add_zero])
  have hsub : S ⊆ copy (e.trans s) := by
    intro x hx
    rw [mem_copy]
    exact hg _ ((hmem x).2 hx)
  have := subset_copy _ S hsub
  exact ⟨le_antisymm this.1 h, _, this.2 h⟩

/-- The standard coordinates: first four, and the rest. -/
def std (m : ℕ) : V (m + 4) ≃ₗ[ZMod 2] V 4 × V m where
  toFun x := (firstFour x, fun j => x ⟨j + 4, by omega⟩)
  map_add' x y := by
    refine Prod.ext (funext fun i => ?_) rfl
    simp only [firstFour, Prod.fst_add, Pi.add_apply]; split_ifs <;> simp
  map_smul' c x := by
    refine Prod.ext (funext fun i => ?_) rfl
    simp only [firstFour, Prod.smul_fst, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp
  invFun z i := if h : (i : ℕ) < 4 then z.1 ⟨i, h⟩ else z.2 ⟨i - 4, by omega⟩
  left_inv x := by
    ext i
    by_cases h : (i : ℕ) < 4
    · simp [h, firstFour]
    · simp [h, show (i : ℕ) - 4 + 4 = i by omega]
  right_inv z := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simp [firstFour, show (i : ℕ) < m + 4 by omega]
    · simp

theorem copy_std (m : ℕ) : copy (std m) = clebschBlowup (m + 4) := by
  ext x; rw [mem_copy]; simp [clebschBlowup, std]

/-- The conjecture of Bruen, Haddad and Wehlau with uniqueness, given the middle densities. -/
theorem bhw_of_middle (hM : Middle) (k : ℕ) (hk : 4 ≤ k) :
    tau k = 2 ^ (k - 4) ∧ ∀ S : Finset (V k), IsCap S →
      (t S = 2 ^ (k - 4) ↔ ∃ g : V k ≃ₗ[ZMod 2] V k, S = (clebschBlowup k).image g) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
  rw [Nat.add_sub_cancel]
  constructor
  · refine IsGreatest.csSup_eq ⟨⟨copy (std m), isCap_copy _, ?_⟩, ?_⟩
    · exact (extremal hM rfl _ (isCap_copy _) (le_t_copy (by omega) _)).1
    · rintro n ⟨S, hS, rfl⟩
      rcases le_total (t S) (2 ^ m) with h | h
      · exact h
      · exact (extremal hM rfl S hS h).1.le
  · intro S hS
    constructor
    · intro h
      obtain ⟨e, rfl⟩ := (extremal hM rfl S hS h.ge).2
      refine ⟨(std m).trans e.symm, ?_⟩
      ext x
      rw [← copy_std, mem_image]
      constructor
      · intro hx
        refine ⟨(std m).symm (e x), ?_, by simp⟩
        rw [mem_copy, LinearEquiv.apply_symm_apply]; exact mem_copy.1 hx
      · rintro ⟨y, hy, rfl⟩
        rw [mem_copy] at hy ⊢
        simpa using hy
    · rintro ⟨g, rfl⟩
      have h1 : (clebschBlowup (m + 4)).image g = copy (g.symm.trans (std m)) := by
        ext x
        rw [← copy_std, mem_image, mem_copy]
        constructor
        · rintro ⟨y, hy, rfl⟩
          simpa using mem_copy.1 hy
        · intro hx
          exact ⟨g.symm x, mem_copy.2 hx, by simp⟩
      exact (extremal hM rfl _ hS (h1 ▸ le_t_copy (by omega) _)).1

end BHW
