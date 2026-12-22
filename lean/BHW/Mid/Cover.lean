import BHW.Mid.Mask
import BHW.Mid.Walk

/-! # The walk computes the sum over all bases -/

open Finset

namespace BHW

/-- The move `v ↦ v + v_a e_b` on codes. -/
def mv (o c : ℕ) : ℕ := if c.testBit (o / 6) then c ^^^ 2 ^ (o % 6) else c

/-- The move on masks. -/
def tvo (o L : ℕ) : ℕ := tv (opm.getD o 0) (2 ^ (o % 6)) L

/-- Codes of moves. -/
def isOp (o : ℕ) : Bool := decide (o < 36) && !(o / 6 == o % 6)

theorem ops_ok : ∀ o < 36, isOp o = true →
    tvOK (opm.getD o 0) (2 ^ (o % 6)) (mv o) = true := by decide +kernel

/-- The masks at the marked positions of a walk. -/
def visM : List ℕ → ℕ → List ℕ
  | [], _ => []
  | o :: l, L => let L := tvo (o % 100) L; if o < 100 then visM l L else L :: visM l L

/-- The bases (as lists of six codes) at the marked positions. -/
def visC : List ℕ → List ℕ → List (List ℕ)
  | [], _ => []
  | o :: l, g =>
    let a := o % 100 / 6
    let b := o % 100 % 6
    let g := g.set a (g.getD a 0 ^^^ g.getD b 0)
    if o < 100 then visC l g else g :: visC l g

/-- The tuple of points given by a list of codes. -/
def tup (g : List ℕ) : Fin 6 → V 6 := fun i => pt 6 (g.getD i 0)

/-- `L` is the pattern of `H` along the basis `g`. -/
structure Inv (H : ℕ) (L : ℕ) (g : List ℕ) : Prop where
  lt : L < 2 ^ 64
  len : g.length = 6
  inj : Function.Injective (lin (tup g))
  pat : ms L = pat (ms H) (tup g)

/-- The move as a linear map. -/
def mvl (a b : Fin 6) : V 6 →ₗ[ZMod 2] V 6 :=
  LinearMap.id + (LinearMap.proj a).smulRight (Pi.single b 1)

theorem mvl_apply (a b : Fin 6) (v : V 6) : mvl a b v = v + v a • Pi.single b 1 := rfl

theorem mvl_mvl {a b : Fin 6} (h : a ≠ b) (v : V 6) : mvl a b (mvl a b v) = v := by
  simp only [mvl_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero, add_zero]
  rw [add_assoc, add_self_V, add_zero]

theorem mvl_pt {a b : Fin 6} {c : ℕ} : mvl a b (pt 6 c) = pt 6 (mv (6 * a + b) c) := by
  have h1 : (6 * a.val + b.val) / 6 = a := by omega
  have h2 : (6 * a.val + b.val) % 6 = b := by omega
  have h3 : pt 6 (2 ^ b.val) = Pi.single b 1 := by
    have : ∀ b : Fin 6, pt 6 (2 ^ b.val) = Pi.single b 1 := by decide +kernel
    exact this b
  rw [mvl_apply, mv, h1, h2]
  by_cases hc : c.testBit a
  · rw [ite_eq_left hc, pt_xor, h3]; simp [pt, hc]
  · rw [ite_eq_right hc]; simp [pt, hc]

theorem inv_step {H L : ℕ} {g : List ℕ} (h : Inv H L g) {o : ℕ} (ho : isOp o = true) :
    Inv H (tvo o L) (g.set (o / 6) (g.getD (o / 6) 0 ^^^ g.getD (o % 6) 0)) := by
  have ho' := ho
  simp only [isOp, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at ho
  obtain ⟨ho1, ho2⟩ := ho
  obtain ⟨a, b, rfl, hab⟩ : ∃ a b : Fin 6, o = 6 * a + b ∧ a ≠ b :=
    ⟨⟨o / 6, by omega⟩, ⟨o % 6, by omega⟩, by simp; omega, fun h => ho2 (congrArg Fin.val h)⟩
  have h1 : (6 * a.val + b.val) / 6 = a := by omega
  have h2 : (6 * a.val + b.val) % 6 = b := by omega
  have hok := ops_ok _ ho1 ho'
  rw [h1, h2]
  set g' := g.set a (g.getD a 0 ^^^ g.getD b 0) with hg'
  have key : lin (tup g') = (lin (tup g)).comp (mvl a b) := by
    refine lin_ext fun i => ?_
    rw [lin_single, LinearMap.comp_apply, mvl_apply, map_add, lin_single]
    by_cases hi : i = a
    · subst hi
      have : g'.getD i 0 = g.getD i 0 ^^^ g.getD b 0 := by
        rw [hg', List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [h.len]; exact i.2)]; rfl
      simp only [tup, this, pt_xor, Pi.single_eq_same, one_smul, lin_single]
    · have : g'.getD i 0 = g.getD i 0 := by
        rw [hg', List.getD_eq_getElem?_getD, List.getElem?_set_ne (fun h => hi (Fin.ext h.symm)),
          ← List.getD_eq_getElem?_getD]
      rw [Pi.single_eq_of_ne (Ne.symm hi)]
      simp only [tup, this, zero_smul, map_zero, add_zero]
  refine ⟨tv_lt hok h.lt, by rw [hg', List.length_set, h.len], ?_, ?_⟩
  · rw [key]
    exact h.inj.comp (Function.LeftInverse.injective (mvl_mvl hab))
  · refine ms_ext fun c hc => ?_
    rw [tvo, testBit_tv hok _ hc, mem_pat, key, LinearMap.comp_apply, mvl_pt, ← mem_pat, ← h.pat,
      mem_ms]
    have : ∀ a b : Fin 6, ∀ c : Fin 64, mv (6 * a + b) c < 64 := by decide +kernel
    exact this a b ⟨c, hc⟩

theorem vis_inv {H : ℕ} : ∀ (l : List ℕ) (L : ℕ) (g : List ℕ), (∀ o ∈ l, isOp (o % 100) = true) →
    Inv H L g → List.Forall₂ (Inv H) (visM l L) (visC l g)
  | [], _, _, _, _ => List.Forall₂.nil
  | o :: l, L, g, hl, h => by
    have h1 := inv_step h (hl o (by simp))
    have h2 := vis_inv l _ _ (fun o ho => hl o (by simp [ho])) h1
    simp only [visM, visC]
    split_ifs
    · exact h2
    · exact List.Forall₂.cons h1 h2

/-! ### Parametrisation of all bases -/

/-- The six ordered pairs of distinct nontrivial cosets. -/
def pq : Fin 6 → ℕ × ℕ := ![(1, 2), (1, 3), (2, 1), (2, 3), (3, 1), (3, 2)]

abbrev Par := Bas 4 4 × V 4 × V 4 × Fin 6

/-- A basis whose first four vectors span the same space as the first four unit vectors. -/
def bet (x : Par) : Fin 6 → V 6 :=
  six (fun i => lin r0 (x.1.1 i)) (pt 6 (16 * (pq x.2.2.2).1) + lin r0 x.2.1)
    (pt 6 (16 * (pq x.2.2.2).2) + lin r0 x.2.2.1)

theorem lin_r0_apply (u : V 4) : lin r0 u = ![u 0, u 1, u 2, u 3, 0, 0] := by
  revert u; simp only [lin_apply, r0]; decide +kernel

theorem lin_r0_inj : Function.Injective (lin r0) := by
  intro u v h
  rw [lin_r0_apply, lin_r0_apply] at h
  ext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2
  · exact congrFun h 3

theorem lin_six {k : ℕ} (r : Fin 4 → V k) (y w : V k) (x : V 6) :
    lin (six r y w) x = lin r ![x 0, x 1, x 2, x 3] + x 4 • y + x 5 • w := by
  simp [lin_apply, six, Fin.sum_univ_succ, add_assoc]

theorem bet_inj_lin (x : Par) : Function.Injective (lin (bet x)) := by
  obtain ⟨h, u, u', s⟩ := x
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [bet, lin_six] at hx
  have h4 := congrFun hx 4
  have h5 := congrFun hx 5
  have e : ∀ v : Fin 4 → V 4, lin (fun i => lin r0 (v i)) ![x 0, x 1, x 2, x 3]
      = lin r0 (lin v ![x 0, x 1, x 2, x 3]) := fun v => lin_comp _ _ _
  rw [e] at hx h4 h5
  simp only [lin_r0_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at h4 h5
  have h45 : x 4 = 0 ∧ x 5 = 0 := by
    have : ∀ s : Fin 6, ∀ a b : ZMod 2,
        a * pt 6 (16 * (pq s).1) 4 + b * pt 6 (16 * (pq s).2) 4 = 0 →
        a * pt 6 (16 * (pq s).1) 5 + b * pt 6 (16 * (pq s).2) 5 = 0 → a = 0 ∧ b = 0 := by
      decide +kernel
    refine this s (x 4) (x 5) ?_ ?_
    · simpa using h4
    · simpa using h5
  rw [h45.1, h45.2, zero_smul, zero_smul, add_zero, add_zero] at hx
  have h6 := h.2 (a₁ := ![x 0, x 1, x 2, x 3]) (a₂ := 0) (by
    apply lin_r0_inj; simpa using hx)
  ext i
  fin_cases i
  · exact congrFun h6 0
  · exact congrFun h6 1
  · exact congrFun h6 2
  · exact congrFun h6 3
  · exact h45.1
  · exact h45.2

theorem bet_inj : Function.Injective bet := by
  rintro ⟨h, u, u', s⟩ ⟨h', v, v', s'⟩ e
  have e4 := congrFun e 4
  have e5 := congrFun e 5
  change pt 6 (16 * (pq s).1) + lin r0 u = pt 6 (16 * (pq s').1) + lin r0 v at e4
  change pt 6 (16 * (pq s).2) + lin r0 u' = pt 6 (16 * (pq s').2) + lin r0 v' at e5
  have hs : s = s' := by
    have : ∀ s s' : Fin 6, pt 6 (16 * (pq s).1) 4 = pt 6 (16 * (pq s').1) 4 →
      pt 6 (16 * (pq s).1) 5 = pt 6 (16 * (pq s').1) 5 →
      pt 6 (16 * (pq s).2) 4 = pt 6 (16 * (pq s').2) 4 →
      pt 6 (16 * (pq s).2) 5 = pt 6 (16 * (pq s').2) 5 → s = s' := by decide +kernel
    refine this s s' ?_ ?_ ?_ ?_
    · simpa [lin_r0_apply] using congrFun e4 4
    · simpa [lin_r0_apply] using congrFun e4 5
    · simpa [lin_r0_apply] using congrFun e5 4
    · simpa [lin_r0_apply] using congrFun e5 5
  subst hs
  have h1 := lin_r0_inj (add_left_cancel e4)
  have h2 := lin_r0_inj (add_left_cancel e5)
  have h3 : h = h' := Subtype.ext (funext fun i => lin_r0_inj (by
    fin_cases i
    · exact congrFun e 0
    · exact congrFun e 1
    · exact congrFun e 2
    · exact congrFun e 3))
  subst h1 h2 h3; rfl

/-- Flags do not change when the roots are replaced by another basis of the same space. -/
theorem fl_bas {k : ℕ} (S : Finset (V k)) (r : Fin 4 → V k) (h : Bas 4 4) (y : V k) :
    fl S (fun i => lin r (h.1 i)) y = fl S r y ∧
      #(sl S (fun i => lin r (h.1 i)) y) = #(sl S r y) := by
  have hb : Function.Bijective (lin h.1) := Finite.injective_iff_bijective.1 h.2
  let e := Equiv.ofBijective _ hb
  have h1 : ∀ y u, u ∈ sl S (fun i => lin r (h.1 i)) y ↔ e u ∈ sl S r y := by
    intro y u; simp [sl, lin_comp, e]
  have hc : ∀ y, #(sl S (fun i => lin r (h.1 i)) y) = #(sl S r y) := fun y =>
    card_equiv e fun u => h1 y u
  have hr : ∀ y u, corr (sl S (fun i => lin r (h.1 i)) y) u = corr (sl S r y) (e u) := by
    intro y u
    refine card_equiv e fun a => ?_
    have : e (a + u) = e a + e u := map_add (lin h.1) a u
    simp only [mem_filter, h1, this]
  have he : ∀ y, en (sl S (fun i => lin r (h.1 i)) 0) (sl S (fun i => lin r (h.1 i)) y)
      = en (sl S r 0) (sl S r y) := fun y => by
    unfold en; simp only [hr]
    exact Equiv.sum_comp e fun u => corr (sl S r 0) u * corr (sl S r y) u
  exact ⟨by simp only [fl, he, hc], hc y⟩

/-- The six values of `G` at a mask. -/
noncomputable def val6 (G : Flag → Flag → ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ s : Fin 6, G (fl (ms L) r0 (pt 6 (16 * (pq s).1))) (fl (ms L) r0 (pt 6 (16 * (pq s).2)))
    #(sl (ms L) r0 (pt 6 (16 * ((pq s).1 ^^^ (pq s).2))))

theorem pz_bet (G : Flag → Flag → ℕ → ℝ) (L : ℕ) (x : Par) :
    pz G (ms L) (bet x) = G (fl (ms L) r0 (pt 6 (16 * (pq x.2.2.2).1)))
      (fl (ms L) r0 (pt 6 (16 * (pq x.2.2.2).2)))
      #(sl (ms L) r0 (pt 6 (16 * ((pq x.2.2.2).1 ^^^ (pq x.2.2.2).2)))) := by
  obtain ⟨h, u, u', s⟩ := x
  have e0 : pz G (ms L) (bet (h, u, u', s)) = pv G (ms L) (fun i => lin r0 (h.1 i))
      (pt 6 (16 * (pq s).1) + lin r0 u) (pt 6 (16 * (pq s).2) + lin r0 u') := by
    rw [pz]; congr 1
    ext1 i; fin_cases i <;> rfl
  have e1 : pt 6 (16 * (pq s).1) + lin r0 u + (pt 6 (16 * (pq s).2) + lin r0 u')
      = pt 6 (16 * ((pq s).1 ^^^ (pq s).2)) + lin r0 (u + u') := by
    have : 16 * ((pq s).1 ^^^ (pq s).2) = 16 * (pq s).1 ^^^ 16 * (pq s).2 := by
      have : ∀ s, 16 * ((pq s).1 ^^^ (pq s).2) = 16 * (pq s).1 ^^^ 16 * (pq s).2 := by decide +kernel
      exact this s
    rw [this, pt_xor, map_add]; abel
  have e2 : ∀ y v, #(sl (ms L) r0 (y + lin r0 v)) = #(sl (ms L) r0 y) := fun y v =>
    congrArg (fun f : Flag => f.2.1) (fl_translate (ms L) r0 y v)
  rw [e0, pv, e1, (fl_bas _ r0 h _).1, (fl_bas _ r0 h _).1, (fl_bas _ r0 h _).2,
    fl_translate, fl_translate, e2]

/-! ### Distinct subspaces -/

/-- The codes of the span of the first four vectors. -/
def spn (g : List ℕ) : List ℕ :=
  (g.take 4).foldl (fun s c => s ++ s.map (· ^^^ c)) [0]

def orl (l : List ℕ) (m : ℕ) : ℕ := l.foldl (fun m c => m ||| 1 <<< c) m

theorem testBit_orl (l : List ℕ) : ∀ m i, (orl l m).testBit i = true ↔ m.testBit i = true ∨ i ∈ l := by
  induction l with
  | nil => intro m i; simp [orl]
  | cons c l ih =>
    intro m i
    have : orl (c :: l) m = orl l (m ||| 1 <<< c) := rfl
    rw [this, ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, eq_comm (a := c), or_assoc]

theorem mem_spn {a b c d e f : ℕ} (x : V 6) :
    (∃ y ∈ spn [a, b, c, d, e, f], pt 6 y = x) ↔
      ∃ u, lin (tup [a, b, c, d, e, f]) (lin r0 u) = x := by
  have h0 : ∀ u : V 4, lin (tup [a, b, c, d, e, f]) (lin r0 u)
      = u 0 • pt 6 a + u 1 • pt 6 b + u 2 • pt 6 c + u 3 • pt 6 d := by
    intro u
    rw [lin_r0_apply, lin_apply]
    simp [Fin.sum_univ_succ, tup, add_assoc]
  have h1 : spn [a, b, c, d, e, f] = [0, 0 ^^^ a, 0 ^^^ b, 0 ^^^ a ^^^ b, 0 ^^^ c, 0 ^^^ a ^^^ c,
      0 ^^^ b ^^^ c, 0 ^^^ a ^^^ b ^^^ c, 0 ^^^ d, 0 ^^^ a ^^^ d, 0 ^^^ b ^^^ d,
      0 ^^^ a ^^^ b ^^^ d, 0 ^^^ c ^^^ d, 0 ^^^ a ^^^ c ^^^ d, 0 ^^^ b ^^^ c ^^^ d,
      0 ^^^ a ^^^ b ^^^ c ^^^ d] := rfl
  have z : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [h1] at hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · exact ⟨![0, 0, 0, 0], by rw [h0]; simp⟩
    · exact ⟨![1, 0, 0, 0], by rw [h0]; simp⟩
    · exact ⟨![0, 1, 0, 0], by rw [h0]; simp⟩
    · exact ⟨![1, 1, 0, 0], by rw [h0]; simp [pt_xor]⟩
    · exact ⟨![0, 0, 1, 0], by rw [h0]; simp⟩
    · exact ⟨![1, 0, 1, 0], by rw [h0]; simp [pt_xor]⟩
    · exact ⟨![0, 1, 1, 0], by rw [h0]; simp [pt_xor]⟩
    · exact ⟨![1, 1, 1, 0], by rw [h0]; simp [pt_xor]⟩
    · exact ⟨![0, 0, 0, 1], by rw [h0]; simp⟩
    · exact ⟨![1, 0, 0, 1], by rw [h0]; simp [pt_xor]⟩
    · exact ⟨![0, 1, 0, 1], by rw [h0]; simp [pt_xor]⟩
    · exact ⟨![1, 1, 0, 1], by rw [h0]; simp [pt_xor]⟩
    · exact ⟨![0, 0, 1, 1], by rw [h0]; simp [pt_xor]⟩
    · exact ⟨![1, 0, 1, 1], by rw [h0]; simp [pt_xor]⟩
    · exact ⟨![0, 1, 1, 1], by rw [h0]; simp [pt_xor]⟩
    · exact ⟨![1, 1, 1, 1], by rw [h0]; simp [pt_xor]⟩
  · rintro ⟨u, rfl⟩
    rw [h0, h1]
    rcases z (u 0) with h | h <;> rcases z (u 1) with h' | h' <;> rcases z (u 2) with h2a | h2a <;>
      rcases z (u 3) with h3a | h3a <;> simp [h, h', h2a, h3a, pt_xor]

/-- Checks: six codes below 64 in every basis, and pairwise distinct spans. -/
def lt64 (g : List ℕ) : Bool := g.all fun c => Nat.blt c 64

theorem spn_lt {a b c d e f : ℕ} (h : lt64 [a, b, c, d, e, f] = true) :
    ∀ y ∈ spn [a, b, c, d, e, f], y < 64 := by
  have h2 : a < 2 ^ 6 ∧ b < 2 ^ 6 ∧ c < 2 ^ 6 ∧ d < 2 ^ 6 := by
    simp [lt64] at h; omega
  obtain ⟨ha, hb, hc, hd⟩ := h2
  have step : ∀ (s : List ℕ) (x : ℕ), x < 2 ^ 6 → (∀ y ∈ s, y < 2 ^ 6) →
      ∀ y ∈ s ++ s.map (· ^^^ x), y < 2 ^ 6 := by
    intro s x hx hs y hy
    rcases List.mem_append.1 hy with h | h
    · exact hs y h
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
      exact Nat.xor_lt_two_pow (hs w hw) hx
  exact step _ d hd (step _ c hc (step _ b hb (step _ a ha (by simp))))

theorem spm_eq {g g' : List ℕ} (hg : g.length = 6) (hg' : g'.length = 6) (h1 : lt64 g = true)
    (h2 : lt64 g' = true) (h : ∀ x, (∃ u, lin (tup g) (lin r0 u) = x) ↔
      ∃ u, lin (tup g') (lin r0 u) = x) : orl (spn g) 0 = orl (spn g') 0 := by
  match g, g', hg, hg' with
  | [a, b, c, d, e, f], [a', b', c', d', e', f'], _, _ =>
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Bool.eq_iff_iff, testBit_orl, testBit_orl]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
    have l1 := spn_lt h1
    have l2 := spn_lt h2
    constructor
    · intro hi
      obtain ⟨y, hy, e⟩ := (mem_spn _).2 ((h _).1 ((mem_spn _).1 ⟨i, hi, rfl⟩))
      rwa [← pt_inj (n := 6) (l2 y hy) (l1 i hi) e]
    · intro hi
      obtain ⟨y, hy, e⟩ := (mem_spn _).2 ((h _).2 ((mem_spn _).1 ⟨i, hi, rfl⟩))
      rwa [← pt_inj (n := 6) (l1 y hy) (l2 i hi) e]

/-- All bases of the walk, the starting basis included. -/
def bases : List (List ℕ) := [1, 2, 4, 8, 16, 32] :: visC walk [1, 2, 4, 8, 16, 32]

def masks (H : ℕ) : List ℕ := H :: visM walk H

def nodupB : List ℕ → Bool
  | [] => true
  | a :: l => l.all (fun b => !(Nat.beq a b)) && nodupB l

theorem nodup_of_nodupB : ∀ l, nodupB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    simp only [nodupB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.2 ⟨fun ha => ?_, nodup_of_nodupB l h.2⟩
    have := h.1 a ha
    simp at this

theorem walk_ok : walk.all (fun o => isOp (o % 100)) = true := by decide +kernel
theorem bases_length : bases.length = 651 := by decide +kernel
theorem bases_lt : bases.all lt64 = true := by decide +kernel
theorem bases_nodup : nodupB (bases.map fun g => orl (spn g) 0) = true := by decide +kernel

theorem inv_start {H : ℕ} (hH : H < 2 ^ 64) : Inv H H [1, 2, 4, 8, 16, 32] := by
  have h1 : tup [1, 2, 4, 8, 16, 32] = fun i => Pi.single i 1 := by
    have : ∀ i, tup [1, 2, 4, 8, 16, 32] i = Pi.single i 1 := by decide +kernel
    exact funext this
  have h2 : lin (tup [1, 2, 4, 8, 16, 32]) = LinearMap.id := lin_ext fun i => by simp [h1]
  refine ⟨hH, rfl, ?_, ?_⟩
  · rw [h2]; exact Function.injective_id
  · ext v; simp [h2]

theorem inv_all {H : ℕ} (hH : H < 2 ^ 64) : List.Forall₂ (Inv H) (masks H) bases :=
  List.Forall₂.cons (inv_start hH) (vis_inv walk H _
    (fun o ho => List.all_eq_true.1 walk_ok o ho) (inv_start hH))

theorem sum_get_cast {α : Type*} (f : α → ℝ) (l : List α) {n : ℕ} (h : l.length = n) :
    ∑ i : Fin n, f (l.get (i.cast h.symm)) = (l.map f).sum := by
  subst h
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_get
  · simp
  · intro n h1 h2; simp

/-- The sum over all bases of `F₂^6` as a sum over the walk. -/
theorem tot_eq (G : Flag → Flag → ℕ → ℝ) {H : ℕ} (hH : H < 2 ^ 64) :
    tot G (ms H) = 5160960 * ((masks H).map (val6 G)).sum := by
  have hI := inv_all hH
  have hlen : (masks H).length = bases.length := hI.length_eq
  have hget : ∀ i : Fin bases.length, Inv H ((masks H).get (i.cast hlen.symm)) (bases.get i) :=
    fun i => hI.get _ _
  let F : Fin bases.length × Par → Bas 6 6 := fun p =>
    ⟨fun j => lin (tup (bases.get p.1)) (bet p.2 j), by
      have : lin (fun j => lin (tup (bases.get p.1)) (bet p.2 j))
        = (lin (tup (bases.get p.1))).comp (lin (bet p.2)) := lin_ext fun i => by simp
      rw [this]; exact (hget p.1).inj.comp (bet_inj_lin p.2)⟩
  have hF : Function.Injective F := by
    rintro ⟨i, x⟩ ⟨i', x'⟩ h
    have h1 : ∀ j, lin (tup (bases.get i)) (bet x j) = lin (tup (bases.get i')) (bet x' j) :=
      fun j => congrFun (congrArg Subtype.val h) j
    have h2 : ∀ t : V 4, lin (tup (bases.get i)) (lin r0 (lin x.1.1 t))
        = lin (tup (bases.get i')) (lin r0 (lin x'.1.1 t)) := by
      intro t
      have : (((lin (tup (bases.get i))).comp (lin r0)).comp (lin x.1.1))
          = (((lin (tup (bases.get i'))).comp (lin r0)).comp (lin x'.1.1)) := by
        refine lin_ext fun j => ?_
        simp only [LinearMap.comp_apply, lin_single]
        fin_cases j
        · exact h1 0
        · exact h1 1
        · exact h1 2
        · exact h1 3
      exact LinearMap.congr_fun this t
    have s1 := (Finite.injective_iff_bijective.1 x.1.2).2
    have s2 := (Finite.injective_iff_bijective.1 x'.1.2).2
    have h3 := spm_eq (hget i).len (hget i').len
      (List.all_eq_true.1 bases_lt _ (List.get_mem _ _))
      (List.all_eq_true.1 bases_lt _ (List.get_mem _ _)) fun y => by
        constructor
        · rintro ⟨u, rfl⟩
          obtain ⟨t, rfl⟩ := s1 u
          exact ⟨_, (h2 t).symm⟩
        · rintro ⟨u, rfl⟩
          obtain ⟨t, rfl⟩ := s2 u
          exact ⟨_, h2 t⟩
    have hii : i = i' := by
      have hn := nodup_of_nodupB _ bases_nodup
      have := (List.nodup_iff_injective_get.1 hn) (a₁ := i.cast (by simp)) (a₂ := i'.cast (by simp))
        (by simpa using h3)
      exact Fin.ext (by simpa using congrArg Fin.val this)
    subst hii
    have : bet x = bet x' := funext fun j => (hget i).inj (h1 j)
    rw [bet_inj this]
  have hcard : Fintype.card (Fin bases.length × Par) = Fintype.card (Bas 6 6) := by
    rw [Fintype.card_prod, Fintype.card_fin, bases_length]
    simp only [Fintype.card_prod, card_Bas (le_refl _), Fintype.card_fun, ZMod.card, Fintype.card_fin,
      Fin.prod_univ_succ]
    simp
  have hb : Function.Bijective F := (Fintype.bijective_iff_injective_and_card F).2 ⟨hF, hcard⟩
  rw [tot, ← Fintype.sum_equiv (Equiv.ofBijective F hb) (fun p => pz G (ms H) (F p).1) _ fun _ => rfl,
    Fintype.sum_prod_type]
  have h5 : ∀ i : Fin bases.length, ∑ x : Par, pz G (ms H) (F (i, x)).1
      = 5160960 * val6 G ((masks H).get (i.cast hlen.symm)) := by
    intro i
    have h6 : ∀ x : Par, pz G (ms H) (F (i, x)).1
        = pz G (ms ((masks H).get (i.cast hlen.symm))) (bet x) := by
      intro x; rw [(hget i).pat, pz_pat]
    simp only [h6, pz_bet, Fintype.sum_prod_type, sum_const, card_univ, val6]
    rw [card_Bas (le_refl _)]
    simp only [ZMod.card, Fintype.card_fun, Fintype.card_fin, Fin.prod_univ_succ, nsmul_eq_mul]
    simp
    ring
  rw [sum_congr rfl fun i _ => h5 i, ← mul_sum, sum_get_cast _ _ hlen]

end BHW
