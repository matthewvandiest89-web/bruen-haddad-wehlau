import BHW.Mid.Cover
import BHW.Mid.Caps

/-! # Every cap of `F₂^6` is equivalent to one of the 539 representatives

If `H` is a representative and `H ∪ {p}` is a cap, a given word in the moves carries `H ∪ {p}` to a
representative.  By induction on the size every cap is reached. -/

open Finset

namespace BHW

/-- Applies the word `w` (fields of 6 bits, move plus one) to `L` and compares with `T`. -/
def appC : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, w, L, T =>
    if Nat.beq w 0 then Nat.beq L T
    else isOp (w % 64 - 1) && appC f (w >>> 6) (tvo (w % 64 - 1) L) T

/-- Masks for the translation by `2^i`. -/
def trM : List ℕ := [0x5555555555555555, 0x3333333333333333, 0x0f0f0f0f0f0f0f0f, 0x00ff00ff00ff00ff,
  0x0000ffff0000ffff, 0x00000000ffffffff]

def tr1 (p i L : ℕ) : ℕ := if p.testBit i then tv (trM.getD i 0) (2 ^ i) L else L

/-- Translation of `L` by `p`. -/
def trl (p L : ℕ) : ℕ := tr1 p 5 (tr1 p 4 (tr1 p 3 (tr1 p 2 (tr1 p 1 (tr1 p 0 L)))))

def chkR (H : ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | p :: ps, es =>
    if H.testBit p || !(Nat.beq (H &&& trl p H) 0) then chkR H ps es
    else match es with
      | [] => false
      | e :: es => appC 32 (e >>> 10) (H ||| 1 <<< p) (reps.getD (e % 1024) 0) &&
          Nat.blt (e % 1024) 539 && chkR H ps es

def pts : List ℕ := (List.range 63).map (· + 1)

def chkE : List ℕ → List (List ℕ) → Bool
  | [], [] => true
  | H :: l, es :: l' => chkR H pts es && chkE l l'
  | _, _ => false

/-- `K` and the set with mask `H` are equivalent under `GL(6,2)`. -/
def Eqv (K : Finset (V 6)) (H : ℕ) : Prop := ∃ g : V 6 ≃ₗ[ZMod 2] V 6, ∀ v, g v ∈ K ↔ v ∈ ms H

theorem eqv_tvo {K : Finset (V 6)} {L o : ℕ} (h : Eqv K L) (ho : isOp o = true) :
    Eqv K (tvo o L) := by
  obtain ⟨g, hg⟩ := h
  have ho' := ho
  simp only [isOp, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at ho
  obtain ⟨ho1, ho2⟩ := ho
  obtain ⟨a, b, rfl, hab⟩ : ∃ a b : Fin 6, o = 6 * a + b ∧ a ≠ b :=
    ⟨⟨o / 6, by omega⟩, ⟨o % 6, by omega⟩, by simp; omega, fun h => ho2 (congrArg Fin.val h)⟩
  have hok := ops_ok _ ho1 ho'
  let e : V 6 ≃ₗ[ZMod 2] V 6 := LinearEquiv.ofInvolutive (mvl a b) (mvl_mvl hab)
  refine ⟨e.trans g, fun v => ?_⟩
  obtain ⟨c, hc, rfl⟩ := exists_pt v
  have h1 : e (pt 6 c) = pt 6 (mv (6 * a + b) c) := mvl_pt
  have h2 : ∀ a b : Fin 6, ∀ c : Fin 64, mv (6 * a + b) c < 64 := by decide +kernel
  rw [LinearEquiv.trans_apply, h1, hg, mem_ms (h2 a b ⟨c, hc⟩), mem_ms (by simpa using hc), tvo,
    testBit_tv hok _ (by simpa using hc)]

theorem eqv_appC {K : Finset (V 6)} {T : ℕ} : ∀ (f w L : ℕ), Eqv K L → appC f w L T = true → Eqv K T
  | 0, _, _, _, h => by simp [appC] at h
  | f + 1, w, L, hK, h => by
    rw [appC] at h
    split_ifs at h with hw
    · have : L = T := by simpa using h
      exact this ▸ hK
    · rw [Bool.and_eq_true] at h
      exact eqv_appC f _ _ (eqv_tvo hK h.1) h.2

theorem trM_ok : ∀ i < 6, tvOK (trM.getD i 0) (2 ^ i) (· ^^^ 2 ^ i) = true := by decide +kernel

theorem testBit_trl {p L c : ℕ} (hp : p < 64) (hc : c < 64) :
    (trl p L).testBit c = L.testBit (c ^^^ p) := by
  have h1 : ∀ i < 6, ∀ L, ∀ c < 64, (tr1 p i L).testBit c
      = L.testBit (if p.testBit i then c ^^^ 2 ^ i else c) := by
    intro i hi L c hc
    unfold tr1; split_ifs
    · exact testBit_tv (trM_ok i hi) L hc
    · rfl
  have h2 : ∀ i < 6, ∀ c < 64, (if p.testBit i then c ^^^ 2 ^ i else c) < 64 := by
    intro i hi c hc
    split_ifs
    · exact Nat.xor_lt_two_pow (n := 6) hc (Nat.pow_lt_pow_right (by norm_num) hi)
    · exact hc
  unfold trl
  rw [h1 5 (by norm_num) _ c hc]
  have b5 := h2 5 (by norm_num) c hc
  rw [h1 4 (by norm_num) _ _ b5]
  have b4 := h2 4 (by norm_num) _ b5
  rw [h1 3 (by norm_num) _ _ b4]
  have b3 := h2 3 (by norm_num) _ b4
  rw [h1 2 (by norm_num) _ _ b3]
  have b2 := h2 2 (by norm_num) _ b3
  rw [h1 1 (by norm_num) _ _ b2]
  have b1 := h2 1 (by norm_num) _ b2
  rw [h1 0 (by norm_num) _ _ b1]
  congr 1
  have key : ∀ p : Fin 64, ∀ c : Fin 64,
      (let c5 := if p.val.testBit 5 then c.val ^^^ 2 ^ 5 else c.val
       let c4 := if p.val.testBit 4 then c5 ^^^ 2 ^ 4 else c5
       let c3 := if p.val.testBit 3 then c4 ^^^ 2 ^ 3 else c4
       let c2 := if p.val.testBit 2 then c3 ^^^ 2 ^ 2 else c3
       let c1 := if p.val.testBit 1 then c2 ^^^ 2 ^ 1 else c2
       if p.val.testBit 0 then c1 ^^^ 2 ^ 0 else c1) = c.val ^^^ p.val := by decide +kernel
  exact key ⟨p, hp⟩ ⟨c, hc⟩

theorem ms_insert {H p : ℕ} (hp : p < 64) : ms (H ||| 1 <<< p) = insert (pt 6 p) (ms H) := by
  refine ms_ext fun c hc => ?_
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, mem_insert, mem_ms hc]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | rfl)
    · exact Or.inr h
    · exact Or.inl rfl
  · rintro (h | h)
    · exact Or.inr (pt_inj (n := 6) (by simpa using hc) (by simpa using hp) h).symm
    · exact Or.inl h

theorem reps_ok : reps.length = 539 ∧ (0 ∈ reps) ∧ ∀ H ∈ reps, H < 2 ^ 64 := by decide +kernel

theorem chkR_spec {H : ℕ} (hH : H < 2 ^ 64) (hr : reps.length = 539) : ∀ (ps es : List ℕ), chkR H ps es = true →
    ∀ p ∈ ps, p < 64 → H.testBit p = false → IsCap (ms (H ||| 1 <<< p)) →
      ∃ T ∈ reps, Eqv (ms (H ||| 1 <<< p)) T
  | [], _, _, p, hp, _, _, _ => by simp at hp
  | q :: ps, es, h, p, hp, h64, hb, hcap => by
    unfold chkR at h
    split_ifs at h with hc
    · rcases List.mem_cons.1 hp with rfl | hp
      · exfalso
        rw [hb, Bool.false_or, Bool.not_eq_true'] at hc
        have hne : H &&& trl p H ≠ 0 := by intro h0; simp [h0] at hc
        obtain ⟨c, hc1⟩ := Nat.exists_testBit_of_ne_zero hne
        rw [Nat.testBit_and, Bool.and_eq_true] at hc1
        have hc64 : c < 64 := by
          by_contra hge
          have := (hH)
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le this
            (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hge)))] at hc1
          exact absurd hc1.1 (by simp)
        rw [testBit_trl h64 hc64] at hc1
        have hx : c ^^^ p < 64 := Nat.xor_lt_two_pow (n := 6) hc64 h64
        have m1 : pt 6 c ∈ ms (H ||| 1 <<< p) := by
          rw [ms_insert h64]; exact mem_insert_of_mem ((mem_ms hc64).2 hc1.1)
        have m2 : pt 6 (c ^^^ p) ∈ ms (H ||| 1 <<< p) := by
          rw [ms_insert h64]; exact mem_insert_of_mem ((mem_ms hx).2 hc1.2)
        have m3 : pt 6 p ∈ ms (H ||| 1 <<< p) := by rw [ms_insert h64]; exact mem_insert_self _ _
        refine hcap _ m1 _ m2 ?_
        rw [pt_xor, ← add_assoc, add_self_V, zero_add]; exact m3
      · exact chkR_spec hH hr ps es h p hp h64 hb hcap
    · match es, h with
      | e :: es, h =>
        simp only [Bool.and_eq_true] at h
        rcases List.mem_cons.1 hp with rfl | hp
        · have hlt : e % 1024 < reps.length := by rw [hr]; simpa using h.1.2
          refine ⟨reps.getD (e % 1024) 0, ?_, ?_⟩
          · rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem _
          · exact eqv_appC _ _ _ ⟨LinearEquiv.refl _ _, fun v => Iff.rfl⟩ h.1.1
        · exact chkR_spec hH hr ps es h.2 p hp h64 hb hcap

theorem chkE_spec : ∀ (l : List ℕ) (l' : List (List ℕ)), chkE l l' = true →
    ∀ H ∈ l, ∃ es, chkR H pts es = true
  | [], _, _, H, h => by simp at h
  | _ :: _, [], h, _, _ => by simp [chkE] at h
  | H' :: l, es :: l', h, H, hH => by
    rw [chkE, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hH with rfl | hH
    · exact ⟨es, h.1⟩
    · exact chkE_spec l l' h.2 H hH

/-- Every cap of `F₂^6` is equivalent to a representative. -/
theorem complete (h : ∀ H ∈ reps, ∃ es, chkR H pts es = true) :
    ∀ (n : ℕ) (K : Finset (V 6)), #K = n → IsCap K → ∃ H ∈ reps, Eqv K H := by
  intro n
  induction n with
  | zero =>
    intro K hK _
    rw [card_eq_zero] at hK
    subst hK
    refine ⟨0, reps_ok.2.1, LinearEquiv.refl _ _, fun v => ?_⟩
    obtain ⟨c, hc, rfl⟩ := exists_pt v
    rw [mem_ms (by simpa using hc)]; simp
  | succ n ih =>
    intro K hK hcap
    obtain ⟨x, hx⟩ : K.Nonempty := card_pos.1 (by omega)
    obtain ⟨H, hH, g, hg⟩ := ih (K.erase x) (by rw [card_erase_of_mem hx]; omega)
      fun a ha b hb hab => hcap a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) (mem_of_mem_erase hab)
    obtain ⟨p, hp, hpx⟩ := exists_pt (g.symm x)
    have hp : p < 64 := by simpa using hp
    have h1 : ∀ v, g v ∈ K ↔ v ∈ ms (H ||| 1 <<< p) := by
      intro v
      rw [ms_insert hp, mem_insert, ← hg, mem_erase, hpx, LinearEquiv.eq_symm_apply]
      by_cases hv : g v = x
      · simp [hv, hx]
      · simp [hv]
    have hcap' : IsCap (ms (H ||| 1 <<< p)) := by
      intro a ha b hb hab
      rw [← h1] at ha hb hab
      rw [map_add] at hab
      exact hcap _ ha _ hb hab
    have hb : H.testBit p = false := by
      rw [← Bool.not_eq_true, ← mem_ms hp, ← hg, hpx, g.apply_symm_apply]; simp
    have hp0 : p ≠ 0 := by
      rintro rfl
      have : pt 6 0 ∈ ms (H ||| 1 <<< 0) := by rw [ms_insert hp]; simp
      rw [pt_zero] at this
      exact ((isCap_iff _).1 hcap').1 this
    obtain ⟨es, hes⟩ := h H hH
    obtain ⟨T, hT, g', hg'⟩ := chkR_spec (reps_ok.2.2 H hH) reps_ok.1 pts es hes p
      (List.mem_map.2 ⟨p - 1, by simp; omega, by omega⟩) hp hb hcap'
    exact ⟨T, hT, g'.trans g, fun v => by rw [LinearEquiv.trans_apply, h1, hg']⟩

end BHW
