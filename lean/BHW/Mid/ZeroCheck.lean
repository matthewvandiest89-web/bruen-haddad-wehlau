import BHW.Mid.Tables
import BHW.Mid.Closure
import BHW.Mid.Zero

/-! # Soundness of the check `chk2`: numbers of zero-sum subsets -/

open Finset Matrix

namespace BHW

theorem prod_chi {n : ℕ} (K : Finset (V n)) (a : V n) (B : ℝ) :
    ∏ x ∈ K, (1 + chi a x * B) = ∑ J ∈ K.powerset, B ^ #J * chi a (∑ x ∈ J, x) := by
  classical
  rw [prod_one_add]
  refine sum_congr rfl fun J hJ => ?_
  clear hJ
  rw [prod_mul_distrib, prod_const, mul_comm]
  congr 1
  induction J using Finset.induction_on with
  | empty => simp
  | insert x J hx ih => rw [prod_insert hx, sum_insert hx, chi_add_right, ih]

/-- The generating function of the zero-sum subsets. -/
theorem zero_gen (K : Finset (V 6)) (B : ℝ) (hK : #K ≤ 32) :
    ∑ a, ∏ x ∈ K, (1 + chi a x * B) = 64 * ∑ j ∈ range 33, (zs K j : ℝ) * B ^ j := by
  classical
  simp only [prod_chi]
  rw [sum_comm]
  simp only [← mul_sum, sum_chi_left]
  have h1 : ∀ J ∈ K.powerset, B ^ #J * (if ∑ x ∈ J, x = 0 then (2 : ℝ) ^ 6 else 0)
      = ∑ j ∈ range 33, if #J = j ∧ ∑ x ∈ J, x = 0 then 64 * B ^ j else 0 := by
    intro J hJ
    have hc : #J < 33 := by have := card_le_card (mem_powerset.1 hJ); omega
    by_cases h0 : ∑ x ∈ J, x = 0
    · simp only [h0, and_true, ite_true, sum_ite_eq, mem_range, hc]; norm_num; ring
    · simp [h0]
  rw [sum_congr rfl h1, sum_comm, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, zs]
  have : K.powerset.filter (fun J => #J = j ∧ ∑ x ∈ J, x = 0)
      = (K.powersetCard j).filter fun J => ∑ x ∈ J, x = 0 := by
    ext J; simp [mem_powersetCard, and_assoc]
  rw [this]; ring

/-! ### Population counts -/

theorem popc_eq {x : ℕ} (hx : x < 2 ^ 64) : popc x = ∑ i ∈ range 64, bt x i := by
  have l1 : ∀ j, lane x j ≤ 16 := lane_le x
  have h : ∑ i ∈ range 64, bt x i = lane x 0 + lane x 1 + lane x 2 + lane x 3 := by
    rw [show 64 = 16 + 16 + 16 + 16 from rfl, sum_range_add, sum_range_add, sum_range_add]; rfl
  rw [popc, cnt_eq hx, h]
  have := l1 0; have := l1 1; have := l1 2; have := l1 3
  omega

theorem sum_bt (x : ℕ) (P : ℕ → Prop) [DecidablePred P] (h : ∀ c < 64, x.testBit c = true ↔ P c) :
    ∑ i ∈ range 64, bt x i = #{c ∈ range 64 | P c} := by
  rw [card_filter]
  refine sum_congr rfl fun c hc => ?_
  have := h c (mem_range.1 hc)
  by_cases hp : P c
  · simp [bt, this.2 hp, hp]
  · have : x.testBit c = false := by simpa [hp] using this
    simp [bt, this, hp]

theorem card_ms_filter (H : ℕ) (Q : V 6 → Prop) [DecidablePred Q] :
    #{x ∈ ms H | Q x} = #{c ∈ range 64 | H.testBit c = true ∧ Q (pt 6 c)} := by
  rw [ms, filter_image, card_image_of_injOn, filter_filter]
  intro a ha b hb h
  simp only [coe_filter, mem_filter, mem_range, Set.mem_ofPred_eq] at ha hb
  exact pt_inj (n := 6) (by simpa using ha.1.1) (by simpa using hb.1.1) h

theorem popc_card {H : ℕ} (hH : H < 2 ^ 64) : popc H = #(ms H) := by
  have := card_ms_filter H fun _ => True
  simp only [filter_true, and_true] at this
  rw [popc_eq hH, this, sum_bt H (fun c => H.testBit c = true) fun c _ => Iff.rfl]

theorem chM_ok : ∀ a < 64, ∀ c < 64, (chM.getD a 0).testBit c = true ↔ ¬ (pt 6 a ⬝ᵥ pt 6 c = 0) := by
  have : ∀ a < 64, ∀ c < 64, (chM.getD a 0).testBit c = decide (¬ (pt 6 a ⬝ᵥ pt 6 c = 0)) := by
    decide +kernel
  intro a ha c hc
  rw [this a ha c hc, decide_eq_true_eq]

theorem popc_chi {H a : ℕ} (hH : H < 2 ^ 64) (ha : a < 64) :
    popc (H &&& chM.getD a 0) = #{x ∈ ms H | ¬ (pt 6 a ⬝ᵥ x = 0)} := by
  rw [popc_eq (lt_of_le_of_lt Nat.and_le_left hH), card_ms_filter,
    sum_bt _ (fun c => H.testBit c = true ∧ ¬ (pt 6 a ⬝ᵥ pt 6 c = 0)) fun c hc => by
      rw [Nat.testBit_and, Bool.and_eq_true, chM_ok a ha c hc]]

theorem prod_count (K : Finset (V 6)) (a : V 6) (B : ℝ) :
    ∏ x ∈ K, (1 + chi a x * B) = (1 + B) ^ (#K - #{x ∈ K | ¬ (a ⬝ᵥ x = 0)}) *
      (1 - B) ^ #{x ∈ K | ¬ (a ⬝ᵥ x = 0)} := by
  have h1 : #K - #{x ∈ K | ¬ (a ⬝ᵥ x = 0)} = #{x ∈ K | a ⬝ᵥ x = 0} := by
    have : #{x ∈ K | a ⬝ᵥ x = 0} + #{x ∈ K | ¬ (a ⬝ᵥ x = 0)} = #K := by
      convert card_filter_add_card_filter_not (s := K) (fun x => a ⬝ᵥ x = 0)
    omega
  rw [h1, ← prod_filter_mul_prod_filter_not K (fun x => a ⬝ᵥ x = 0)]
  congr 1
  · refine prod_eq_pow_card fun x hx => ?_
    rw [chi, ite_eq_left (mem_filter.1 hx).2, one_mul]
  · refine prod_eq_pow_card fun x hx => ?_
    rw [chi, ite_eq_right (mem_filter.1 hx).2]; ring

/-- One summand of the generating function. -/
def zterm (H n M : ℕ) : ℤ := (zB + 1) ^ (n - popc (H &&& M)) * (1 - zB) ^ popc (H &&& M)

theorem zpn_eq (H n : ℕ) : ∀ (l : List ℕ) (p q : ℕ),
    ((zpn H n l p q).1 : ℤ) - (zpn H n l p q).2 = p - q + (l.map (zterm H n)).sum
  | [], p, q => by simp [zpn]
  | M :: l, p, q => by
    have hz : ((zB - 1 : ℕ) : ℤ) = zB - 1 := by
      exact Nat.cast_pred (by unfold zB; norm_num)
    simp only [zpn, Nat.beq_eq]
    generalize hm : popc (H &&& M) = m
    have ht : zterm H n M = (zB + 1 : ℤ) ^ (n - m) * (1 - zB) ^ m := by rw [zterm, hm]
    have hs : (1 - zB : ℤ) ^ m = (-1) ^ m * (zB - 1) ^ m := by rw [← mul_pow]; congr 1
    split_ifs with h
    · rw [zpn_eq H n l, List.map_cons, List.sum_cons, ht, hs, Even.neg_one_pow (Nat.even_iff.2 h)]
      push_cast [hz]; ring
    · rw [zpn_eq H n l, List.map_cons, List.sum_cons, ht, hs, Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]
      push_cast [hz]; ring

theorem zs_lt {H j : ℕ} (h : #(ms H) ≤ 32) : zs (ms H) j < zB := by
  have h1 : zs (ms H) j ≤ 2 ^ #(ms H) := by
    rw [← card_powerset]
    refine card_le_card fun J hJ => ?_
    exact mem_powerset.2 (mem_powersetCard.1 (mem_filter.1 hJ).1).1
  refine h1.trans_lt ((Nat.pow_le_pow_right (by norm_num) h).trans_lt ?_)
  unfold zB; norm_num

theorem chM_len : chM.length = 64 := by decide +kernel

theorem chk2_spec {H : ℕ} {z : List ℕ} (hH : H < 2 ^ 64) (h : chk2 H z = true) :
    #(ms H) = z.getD 0 0 ∧ zs (ms H) 4 = z.getD 1 0 ∧ zs (ms H) 5 = z.getD 2 0 ∧
      zs (ms H) 6 = z.getD 3 0 ∧ zs (ms H) 7 = z.getD 4 0 := by
  simp only [chk2, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h32, hN⟩, h0⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  rw [popc_card hH] at h32 h0 hN h4 h5 h6 h7
  set r := zpn H #(ms H) chM 0 0 with hr
  set N := (r.1 - r.2) / 64
  have e1 := zpn_eq H #(ms H) chM 0 0
  rw [← hr] at e1
  have e2 : ((chM.map (zterm H #(ms H))).sum : ℝ) = ∑ a, ∏ x ∈ ms H, (1 + chi a x * (zB : ℝ)) := by
    rw [sum_pt (n := 6)]
    have : chM.map (zterm H #(ms H)) = (List.range 64).map fun a => zterm H #(ms H) (chM.getD a 0) := by
      apply List.ext_getElem
      · simp [chM_len]
      · intro i h1 h2
        have hi : i < chM.length := by simpa using h1
        rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi]
    rw [this, show (2 : ℕ) ^ 6 = 64 from rfl, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    push_cast
    refine sum_congr rfl fun a ha => ?_
    rw [prod_count, ← popc_chi hH (mem_range.1 ha), zterm]
    push_cast; rw [add_comm (1 : ℝ)]
  rw [zero_gen _ _ h32] at e2
  have e3 : N = num zB (zs (ms H)) 33 := by
    have : (64 * N : ℝ) = 64 * (num zB (zs (ms H)) 33 : ℕ) := by
      have e4 : ((r.1 : ℤ) : ℝ) - ((r.2 : ℤ) : ℝ) = ((chM.map (zterm H #(ms H))).sum : ℤ) := by
        rw [← Int.cast_sub, e1]; simp
      rw [e2] at e4
      rw [num]; push_cast
      rw [← e4, hN]; push_cast; ring
    have : (N : ℝ) = (num zB (zs (ms H)) 33 : ℕ) := by linarith
    exact_mod_cast this
  have key : ∀ j < 33, N / zB ^ j % zB = zs (ms H) j := fun j hj => by
    rw [e3]; exact num_digit (fun i => zs_lt h32) hj
  rw [key _ (by norm_num)] at h4 h5 h6 h7
  exact ⟨h0, h4, h5, h6, h7⟩

/-- Invariance under `GL(6,2)`. -/
theorem zs_equiv {K : Finset (V 6)} {H : ℕ} (h : Eqv K H) (j : ℕ) : zs (ms H) j = zs K j := by
  obtain ⟨g, hg⟩ := h
  have : zi (ms H) j = zi K j := by
    unfold zi
    refine card_equiv (Equiv.piCongrRight fun _ => g.toEquiv) fun v => ?_
    have e1 : ∑ i, g (v i) = g (∑ i, v i) := (map_sum g _ _).symm
    simp only [mem_filter, mem_univ, true_and]
    change _ ↔ Function.Injective (fun i => g (v i)) ∧ (∀ i, g (v i) ∈ K) ∧ ∑ i, g (v i) = 0
    rw [e1, map_eq_zero_iff g g.injective]
    simp only [hg]
    exact and_congr_left' ⟨fun h => g.injective.comp h, fun h => Function.Injective.of_comp h⟩
  rw [zi_eq, zi_eq] at this
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos j) this

end BHW
