import BHW.Mid.Tables

/-! # Soundness of the check `chk1`

A list of triples `(q, a, b)` stands for the sum of `a·w(q) + b·g(q)`.  Two lists with the same packed
number and small totals represent the same sums for all weights `w`, `g`. -/

open Finset

namespace BHW

abbrev Tr := ℕ × ℕ × ℕ

def kvL (l : List Tr) : ℕ := (l.map fun e => (e.2.1 + 65536 * e.2.2) * 65536 ^ (2 * e.1)).sum
def szL (l : List Tr) : ℕ := (l.map fun e => e.2.1 + e.2.2).sum
def wL (w g : ℕ → ℤ) (l : List Tr) : ℤ := (l.map fun e => e.2.1 * w e.1 + e.2.2 * g e.1).sum

def dig (l : List Tr) (i : ℕ) : ℕ :=
  (l.map fun e => if i = 2 * e.1 then e.2.1 else if i = 2 * e.1 + 1 then e.2.2 else 0).sum

theorem dig_le (l : List Tr) (i : ℕ) : dig l i ≤ szL l := by
  induction l with
  | nil => simp [dig, szL]
  | cons e l ih =>
    simp only [dig, szL, List.map_cons, List.sum_cons] at *
    split_ifs <;> omega

theorem kvL_eq {M : ℕ} (l : List Tr) (h : ∀ e ∈ l, e.1 < M) : kvL l = num 65536 (dig l) (2 * M) := by
  induction l with
  | nil => simp [kvL, num, dig]
  | cons e l ih =>
    have h1 := ih fun e he => h e (by simp [he])
    have h2 : e.1 < M := h e (by simp)
    simp only [kvL, num, dig, List.map_cons, List.sum_cons, add_mul, sum_add_distrib] at *
    rw [h1]
    congr 1
    have h3 : ∀ i, (if i = 2 * e.1 then e.2.1 else if i = 2 * e.1 + 1 then e.2.2 else 0) * 65536 ^ i
        = (if i = 2 * e.1 then e.2.1 * 65536 ^ i else 0)
          + (if i = 2 * e.1 + 1 then e.2.2 * 65536 ^ i else 0) := by
      intro i; split_ifs <;> omega
    simp only [h3, sum_add_distrib, sum_ite_eq', mem_range]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), pow_succ]; ring

theorem wL_eq {M : ℕ} (w g : ℕ → ℤ) (l : List Tr) (h : ∀ e ∈ l, e.1 < M) :
    wL w g l = ∑ q ∈ range M, ((dig l (2 * q) : ℤ) * w q + dig l (2 * q + 1) * g q) := by
  induction l with
  | nil => simp [wL, dig]
  | cons e l ih =>
    have h1 := ih fun e he => h e (by simp [he])
    have h2 : e.1 < M := h e (by simp)
    simp only [wL, dig, List.map_cons, List.sum_cons] at *
    rw [h1]
    have h3 : ∀ q, (((if 2 * q = 2 * e.1 then e.2.1 else if 2 * q = 2 * e.1 + 1 then e.2.2 else 0 : ℕ) : ℤ)
        = if q = e.1 then (e.2.1 : ℤ) else 0) := by
      intro q; split_ifs <;> omega
    have h4 : ∀ q, (((if 2 * q + 1 = 2 * e.1 then e.2.1 else if 2 * q + 1 = 2 * e.1 + 1 then e.2.2 else 0 : ℕ) : ℤ)
        = if q = e.1 then (e.2.2 : ℤ) else 0) := by
      intro q; split_ifs <;> omega
    simp only [Nat.cast_add, h3, h4, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_range,
      ite_eq_left h2]
    ring

theorem uniq {M : ℕ} {l l' : List Tr} (h : kvL l = kvL l') (hs : szL l < 65536) (hs' : szL l' < 65536)
    (hl : ∀ e ∈ l, e.1 < M) (hl' : ∀ e ∈ l', e.1 < M) (w g : ℕ → ℤ) : wL w g l = wL w g l' := by
  have key : ∀ i < 2 * M, dig l i = dig l' i := by
    intro i hi
    rw [← num_digit (fun i => (dig_le l i).trans_lt hs) hi, ← num_digit (fun i => (dig_le l' i).trans_lt hs') hi,
      ← kvL_eq l hl, ← kvL_eq l' hl', h]
  rw [wL_eq w g l hl, wL_eq w g l' hl']
  refine sum_congr rfl fun q hq => ?_
  have := mem_range.1 hq
  rw [key _ (by omega), key _ (by omega)]

/-! ### The list of pairs of flags along the walk -/

def lI (L j : ℕ) : ℕ := loc (tI (ee L 0)) (lane L j) (ee L j)

def trip (L : ℕ) : List Tr :=
  [(pos (tI (ee L 0)) (lI L 1) (lI L 2), 1, lane L 3), (pos (tI (ee L 0)) (lI L 1) (lI L 3), 1, lane L 2),
    (pos (tI (ee L 0)) (lI L 2) (lI L 3), 1, lane L 1)]

theorem tI_lt (e : ℕ) : tI e < 11 := Nat.mod_lt _ (by norm_num)
theorem loc_lt (t n x : ℕ) : loc t n x < 19 := Nat.mod_lt _ (by norm_num)

theorem pos_lt {t i j : ℕ} (ht : t < 11) (hi : i < 19) (hj : j < 19) : pos t i j < 3971 := by
  unfold pos; split_ifs <;> omega

theorem lI_lt (L j : ℕ) : lI L j < 19 := loc_lt _ _ _

attribute [local irreducible] pos tI lI ee lane in
theorem trip_lt (L : ℕ) : ∀ e ∈ trip L, e.1 < 3971 := by
  intro e he
  have h : ∀ i j, pos (tI (ee L 0)) (lI L i) (lI L j) < 3971 := fun i j =>
    pos_lt (tI_lt _) (lI_lt _ _) (lI_lt _ _)
  rw [trip, List.mem_cons, List.mem_cons, List.mem_singleton] at he
  rcases he with he | he | he
  · rw [he]; dsimp only; exact h 1 2
  · rw [he]; dsimp only; exact h 1 3
  · rw [he]; dsimp only; exact h 2 3

theorem fields {a b c d : ℕ} (ha : a < 65536) (hb : b < 65536) (hc : c < 65536) (hd : d < 65536) :
    let x := a + 2 ^ 16 * (b + 2 ^ 16 * (c + 2 ^ 16 * d))
    x % 65536 = a ∧ x >>> 16 % 65536 = b ∧ x >>> 32 % 65536 = c ∧ x >>> 48 % 65536 = d := by
  simp only [Nat.shiftRight_eq_div_pow]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> omega

theorem kv_eq (p n : ℕ) : kv p n = (1 + 65536 * n) * 65536 ^ (2 * p) := by
  have : (2 : ℕ) ^ (32 * p) = 65536 ^ (2 * p) := by
    rw [show 32 * p = 16 * (2 * p) by ring, pow_mul]; norm_num
  rw [kv, Nat.shiftLeft_eq, this]

theorem key_eq {L : ℕ} (hL : L < 2 ^ 64) : key L = kvL (trip L) := by
  have l1 : ∀ j, lane L j < 65536 := fun j => (lane_le L j).trans_lt (by norm_num)
  have l2 : ∀ j, ee L j < 65536 := fun j => (ee_le L j).trans_lt (by norm_num)
  obtain ⟨-, c1, c2, c3⟩ := fields (l1 0) (l1 1) (l1 2) (l1 3)
  obtain ⟨e0, e1, e2', e3⟩ := fields (l2 0) (l2 1) (l2 2) (l2 3)
  rw [← cnt_eq hL] at c1 c2 c3
  rw [← e2_eq hL] at e0 e1 e2' e3
  simp only [key, c1, c2, c3, e0, e1, e2', e3, kv_eq, kvL, trip, lI, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, add_assoc]

theorem kvL_append (l l' : List Tr) : kvL (l ++ l') = kvL l + kvL l' := by simp [kvL]

theorem acc_eq : ∀ (l : List ℕ) (L s : ℕ), (∀ M ∈ visM l L, M < 2 ^ 64) →
    acc l L s = s + kvL ((visM l L).flatMap trip)
  | [], L, s, _ => by simp [acc, visM, kvL]
  | o :: l, L, s, h => by
    simp only [acc, visM] at *
    by_cases ho : o < 100
    · simp only [ho, ite_true, Nat.blt_eq] at *
      exact acc_eq l _ _ h
    · simp only [ho, ite_false, Nat.blt_eq] at *
      rw [acc_eq l _ _ fun M hM => h M (by simp [hM]), List.flatMap_cons, kvL_append,
        key_eq (h _ (by simp)), add_assoc]

def ent (e : ℕ) : Tr := (eP e, eA e, eB e)

theorem expd_eq (l : List ℕ) : ∀ s, expd l s = s + kvL (l.map ent) := by
  induction l with
  | nil => intro s; simp [expd, kvL]
  | cons e l ih =>
    intro s
    have h1 : expd (e :: l) s = expd l (s + (eA e + 65536 * eB e) <<< (32 * eP e)) := rfl
    have : (2 : ℕ) ^ (32 * eP e) = 65536 ^ (2 * eP e) := by
      rw [show 32 * eP e = 16 * (2 * eP e) by ring, pow_mul]; norm_num
    rw [h1, ih, Nat.shiftLeft_eq, this]
    simp [kvL, ent, add_assoc]

theorem tots_eq (l : List ℕ) : ∀ s, tots l s = s + szL (l.map ent) := by
  induction l with
  | nil => intro s; simp [tots, szL]
  | cons e l ih =>
    intro s
    have h1 : tots (e :: l) s = tots l (s + (eA e + eB e)) := rfl
    rw [h1, ih]; simp [szL, ent, add_assoc]

theorem szL_trip (l : List ℕ) : szL (l.flatMap trip) ≤ 51 * l.length := by
  induction l with
  | nil => simp [szL]
  | cons L l ih =>
    have h1 := lane_le L 1
    have h2 := lane_le L 2
    have h3 := lane_le L 3
    simp only [szL, List.flatMap_cons, List.map_append, List.sum_append, trip, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.length_cons] at *
    omega

theorem masks_lt {H : ℕ} (hH : H < 2 ^ 64) : ∀ M ∈ masks H, M < 2 ^ 64 := by
  intro M hM
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hM
  have h := inv_all hH
  exact (h.get (by simpa using hi) (by rw [← h.length_eq]; exact hi)).lt

attribute [local irreducible] walk visM acc key unp

/-- If `chk1` succeeds, sums over the walk can be computed from the packed list. -/
theorem chk1_spec {H P : ℕ} (hH : H < 2 ^ 64) (h : chk1 H P = true) (w g : ℕ → ℤ) :
    wL w g ((masks H).flatMap trip) = wL w g ((unp 400 P).map ent) ∧
      (∀ e ∈ unp 400 P, eP e < 3971) := by
  simp only [chk1, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hm := masks_lt hH
  have hsz : szL ((unp 400 P).map ent) < 65536 := by
    have := tots_eq (unp 400 P) 0
    rw [zero_add] at this; rw [← this]; exact h2
  refine ⟨uniq (M := 3971) ?_ ?_ hsz ?_ ?_ w g, h3⟩
  · have e1 := acc_eq walk H (key H) fun M hM => hm M (List.mem_cons_of_mem _ hM)
    have e2 : kvL ((masks H).flatMap trip) = kvL (trip H) + kvL ((visM walk H).flatMap trip) := by
      rw [masks, List.flatMap_cons, kvL_append]
    rw [e2, ← key_eq hH, ← e1, h1, expd_eq, zero_add]
  · have hl : (masks H).length = 651 := by rw [(inv_all hH).length_eq, bases_length]
    have := szL_trip (masks H)
    rw [hl] at this; omega
  · intro e he
    obtain ⟨L, -, he⟩ := List.mem_flatMap.1 he
    exact trip_lt L e he
  · intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    exact h3 x hx

end BHW
