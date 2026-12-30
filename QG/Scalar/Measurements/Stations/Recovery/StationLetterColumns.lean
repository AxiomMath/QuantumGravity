import QG.Scalar.Measurements.Stations.Writing.StationBattery
import QG.Scalar.Measurements.Stations.Pulses.StationLetterCoefficients

/-! Exact compressed Gram matrices of the once-shifted occupied columns. -/

noncomputable section
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares

set_option autoImplicit false

variable {ι Key Group Slot : Type} [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot]

local notation "B" => stationEquipmentBasis ι Key Group Slot
local notation "H" => StationEquipment ι Key Group Slot

def stationLetterKet (slot : Group → Slot) (a : ℕ) (r : StationLetterIndex ι) : (H).E :=
  B ((stationLetterNumber a r, fun _ => true), slot)

private def letterMove (a : ℕ) (r : StationLetterIndex ι) (i : ι) (up : Bool) : ι → ℕ :=
  changeNumber (stationLetterNumber a r) i
    (if up then stationLetterNumber a r i + 1 else stationLetterNumber a r i - 1)

private def letterMoveCount (a : ℕ) (r : StationLetterIndex ι) (i : ι) (up : Bool) : ℕ :=
  if up then stationLetterNumber a r i + 1 else stationLetterNumber a r i

private def letterMoveKet (slot : Group → Slot) (a : ℕ) (r : StationLetterIndex ι)
    (i : ι) (up : Bool) : (H).E :=
  (Real.sqrt (letterMoveCount a r i up : ℝ) : ℂ) • B ((letterMove a r i up, fun _ => true), slot)

/-- The graph output of one position or momentum quadrature at a bare column. -/
def stationLetterKick (slot : Group → Slot) (a : ℕ) (r : StationLetterIndex ι)
    (i : ι × Bool) : (H).E :=
  if i.2 then Complex.I • (letterMoveKet (Key := Key) slot a r i.1 true - letterMoveKet slot a r i.1 false)
  else letterMoveKet slot a r i.1 true + letterMoveKet slot a r i.1 false

private theorem letterIndex_separated {a : ℕ} (ha : 3 ≤ a) (r s : Fin 3) (x y : ℤ)
    (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1)
    (h : (a : ℤ) * (r.val : ℤ) + x = a * (s.val : ℤ) + y) : r = s ∧ x = y := by
  fin_cases r <;> fin_cases s <;> norm_num at h ⊢ <;> omega

private def letterDisplacement {ι : Type} (i : ι) (up : Bool) (j : ι) : ℤ :=
  if j = i then if up then 1 else -1 else 0

omit [Fintype ι] in
private theorem letterDisplacement_bounds (i j : ι) (up : Bool) :
    -1 ≤ letterDisplacement i up j ∧ letterDisplacement i up j ≤ 1 := by
  by_cases h : j = i <;> cases up <;> simp [letterDisplacement, h]

omit [Fintype ι] in
private theorem letterMove_eq (a : ℕ) (r : StationLetterIndex ι) (i : ι) (up : Bool)
    (h : letterMoveCount a r i up ≠ 0) (j : ι) :
    (letterMove a r i up j : ℤ) = (a : ℤ) * ((r j).val : ℤ) + letterDisplacement i up j := by
  by_cases hij : j = i
  · subst j
    cases up
    · simp [letterMoveCount] at h
      have h' : 1 ≤ a * (r i).val := Nat.pos_of_ne_zero h
      simp [letterMove, changeNumber, stationLetterNumber, letterDisplacement, Nat.cast_sub h', sub_eq_add_neg]
    · simp [letterMove, changeNumber, stationLetterNumber, letterDisplacement]
  · simp [letterMove, changeNumber, stationLetterNumber, letterDisplacement, hij]

private theorem letterMoveKet_inner (slot : Group → Slot) {a : ℕ} (ha : 3 ≤ a)
    (r s : StationLetterIndex ι) (i j : ι) (up down : Bool) :
    ⟪letterMoveKet (Key := Key) slot a r i up, letterMoveKet slot a s j down⟫_ℂ =
      if r = s ∧ i = j ∧ up = down then (letterMoveCount a r i up : ℂ) else 0 := by
  by_cases h : r = s ∧ i = j ∧ up = down
  · obtain ⟨rfl, rfl, rfl⟩ := h
    rw [ite_eq_left ⟨rfl, rfl, rfl⟩]
    simp only [letterMoveKet, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [stationBasis_inner B, ite_eq_left rfl, mul_one, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [ite_eq_right h]
  by_cases hr : letterMoveCount a r i up = 0
  · simp [letterMoveKet, hr]
  by_cases hs : letterMoveCount a s j down = 0
  · simp [letterMoveKet, hs]
  have hn : letterMove a r i up ≠ letterMove a s j down := by
    intro he
    have hk (k : ι) := letterIndex_separated ha (r k) (s k) (letterDisplacement i up k)
      (letterDisplacement j down k) (letterDisplacement_bounds i k up)
      (letterDisplacement_bounds j k down) (by rw [← letterMove_eq _ _ _ _ hr, ← letterMove_eq _ _ _ _ hs, he])
    have hij : i = j := by
      by_contra hij
      have hi := (hk i).2
      cases up <;> simp [letterDisplacement, hij] at hi
    subst j
    have hedir : up = down := by
      have hi := (hk i).2
      cases up <;> cases down <;> simp [letterDisplacement] at hi ⊢
    exact h ⟨funext fun k => (hk k).1, rfl, hedir⟩
  simp only [letterMoveKet, inner_smul_left, inner_smul_right]
  rw [stationBasis_inner B, ite_eq_right (fun he => hn (congrArg (fun t => t.1.1) he)), mul_zero, mul_zero]

theorem stationLetterKet_inner (slot : Group → Slot) {a : ℕ} (ha : 0 < a) (r s : StationLetterIndex ι) :
    ⟪stationLetterKet (Key := Key) slot a r, stationLetterKet slot a s⟫_ℂ = if r = s then 1 else 0 := by
  unfold stationLetterKet
  rw [stationBasis_inner B]
  simp only [Prod.mk.injEq, and_true, (stationLetterNumber_injective ha).eq_iff]

theorem stationLetterKet_kick (slot : Group → Slot) {a : ℕ} (ha : 3 ≤ a)
    (r s : StationLetterIndex ι) (i : ι × Bool) :
    ⟪stationLetterKet (Key := Key) slot a r, stationLetterKick slot a s i⟫_ℂ = 0 := by
  have h (up : Bool) : ⟪stationLetterKet (Key := Key) slot a r, letterMoveKet slot a s i.1 up⟫_ℂ = 0 := by
    by_cases hs : letterMoveCount a s i.1 up = 0
    · simp [letterMoveKet, hs]
    have hn : stationLetterNumber a r ≠ letterMove a s i.1 up := by
      intro he
      have hg := letterIndex_separated ha (r i.1) (s i.1) 0 (letterDisplacement i.1 up i.1)
        (by norm_num) (letterDisplacement_bounds i.1 i.1 up) (by
          rw [← letterMove_eq _ _ _ _ hs, ← he]
          simp [stationLetterNumber])
      have hi := hg.2
      cases up <;> simp [letterDisplacement] at hi
    simp only [stationLetterKet, letterMoveKet, inner_smul_right]
    rw [stationBasis_inner B, ite_eq_right (fun he => hn (congrArg (fun t => t.1.1) he)), mul_zero]
  cases hi : i.2 <;> simp [stationLetterKick, hi, h]

theorem stationLetterKick_symm (slot : Group → Slot) {a : ℕ} (ha : 3 ≤ a)
    (r s : StationLetterIndex ι) (i j : ι × Bool) :
    (⟪stationLetterKick (Key := Key) slot a r i, stationLetterKick slot a s j⟫_ℂ +
      ⟪stationLetterKick (Key := Key) slot a r j, stationLetterKick slot a s i⟫_ℂ) / 2 =
        if i = j ∧ r = s then 2 * (stationLetterNumber a r i.1 : ℂ) + 1 else 0 := by
  rcases i with ⟨i,b⟩
  rcases j with ⟨j,d⟩
  by_cases h : r = s
  · subst s
    by_cases hij : i = j
    · subst j
      cases b <;> cases d <;>
        simp only [stationLetterKick, Bool.false_eq_true, ite_false, ite_true, inner_add_left, inner_add_right,
          inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          letterMoveKet_inner (Key := Key) slot ha, letterMoveCount, Complex.conj_I, Prod.mk.injEq,
          and_true, Bool.false_eq_true, Bool.true_eq_false, and_false, Nat.cast_add,
          Nat.cast_one] <;> ring_nf
      norm_num [Complex.I_sq]
    · cases b <;> cases d <;>
        simp [stationLetterKick, letterMoveKet_inner (Key := Key) slot ha, hij, Ne.symm hij]
  · cases b <;> cases d <;>
      simp [stationLetterKick, letterMoveKet_inner (Key := Key) slot ha, h]

theorem stationLetterKick_column (slot : Group → Slot) (a : ℕ) (r : StationLetterIndex ι)
    (j : ι × Bool) :
    let n := stationLetterNumber a r
    let R := stationEquipmentColumns ι Key Group Slot
    let plus := Real.sqrt ((n j.1 : ℝ)+1) • R.V (changeNumber n j.1 (n j.1+1), fun _ => true) (ket slot)
    let minus := Real.sqrt (n j.1 : ℝ) • R.V (changeNumber n j.1 (n j.1-1), fun _ => true) (ket slot)
    stationLetterKick (Key := Key) slot a r j = if j.2 then Complex.I • (plus-minus) else plus+minus := by
  dsimp only
  rw [stationEquipmentColumns_ket, stationEquipmentColumns_ket]
  cases hj : j.2 <;> simp [stationLetterKick, letterMoveKet, letterMoveCount, letterMove, hj, RCLike.real_smul_eq_coe_smul (K := ℂ)]

end QG.Scalar.Measurements.Stations
