import QG.Scalar.Measurements.Stations.Writing.StationJointComparison

/-! Off-diagonal comparison for the fixed-record data test. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson QG.Approximation
open scoped InnerProductSpace Classical

namespace QG.Scalar.Measurements.Stations

open Canonical Canonical.Stations Canonical.StationFlags
open QG.Recognition QG.Witness
open ScalarModel.Stations (groupAt)
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {w : Field x} {b : ℝ} {χ : Test} {Q : Prior e χ b modes} {N : ℕ} {L C : ℝ}
  {K Y : Hilbert} {α : Type} [Fintype α] {R : Split x.H K Y} {T : PilotPlan w Q N L C}
  {G : α → ℝ → Op Y} {F : ↥T.records → α → ℝ → Op Y} {b₀ ε : ℝ}

/-- The same phase on the two occupied columns cancels in every equipment matrix entry. -/
theorem StationDataTest.sharp (test : StationDataTest R T G F b₀ ε)
    {W : ℝ → Unitary Y Y} {D : ↥T.records → ℝ → Unitary Y Y}
    {W₁ : α → ℝ → Unitary Y Y} {D₁ : ↥T.records → α → ℝ → Unitary Y Y}
    (hW : StationSolution (fun s => ∑ i, G i s) 0 W)
    (hD : ∀ r, StationSolution (fun s => ∑ i, F r i s) T.finish (D r))
    (hW₁ : ∀ i, StationSolution (G i) 0 (W₁ i))
    (hD₁ : ∀ r i, StationSolution (F r i) T.finish (D₁ r i))
    (r : ↥T.records) {t : ℝ} (ht : t ∈ Icc T.finish Q.time)
    {δ : ℝ} (U : Unitary Y Y) {a : ℂ} (ha : ‖a‖ = 1)
    {u v : K.E} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hu' : ‖D r t (W b₀ (R.pair x.o u)) - a • U (R.pair x.o u)‖ ≤ δ)
    (hv' : ‖D r t (W b₀ (R.pair x.o v)) - a • U (R.pair x.o v)‖ ≤ δ)
    (E : Op K) (hE : ‖E‖ ≤ 1) :
    ‖⟪u, ((Finset.univ : Finset α).toList.foldl (fun B i => stationVacuum x R
        (sandwich (unitaryOp (D₁ r i t) * unitaryOp (W₁ i b₀)) (R.right.pull B))) E) v⟫_ℂ -
      ⟪U (R.pair x.o u), R.right.pull E (U (R.pair x.o v))⟫_ℂ‖ ≤ ε+2*δ := by
  let B := R.right.pull E
  let joint := stationVacuum x R
    (sandwich (unitaryOp (D r t) * unitaryOp (W b₀)) B)
  let data := (Finset.univ : Finset α).toList.foldl (fun A i =>
    stationVacuum x R (sandwich (unitaryOp (D₁ r i t) * unitaryOp (W₁ i b₀)) (R.right.pull A))) E
  let actual (z : K.E) := D r t (W b₀ (R.pair x.o z))
  let reference (z : K.E) := a • U (R.pair x.o z)
  have hDifference : ‖data - joint‖ ≤ ε := by
    rw [norm_sub_rev]
    exact test W D W₁ D₁ hW hD hW₁ hD₁ r t ht E hE
  have hEntry : ⟪u, joint v⟫_ℂ = ⟪actual u, B (actual v)⟫_ℂ := by
    simp only [joint, stationVacuum, sandwichEntry, mul_apply_eq_comp, actual]
    rfl
  have hData : ‖⟪u, data v⟫_ℂ - ⟪actual u, B (actual v)⟫_ℂ‖ ≤ ε := by
    rw [← hEntry, ← inner_sub_right, ← sub_apply]
    have hApply : ‖(data - joint) v‖ ≤ ε :=
      ((data - joint).le_opNorm v).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hv).trans hDifference)
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hu).trans hApply)
  have hContract (y : Y.E) : ‖B y‖ ≤ ‖y‖ :=
    (B.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _)
      ((pullNorm R.right.toOperation E).trans hE))
  have hActual : ‖actual v‖ ≤ 1 := by
    simpa only [actual, (D r t).norm_map, (W b₀).norm_map, pairNorm, Cutoffs.vacuumNorm x.D,
      one_mul] using hv
  have hReference : ‖reference u‖ ≤ 1 := by
    simpa only [reference, norm_smul, ha, U.norm_map, pairNorm, Cutoffs.vacuumNorm x.D,
      one_mul] using hu
  have hPhase : ⟪reference u, B (reference v)⟫_ℂ =
      ⟪U (R.pair x.o u), B (U (R.pair x.o v))⟫_ℂ := by
    simp only [reference, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
    rw [Complex.mul_conj', ha]
    norm_num
  have hSplit : ⟪actual u, B (actual v)⟫_ℂ - ⟪reference u, B (reference v)⟫_ℂ =
      ⟪actual u - reference u, B (actual v)⟫_ℂ +
        ⟪reference u, B (actual v - reference v)⟫_ℂ := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    abel
  have hLeft : ‖⟪actual u - reference u, B (actual v)⟫_ℂ‖ ≤ δ :=
    (norm_inner_le_norm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ((hContract _).trans hActual)).trans hu')
  have hRight : ‖⟪reference u, B (actual v - reference v)⟫_ℂ‖ ≤ δ :=
    (norm_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hReference).trans ((hContract _).trans hv'))
  have hSharp : ‖⟪actual u, B (actual v)⟫_ℂ -
      ⟪U (R.pair x.o u), B (U (R.pair x.o v))⟫_ℂ‖ ≤ 2*δ := by
    rw [← hPhase, hSplit, two_mul]
    exact norm_add_le_of_le hLeft hRight
  change ‖⟪u, data v⟫_ℂ - ⟪U (R.pair x.o u), B (U (R.pair x.o v))⟫_ℂ‖ ≤ _
  rw [← sub_add_sub_cancel ⟪u, data v⟫_ℂ ⟪actual u, B (actual v)⟫_ℂ]
  exact norm_add_le_of_le hData hSharp

end QG.Scalar.Measurements.Stations
