import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledShiftSum
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationRowOperator

/-! The exact finite occupation decomposition of a marked installed row. -/

noncomputable section
set_option quotPrecheck false
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Removal Fields Recognition FittedTaylorWickSymmetry
open private row_modes_in row_modes_out row_raw_add from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationRowOperator

variable {j : ℕ} (c : Constants) (B : Assignment j) (L r D : ℝ) (ε : Fin 3 → Bool)
    {H : Hilbert} (S : Sectors H) (m : ℕ)

local notation "i" => Fintype.card (TrialPositiveSlots ε) + 1
local notation "o" => Fintype.card (TrialNegativeSlots ε) + 1
local notation "ω" => responseCalibrationInstalledSlots ε
local notation "K" => installedPolarizedKernel c B L r ε
local notation "R" => responseCalibrationPositionRow (m := m) S c r D ω K

private theorem installedPositionRow_add_in {C : ℝ}
    (hK : ResponseCalibrationPositionRowBounds (m := m) S c r D ω K C)
    (place : Option ResponseCalibrationSevenSlots) (x u y : H.E) :
    R place (x+u) y = R place x y + R place u y := by
  unfold responseCalibrationPositionRow
  rw [← integral_add (hK.position place x y) (hK.position place u y)]
  apply integral_congr_ae
  filter_upwards [hK.momenta place x y, hK.momenta place u y] with b hx hu
  rw [← integral_add hx hu]
  apply integral_congr_ae
  filter_upwards [(row_modes_in i o m).ae (row_raw_add S (1+i) m x u)] with p ha
  unfold responseCalibrationRowIntegrand
  split
  · rw [ha]
    ring
  · simp

private theorem installedPositionRow_add_out {C : ℝ}
    (hK : ResponseCalibrationPositionRowBounds (m := m) S c r D ω K C)
    (place : Option ResponseCalibrationSevenSlots) (x y v : H.E) :
    R place x (y+v) = R place x y + R place x v := by
  unfold responseCalibrationPositionRow
  rw [← integral_add (hK.position place x y) (hK.position place x v)]
  apply integral_congr_ae
  filter_upwards [hK.momenta place x y, hK.momenta place x v] with b hy hv
  rw [← integral_add hy hv]
  apply integral_congr_ae
  filter_upwards [(row_modes_out i o m).ae (row_raw_add S (1+o) m y v)] with p ha
  unfold responseCalibrationRowIntegrand
  split
  · rw [ha, map_add]
    ring
  · simp

/-- A finite sum of sharp count components can be substituted into the
literal installed position integral on both sides. This holds for each
of the seven signed rows and for the unmarked row. -/
theorem installedPositionRow_sum_product (hL : 0 < L) (hr : 0 < r)
    (place : Option ResponseCalibrationSevenSlots) {α : Type*} (E : Finset α)
    (u v : α → H.E) :
    R place (∑ n ∈ E, u n) (∑ n ∈ E, v n) =
      ∑ z ∈ E ×ˢ E, R place (u z.1) (v z.2) := by
  obtain ⟨_, hK⟩ := installedPolarizedKernel_positionRowBounds S c B L r D ε m hL hr
  have hIn (x u y : H.E) := installedPositionRow_add_in c B L r D ε S m hK place x u y
  have hOut (x y v : H.E) := installedPositionRow_add_out c B L r D ε S m hK place x y v
  let enter (y : H.E) : H.E →+ ℂ :=
    { toFun := fun x => R place x y
      map_add' := fun x u => hIn x u y
      map_zero' := by
        have h := hIn 0 0 y
        rw [zero_add] at h
        change R place 0 y = 0
        linear_combination -h }
  let exit (x : H.E) : H.E →+ ℂ :=
    { toFun := fun y => R place x y
      map_add' := fun y v => hOut x y v
      map_zero' := by
        have h := hOut x 0 0
        rw [zero_add] at h
        change R place x 0 = 0
        linear_combination -h }
  rw [Finset.sum_product]
  exact (map_sum (enter (∑ n ∈ E, v n)) u E).trans
    (Finset.sum_congr rfl (fun n _ => map_sum (exit (u n)) v E))

end QG.Scalar.Scattering.ParticleCalibration
