import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalOrbit
import QG.Scalar.Integration.LocalTests.RegisteredColourOverlap

/-! A soft replacement for either placement of the cut Newton column. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredConversionWindow (narrow)
open private narrowSquare_borel narrowSquare_norm_le_projection wideSupport_measurable
  from QG.Scalar.Integration.LocalTests.RegisteredColourOverlap
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private outer_energy_project_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount
open private outer_energy_multiplier_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterCountGuards

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- Cutting the soft replacement at the smaller count and the same energy
band gives an approximant for both exterior placements. -/
theorem newton_ray_placement (c : Constants) (s : Schedule) (j K : ℕ)
    {d L : ℝ} {n : ℕ} (hn : n ≤ ⌈L^4⌉₊) {v z : completedHilbert.E}
    (hCount : let P : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
      ‖v - P v‖ ≤ 3*(L^8)⁻¹)
    (hErr : ‖v - z‖ ≤ (L^8)⁻¹) (hVac : newtonLocalVacuum K z = z) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let w := newtonLocalCut c d L v
    let N := E.bounded (fun e => narrow c s j e * narrow c s j e)
    ∀ x, x = w ∨ x = N w →
      finiteCount (base c) ⌈L^4⌉₊ x ∧
        ∃ y, ‖x - y‖ ≤ 8*(L^8)⁻¹ ∧ finiteCount (base c) n y ∧
          E.P (newtonColourBand d 3) y = y ∧ newtonLocalVacuum K y = y := by
  intro E w N
  let M : Spectrum completedHilbert := (base c).F.number
  let Q (k : ℕ) := M.P (Iic (k : ℝ))
  let P := E.P (newtonColourBand d 3)
  let m := ⌈L^4⌉₊
  let y := P (Q n z)
  let V := newtonLocalVacuum K
  let A := relativeEntry_countBandNumber {p : Space3 | ‖p‖ ∈ Ioi (6/(2 : ℝ)^(K*K))}
    (measurableSet_Ioi.preimage continuous_norm.measurable)
  have hBand : MeasurableSet (newtonColourBand d 3) := measurableSet_Icc
  have hQCount (k : ℕ) (u : completedHilbert.E) : finiteCount (base c) k (Q k u) :=
    outer_projection_of_subset M measurableSet_Iic measurableSet_Iic Subset.rfl u
  have hwCount : finiteCount (base c) m w :=
    outer_energy_project_finiteCount (x := base c) hBand (hQCount m v)
  have hyCount : finiteCount (base c) n y :=
    outer_energy_project_finiteCount (x := base c) hBand (hQCount n z)
  have hyBand : P y = y := outer_projection_of_subset E hBand hBand Subset.rfl (Q n z)
  have hVacComm {g : ℝ → ℂ} (hg : IsBoundedBorel g) (u : completedHilbert.E) :
      V (E.bounded g u) = E.bounded g (V u) := by
    change (A.spectral completedSectors).P (Iio 1) (E.bounded g u) =
      E.bounded g ((A.spectral completedSectors).P (Iio 1) u)
    rw [← boundedInd _ measurableSet_Iio]
    exact wickVertexDyadic_energyShell_commute completedSectors c.hbar A
      (indBB measurableSet_Iio) hg u
  have hVacBand (u : completedHilbert.E) : V (P u) = P (V u) := by
    change V (E.P (newtonColourBand d 3) u) = E.P (newtonColourBand d 3) (V u)
    rw [← boundedInd E hBand]
    exact hVacComm (indBB hBand) u
  have hVacCount : Commute V (Q n) :=
    shell_commute completedSectors A ShellObservable.number measurableSet_Iio measurableSet_Iic
  have hyVac : V y = y := by
    change V (P (Q n z)) = P (Q n z)
    have hCountComm : V (Q n z) = Q n (V z) := DFunLike.congr_fun hVacCount.eq z
    rw [hVacBand, hCountComm, show V z = z from hVac]
  have hNested : Q m (Q n z) = Q n z :=
    outer_projection_of_subset M measurableSet_Iic measurableSet_Iic
      (Iic_subset_Iic.mpr (Nat.cast_le.mpr hn)) z
  have hQContract (k : ℕ) (u : completedHilbert.E) : ‖Q k u‖ ≤ ‖u‖ :=
    (fromSpectral M).toEvents.contract measurableSet_Iic u
  have hReplace : ‖v - Q n z‖ ≤ 4*(L^8)⁻¹ := calc
    _ = ‖(v - Q n v) + Q n (v - z)‖ := by rw [map_sub (Q n), sub_add_sub_cancel]
    _ ≤ ‖v - Q n v‖ + ‖Q n (v - z)‖ := norm_add_le _ _
    _ ≤ 3*(L^8)⁻¹ + (L^8)⁻¹ := add_le_add hCount ((hQContract n _).trans hErr)
    _ = _ := by ring
  have hDist : ‖w - y‖ ≤ 8*(L^8)⁻¹ := by
    change ‖P (Q m v) - P (Q n z)‖ ≤ _
    rw [← map_sub P, ← hNested, ← map_sub (Q m)]
    exact ((fromSpectral E).toEvents.contract hBand _).trans
      ((hQContract m _).trans (hReplace.trans
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))))
  have hN := narrowSquare_borel c s j
  have hNContract (u : completedHilbert.E) : ‖N u‖ ≤ ‖u‖ :=
    (narrowSquare_norm_le_projection c s j u).trans
      ((fromSpectral E).toEvents.contract (wideSupport_measurable c j) u)
  intro x hx
  rcases hx with rfl | rfl
  · exact ⟨hwCount, y, hDist, hyCount, hyBand, hyVac⟩
  · refine ⟨outer_energy_multiplier_finiteCount (x := base c) hN hwCount,
      N y, ?_, outer_energy_multiplier_finiteCount (x := base c) hN hyCount, ?_, ?_⟩
    · rw [← map_sub N]
      exact (hNContract _).trans hDist
    · have hComm (u : completedHilbert.E) : P (N u) = N (P u) := by
        change E.P (newtonColourBand d 3) (E.bounded _ u) =
          E.bounded _ (E.P (newtonColourBand d 3) u)
        rw [← boundedInd E hBand, boundedMul E (indBB hBand) hN,
          boundedMul E hN (indBB hBand), mul_comm]
      exact (hComm y).trans (congrArg N hyBand)
    · exact (hVacComm hN y).trans (congrArg N hyVac)

end QG.Scalar.Laboratory
