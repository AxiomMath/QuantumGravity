import QG.Scalar.Integration.ClockLines.RegisteredLineCharacters
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMomentum
import QG.Recognition.Transfer

/-! Translation commutation gives commutation with measurable momentum cuts. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel Recognition
open private momentumSpectral from QG.Scalar.BlackHoles.Microscopic.Clocks.LateMomentum
open private boundedAdd boundedSmul from QG.Spectral.Continuous

set_option autoImplicit false

/-- An operator commuting with every spatial translation commutes with every
measurable projection in the physical momentum coordinates of the binding rows. -/
theorem lineTranslation_cut {c : Constants} (x : Realized c) (P : Op x.H)
    (h : ∀ Y : Space3, Commute (Canonical.SpatialInput.translate x Y) P)
    (U : Set Space3) (hU : MeasurableSet U) :
    Commute (QG.Scalar.Binding.RowMomentum.cut x U) P := by
  let E := momentumSpectral x
  change E.P U * P = P * E.P U
  rw [← boundedInd E hU]
  apply ContinuousLinearMap.ext
  intro v
  change E.bounded (ind U) (P v) = P (E.bounded (ind U) v)
  let _ := E.finite v
  let _ := E.finite (P v)
  let ρ := E.law v + E.law (P v)
  apply lineCharacters.induction ρ (fun f => E.bounded f (P v) = P (E.bounded f v))
  · intro Y
    dsimp only [E]
    rw [lineCharacters_translate]
    exact DFunLike.congr_fun (h Y).eq v
  · have hZero (w : x.H.E) : E.bounded 0 w = 0 := by
      simpa only [zero_smul] using boundedSmul E 0 bbOne w
    rw [hZero, hZero, map_zero]
  · intro f g hf hg hF hG
    rw [boundedAdd E hf hg, boundedAdd E hf hg, map_add, hF, hG]
  · intro z f hf hF
    rw [boundedSmul E z hf, boundedSmul E z hf, map_smul, hF]
  · intro u hu hComm hlim
    have hBounded (w : x.H.E) (hw : E.law w ≤ ρ) :
        Tendsto (fun n => E.bounded (u n) w) atTop (𝓝 (E.bounded (ind U) w)) := by
      let _ := E.finite w
      let I := ((fromSpectral E).repr w).iso
      have hEval {f : Space3 → ℂ} (hf : IsBoundedBorel f) :
          E.bounded f w = I (sqRep (E.law w) f) := boundedEval E hf w
      have hLaw := sqMulLimit hw hu (indBB hU) bbOne hlim
      simp only [mul_one] at hLaw
      rw [hEval (indBB hU)]
      exact ((I.continuous.tendsto _).comp hLaw).congr fun n => (hEval (hu n)).symm
    have hLeft := hBounded (P v) (Measure.le_add_left le_rfl)
    have hRight := (P.continuous.tendsto _).comp (hBounded v (Measure.le_add_right le_rfl))
    exact tendsto_nhds_unique hLeft (hRight.congr fun n => (hComm n).symm)

end QG.Scalar.Integration.RegisteredClockBlocks
