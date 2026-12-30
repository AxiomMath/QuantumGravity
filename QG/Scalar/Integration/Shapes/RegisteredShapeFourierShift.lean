import QG.Scalar.Integration.Shapes.RegisteredShapeFourier
import QG.Scalar.Integration.ClockLines.RegisteredLineCharacters
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalRecoilMomentum

/-! Fourier translation in the recoil centre on the original frame measure. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open ScalarModel ScalarModel.BH
open Canonical.BH.IdleLaw (RecoilTransform)
open Canonical.SpatialInput (translate)
open RegisteredClockBlocks (lineCharacters)
open QG.Scalar.Microscopic.PhysicalPolygonResidualSupport (recoil_commute_compLp)
open QG.Scalar.Microscopic.PhysicalRecoilMomentum (shift modulation fourier_shift)
open private shift_preserving shift_ae modulation_ae
  from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalRecoilMomentum

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 4096

/-- The shift of the original recoil centre gives the negative carrier
character and keeps the same physical translation on the Hilbert fibre. -/
theorem frameFourier_shift {c : Constants} (x : Realized c) (μ : Measure Mat3)
    [IsProbabilityMeasure μ] (T : RecoilTransform x.H) (U V : Signal x μ) (Y : Space3)
    (hShift : ∀ᵐ q ∂μ.prod (volume : Measure Four),
      V q = translate x Y (U (q.1,q.2.1,q.2.2 - Y))) :
    ∀ᵐ q ∂μ.prod (volume : Measure Four), frameFourier x μ T V q =
      lineCharacters.val Y q.2.2 • translate x Y (frameFourier x μ T U q) := by
  let D := translate x Y
  let : MeasurableSpace x.H.E := borel x.H.E
  let : BorelSpace x.H.E := ⟨rfl⟩
  have hCharacter : Measurable (fun q : Mat3 × Four => lineCharacters.val Y q.2.2) :=
    (lineCharacters.bb Y).1.comp measurable_snd.snd
  have hRight : Measurable (fun q : Mat3 × Four =>
      lineCharacters.val Y q.2.2 • D (frameFourier x μ T U q)) :=
    hCharacter.smul (D.continuous.measurable.comp (Lp.stronglyMeasurable (frameFourier x μ T U)).measurable)
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (Lp.stronglyMeasurable (frameFourier x μ T V)).measurable hRight)).mpr ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hShift, frameFourier_section x μ T U,
    frameFourier_section x μ T V] with g hInput hU hV
  obtain ⟨u, hu, hFourierU⟩ := hU
  obtain ⟨v, hv, hFourierV⟩ := hV
  have hClass : v = D.compLp (shift (-Y) u) := by
    apply Lp.ext
    filter_upwards [hv, hInput, (shift_preserving (-Y)).quasiMeasurePreserving.ae_eq_comp hu,
      D.coeFn_compLp (shift (-Y) u), shift_ae (-Y) u] with q hvq hq huq hD hS
    have hCentre : q + (0,-Y) = (q.1,q.2 - Y) :=
      Prod.ext (add_zero q.1) (sub_eq_add_neg q.2 Y).symm
    change u (q + (0,-Y)) = U (g, q + (0,-Y)) at huq
    change D.compLp (shift (-Y) u) q = D (shift (-Y) u q) at hD
    rw [hD, hS, huq, hCentre]
    exact hvq.trans hq
  rw [hClass, recoil_commute_compLp, fourier_shift] at hFourierV
  filter_upwards [hFourierV, hFourierU, D.coeFn_compLp (modulation (-Y) (T.fourier u)),
    modulation_ae (-Y) (T.fourier u)] with q hV hU hD hM
  change modulation (-Y) (T.fourier u) q = cis ⟪q.2,-Y⟫_ℝ • T.fourier u q at hM
  have hPhase : cis ⟪q.2,-Y⟫_ℝ = lineCharacters.val Y q.2 := by
    change cis ⟪q.2,-Y⟫_ℝ = cis (-⟪Y,q.2⟫_ℝ)
    rw [inner_neg_right, real_inner_comm q.2 Y]
  change D.compLp (modulation (-Y) (T.fourier u)) q = D (modulation (-Y) (T.fourier u) q) at hD
  change frameFourier x μ T V (g,q) = lineCharacters.val Y q.2 • D (frameFourier x μ T U (g,q))
  rw [hV, hD, hM, map_smul, hPhase, hU]

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
