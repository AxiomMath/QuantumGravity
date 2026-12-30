import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularVolume
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchMass
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingOddMultiplier
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPolynomialLinear

/-! The exact normalized launch is odd, and its spectrum has zero double divergence. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open scoped ContDiff SchwartzMap

set_option autoImplicit false

open private launchWave_smooth from QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchForm
open private launchMassWave from QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchMass
open private radial radial_apply rowDiv fourier_radial
  from QG.Scalar.Measurements.Survey.Launches.PilotGrazingOddMultiplier
open private grazingComplexFourier_eq_faceFlat from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularVolume

theorem pilotGrazingLaunchOdd (χ : ContDiffBump (0 : Space3)) (a : Space3 → ℂ)
    (ha : ContDiff ℝ ∞ a) (hAnn : ∀ x ∈ tsupport a, χ.rOut < ‖x‖)
    (b : ℂ) (l : ℝ) (y p : Space3) (m : ℝ)
    (g : Axis × Axis → 𝓢(Space3, ℂ)) (z : Amp)
    (hg : ∀ i j x, g (i,j) x = ((m⁻¹:ℝ):ℂ) * pilotGrazingLaunchTensor χ a b l y p i j x)
    (hz : ∀ k, z k sc = 0 ∧ ∀ i j, z k (tt i j) = faceFlatComplexFourier (g (i,j)) k) :
    PilotGrazingOddTensor (fun i j => ⇑(g (i,j))) ∧
    ∀ k, (∑ i : Axis, ∑ j : Axis, grazingD i (grazingD j (fun v => z v (tt i j))) k) = 0 := by
  let u := fun x => a x * launchMassWave b l y p x
  let c : ℂ := ((m⁻¹ : ℝ) : ℂ) * ((l⁻¹ : ℝ) : ℂ)^6
  have hu : ContDiff ℝ ∞ u := ha.mul (launchWave_smooth _ l y p _)
  have hSupport : tsupport u ⊆ tsupport a := tsupport_mul_subset_left
  have huAnn : ∀ x ∈ tsupport u, χ.rOut < ‖x‖ := fun x hx => hAnn x (hSupport hx)
  have hPhysical : (fun i j => ⇑(g (i,j))) =
      fun i j x => c * grazingPolynomialTensor i j u x := by
    funext i j x
    rw [hg]
    change ((m⁻¹ : ℝ) : ℂ) * (((l⁻¹ : ℝ) : ℂ)^6 * grazingCartesianTensor χ i j u x) =
      c * grazingPolynomialTensor i j u x
    rw [pilotGrazingPolynomialCompact χ hu huAnn i j, ← mul_assoc]
  have hOdd : PilotGrazingOddTensor (fun i j => ⇑(g (i,j))) := by
    rw [hPhysical]
    exact (pilotGrazingOddTensor hu).mul c
  refine ⟨hOdd, fun k => ?_⟩
  let T (i j : Axis) := g (i,j)
  let FT (i j : Axis) := grazingComplexFourier (T i j)
  have hRadial : radial T = 0 := by
    ext1 x
    simpa only [radial_apply, zero_apply] using hOdd.radial x
  have hDouble : (∑ i : Axis, grazingSchwartzD i (rowDiv FT i)) = 0 := by
    have h := fourier_radial T
    rw [hRadial, map_zero] at h
    exact neg_eq_zero.mp h.symm
  have hFourierFun (i j : Axis) : (FT i j : Space3 → ℂ) = fun v => z v (tt i j) := by
    funext v
    exact (grazingComplexFourier_eq_faceFlat (T i j) v).trans ((hz v).2 i j).symm
  have hRow (i : Axis) : (rowDiv FT i : Space3 → ℂ) =
      fun v => ∑ j : Axis, grazingD j (fun w => z w (tt i j)) v := by
    funext v
    simp only [rowDiv, sum_apply, grazingSchwartzD_apply, hFourierFun]
  have hSmooth (i j : Axis) : ContDiff ℝ ∞ (grazingD j (fun v => z v (tt i j))) := by
    rw [← hFourierFun]
    exact (grazingSchwartzD j (FT i j)).smooth ⊤
  have hTerm (i : Axis) : grazingSchwartzD i (rowDiv FT i) k =
      ∑ j : Axis, grazingD i (grazingD j (fun v => z v (tt i j))) k := by
    rw [grazingSchwartzD_apply, hRow, grazingD_sum _ _ _ (fun j _ => hSmooth i j)]
  simpa only [sum_apply, hTerm, zero_apply] using
    congrArg (fun f : 𝓢(Space3, ℂ) => f k) hDouble

end QG.Scalar.Measurements.Stations
