import QG.Scalar.Fields.Newton.Readings.HighPhaseAxis
import QG.Scalar.Fields.Newton.Readings.HighPhaseSymmetric
import QG.Scalar.Fields.Newton.Readings.HighScreenDistance
import QG.Scalar.Fields.Newton.Readings.HighSecondPolarization
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitScreenTest

/-! Control of the actual amplitude propagator on a signed prefix.
The clock, inverse and implemented tangent come from one quadratic
coefficient. Only the Hessian and its four physical derivatives enter. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory Scattering Geometry.Dirichlet Canonical.BH.RegularFlow
open QG.Scalar.Geometry (AmpCore amplitudePoint)
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

private abbrev E := ↥freeSpace
local notation "J[" c "]" => completedSectors.jointEnergy (Constants.hbar c) 1
local notation "EndJ[" c "]" => Module.End ℂ (movingEnergyCore J[c])
local notation "Auto" => Unitary completedHilbert completedHilbert

/-- The same two weak estimates control both the inverse on smooth
inputs and the direct comparison on a moving signed variation. -/
theorem HighScreenFlow.control {c : Constants} {Q : ℝ → EndJ[c]} {V : Auto}
    {t T ρ ε : ℝ} (H : HighScreenFlow c t (fun s => highFreeEnergy c + Q s) V)
    {F : E → ℝ} {a : Amp → ℝ} {y : ℝ → Amp} {grad : Amp → Amp} {z : Amp}
    (hF : NewtonKernelPair F) (hSmooth : ContDiff ℝ ∞ (newtonGradient F))
    (hInvariant : ∀ b x, F (newtonTranslate b x) = F x)
    (hVal : ∀ {f : Amp}, Amplitude f → ∀ hf : X 2 (toEnergy c f), F (trialStrongPoint hf) = a f)
    (hSolve : solves ρ grad z y T) (ht : |t| < T)
    (hAmp : ∀ s ∈ uIcc 0 t, Amplitude (toAmp c (y s)))
    (hSecond : ∀ s ∈ uIcc 0 t, HighSecond c (toAmp c (y s)) a (Q s))
    (hε : 0 ≤ ε) (hSize : ε ≤ 1/4) (hClock : 4 * |t| * ε ≤ 1)
    (hNear : ∀ s, |s| ≤ T → ∀ v,
      weakNorm (fderiv ℝ (newtonGradient F) (newtonPoint (y s)) v) ≤ ε * weakNorm v)
    (hAxis : ∀ s ∈ uIcc 0 t, ∀ j : Axis, ∀ v,
      weakNorm (iteratedFDeriv ℝ 2 (newtonGradient F) (newtonPoint (y s))
        ![newtonPoint (spatialAxis j (y s)), v]) ≤ ε * weakNorm v)
    (hTime : ∀ s ∈ uIcc 0 t, ∀ v,
      weakNorm (iteratedFDeriv ℝ 2 (newtonGradient F) (newtonPoint (y s))
        ![newtonPoint (vectorField (grad (y s))), v]) ≤ ε * weakNorm v) :
    (‖H.T.symm.toContinuousLinearMap‖ ≤ 2 ∧ |H.p t - t| ≤ ε * |t| ∧
      ∀ x, ∀ hx : AmpCore c x,
        ‖H.T.symm (amplitudePoint hx.2) - amplitudePoint hx.2‖ ≤
          |t| * 2 * (|-1/c.hbar| * Real.sqrt c.hbar * (8 * ε * xNorm 1 x))) ∧
      QG.Scalar.Dynamics.Einstein.OrbitScreenTest c t
        (fun s => highPhaseSymmetrizer F (newtonPoint (y s))) H.tangent := by
  have hZero : |(0 : ℝ)| < T := by
    simpa only [abs_zero] using (abs_nonneg t).trans_lt ht
  have hInterior : uIcc 0 t ⊆ Ioo (-T) T :=
    ordConnected_Ioo.uIcc_subset (abs_lt.mp hZero) (abs_lt.mp ht)
  have hT {s : ℝ} (hs : s ∈ uIcc 0 t) : |s| < T := abs_lt.mpr (hInterior hs)
  let S s := highPhaseSymmetrizer F (newtonPoint (y s))
  have hy (s : ℝ) (hs : s ∈ uIcc 0 t) := (hSolve.2 s (abs_le.mp (hT hs).le)).2.1
  have hS (s : ℝ) (hs : s ∈ uIcc 0 t) (x : Amp) (hx : SmoothEnergy x) :
      SmoothEnergy (S s x) := high_phase_smooth hF hSmooth hInvariant (hy s hs) hx
  have hDeriv (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivAt (fun q => newtonPoint (y q)) (newtonPoint (vectorField (grad (y s)))) s :=
    newton_point_derivative (solves_coordinates_hasDerivAt hSolve 2 s (abs_le.mp (hT hs).le))
  have hLoc (s : ℝ) (hs : s ∈ uIcc 0 t) : ∃ M : ℝ, ∀ᶠ q in 𝓝[≠] s, ∀ v,
      weakNorm (fderiv ℝ (newtonGradient F) (newtonPoint (y q)) v) ≤ M * weakNorm v := by
    refine ⟨ε,?_⟩
    have h : ∀ᶠ q in 𝓝[≠] s, |q| < T :=
      (continuous_abs.continuousAt.eventually_lt_const (hT hs)).filter_mono nhdsWithin_le_nhds
    exact h.mono fun q hq => hNear q hq.le
  obtain ⟨hN,hSym,hD⟩ := high_phase_symmetric hF hSmooth hDeriv
    (fun s hs => hNear s (hT hs).le) hTime hLoc hS
  have hEq (s : ℝ) (hs : s ∈ uIcc 0 t) :=
    high_second_polarization hF hSmooth hVal (hy s hs 2) (hAmp s hs) (hSecond s hs)
      hs H.differential (H.hessian s hs) (hS s hs) (hSym s hs)
  obtain ⟨hDate,hWeighted⟩ := H.distance hε hS hEq hN (fun s hs =>
    high_phase_axis hF hSmooth hInvariant (hy s hs) hε (hNear s (hT hs).le) (hAxis s hs))
  obtain ⟨K,M,hM,hBound,hCont,hK,hSkew,hPaths⟩ := H.equation
  have hClose (s : ℝ) (hs : s ∈ uIcc 0 t) (x : Amp) (hx : SmoothEnergy x) :=
    (hN s hs x hx).trans (mul_le_mul_of_nonneg_right hSize (Real.sqrt_nonneg _))
  obtain ⟨hInv,hTest⟩ := high_tangent_control c H.derivative H.differential hK hS hEq hε
    hClock hClose hSym hD hSkew hPaths hM hBound hCont
  refine ⟨⟨hInv,hDate,fun x hx => hTest x hx _ ?_ (hWeighted x hx.1)⟩,?_⟩
  · exact mul_nonneg (mul_nonneg (by norm_num) hε) (Real.sqrt_nonneg _)
  · intro w d hw he hA h₁ hDer η hη hResidual
    exact QG.Scalar.Dynamics.Einstein.orbit_screen_compare H hS hEq hε hClock hClose hSym hD
      hw he hA h₁ hDer hη hResidual

end QG.Scalar.Fields
