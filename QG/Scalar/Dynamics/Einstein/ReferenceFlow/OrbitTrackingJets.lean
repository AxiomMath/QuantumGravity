import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitConsistencyGradient
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitReferenceInterval
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitTrackingChord
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitTrackingSegment

/-! `sp:II:dy:fit-theorem`. Only the local strong gradient and two weak Hessian bounds are
used on the comparison segment. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Geometry (xNorm_nonneg)
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakHilbert weakNorm weakNorm_nonneg
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private abbrev E := ↥freeSpace

/-- The order-six estimates of the finite interaction at smooth points.
The scale of the mixed weak derivative may depend on the point. -/
structure OrbitTrackingJets (r D : ℝ) (f : E → ℝ) : Prop where
  pair : NewtonKernelPair f
  smooth : ContDiff ℝ ∞ (newtonGradient f)
  estimates : ∀ {x : Amp}, SmoothEnergy x → xNorm 6 x ≤ r →
    let G := newtonGradient f
    let p := newtonPoint x
    (∃ g : Amp, SmoothEnergy g ∧ newtonPoint g = G p ∧ xNorm 6 g ≤ D * xNorm 6 x ^ 2) ∧
    (∀ v, weakNorm (fderiv ℝ G p v) ≤ D * xNorm 6 x * weakNorm v) ∧
    ∃ R ≥ (1:ℝ), xNorm 0 x * R ^ 6 = xNorm 6 x ∧
      ∀ b v, weakNorm (iteratedFDeriv ℝ 2 G p ![b,v]) ≤
        D * (R^2 * weakNorm b + ‖b‖) * weakNorm v

variable {r D : ℝ} {f : E → ℝ}

theorem OrbitTrackingJets.regular (jets : OrbitTrackingJets r D f)
    (hD : 0 ≤ D) (hr : r ≤ 1) : OrbitRowRegular r D f := by
  refine ⟨jets.pair,jets.smooth,?_,?_⟩
  · intro y hy hs
    obtain ⟨g,hg,he,hSize⟩ := (jets.estimates hy hs).1
    exact ⟨g,hg,he,hSize.trans (mul_le_of_le_one_right hD
      (pow_le_one₀ (xNorm_nonneg _ _) (hs.trans hr)))⟩
  · intro y hy hs v
    exact ((jets.estimates hy hs).2.1 v).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hD (hs.trans hr)) (weakNorm_nonneg _))

/-- Fix the weak chord constant before the error tolerance and the
finite list. Positive reference mass bounds every interpolation scale
encountered prior to the first exit. -/
theorem orbit_tracking_near {c : Constants} {a T : ℝ} {u : Amp} {q : ℝ → Amp}
    (ref : OrbitReference c a r T u q) (hr : 0 < r) (hD : 0 ≤ D) (hSmall : D*r ≤ 1/2) :
    ∃ δ > (0:ℝ), ∃ K ≥ (0:ℝ), ∀ {f : E → ℝ}, OrbitTrackingJets r D f →
      ∀ t, |t| ≤ T → ∀ {y : Amp}, SmoothEnergy y → xNorm 6 y ≤ r/2 →
        normAmp (y - q t) ≤ δ →
        NewtonEnergyChord (fun z => strongFree z + f z) (newtonPoint y) (newtonPoint (q t))
          (deriv (newtonPoint ∘ q) t) K := by
  let d := Real.sqrt (127/128 * normAmp (newtonStrongCentre c u)^2)
  have hd : 0 < d := Real.sqrt_pos.mpr (mul_pos (by norm_num) ref.positive)
  obtain ⟨C,hC,segment⟩ := orbit_tracking_segment hr hd
  obtain ⟨V,hV,speed⟩ := ref.orbit.equation
  let K := D * (C * (‖weakHilbert‖ * V) + V)
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨d/2,half_pos hd,2*K,by positivity,?_⟩
  intro f jets t ht y hy hSize hNear
  have hFloor : d ≤ normAmp (q t) :=
    (Real.sqrt_le_iff.mpr ⟨Real.sqrt_nonneg _, (ref.collar t ht).1⟩)
  have hSeg := segment hy (ref.orbit.smooth t ht) hSize (ref.six t ht) hNear hFloor
  let b := deriv (newtonPoint ∘ q) t
  have hV' : ‖b‖ ≤ V := (speed t ht).2.1
  have hb : weakNorm b ≤ ‖weakHilbert‖ * V := (weakHilbert.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hV' (norm_nonneg _))
  refine orbit_tracking_chord hK jets.pair jets.smooth ?_
  intro s hs x
  obtain ⟨hz,hBall,hPoint,hR⟩ := hSeg s hs
  obtain ⟨_,hFirst,R,hOne,hEq,hSecond⟩ := jets.estimates hz hBall
  unfold x
  rw [← hPoint]
  refine ⟨fun v => (hFirst v).trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hBall hD).trans hSmall) (weakNorm_nonneg _)),?_⟩
  intro v
  have hCost := add_le_add (mul_le_mul (hR hOne hEq) hb (weakNorm_nonneg b) hC) hV'
  exact (hSecond b v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCost hD)
    (weakNorm_nonneg _))

end QG.Scalar.Dynamics.Einstein
