import QG.Scalar.Fields.Flight.Screen.FlightFrameExponential
import QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentExp

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

local instance frameTangentSymmetryTopology :
    IsTopologicalRing ((amplitudeSpace × amplitudeSpace) →L[ℝ] (amplitudeSpace × amplitudeSpace)) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing _
    ContinuousLinearMap.toSeminormedRing.toNonUnitalSeminormedRing

open private frameExponential_path from QG.Scalar.Fields.Flight.Screen.FlightFrameExponential

theorem flight_frame_tangent_symmetry (A B : FrameOp)
    (hA : ∀ u v, (⟪u,A v⟫_ℂ).im = (⟪v,A u⟫_ℂ).im)
    (hB : ∀ u v, (⟪u,B v⟫_ℂ).im = (⟪v,B u⟫_ℂ).im)
    (u v : amplitudeSpace × amplitudeSpace) :
    let T := NormedSpace.exp (flightFrameTangentOp A B)
    (⟪(T u).1,(T v).1⟫_ℂ).im = (⟪u.1,v.1⟫_ℂ).im ∧
    (⟪(T u).1,(T v).2⟫_ℂ).im + (⟪(T u).2,(T v).1⟫_ℂ).im =
      (⟪u.1,v.2⟫_ℂ).im + (⟪u.2,v.1⟫_ℂ).im := by
  intro T
  let K := flightFrameTangentOp A B
  obtain ⟨f, hf₀, hf₁, hf⟩ := frameExponential_path K u
  obtain ⟨g, hg₀, hg₁, hg⟩ := frameExponential_path K v
  change f 1 = T u at hf₁
  change g 1 = T v at hg₁
  have hCoords (z : ℝ → amplitudeSpace × amplitudeSpace)
      (hz : ∀ t, HasDerivAt z (K (z t)) t) (t : ℝ) :
      HasDerivAt (fun r => (z r).1) (A (z t).1) t ∧
      HasDerivAt (fun r => (z r).2) (B (z t).1 + A (z t).2) t := by
    exact ⟨(ContinuousLinearMap.fst ℝ amplitudeSpace amplitudeSpace).hasFDerivAt.comp_hasDerivAt t
        (hz t),
      (ContinuousLinearMap.snd ℝ amplitudeSpace amplitudeSpace).hasFDerivAt.comp_hasDerivAt t
        (hz t)⟩
  have hIm {x y : ℝ → amplitudeSpace} {x' y' : amplitudeSpace} {t : ℝ}
      (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
      HasDerivAt (fun r => (⟪x r,y r⟫_ℂ).im)
        ((⟪x t,y'⟫_ℂ).im + (⟪x',y t⟫_ℂ).im) t := by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hx.inner ℂ hy)
    change HasDerivAt (fun r => (⟪x r,y r⟫_ℂ).im) (⟪x t,y'⟫_ℂ + ⟪x',y t⟫_ℂ).im t at h
    simpa only [Complex.add_im] using h
  have hSwap (x y : amplitudeSpace) : (⟪x,y⟫_ℂ).im = -(⟪y,x⟫_ℂ).im :=
    inner_im_symm (𝕜 := ℂ) x y
  have hSkewA (x y : amplitudeSpace) : (⟪A x,y⟫_ℂ).im = -(⟪x,A y⟫_ℂ).im := by
    rw [hSwap (A x) y, hA y x]
  have hSkewB (x y : amplitudeSpace) : (⟪B x,y⟫_ℂ).im = -(⟪x,B y⟫_ℂ).im := by
    rw [hSwap (B x) y, hB y x]
  have hFirst (t : ℝ) : HasDerivAt (fun r => (⟪(f r).1,(g r).1⟫_ℂ).im) 0 t := by
    simpa only [hSkewA, add_neg_cancel] using hIm (hCoords f hf t).1 (hCoords g hg t).1
  have hMixed (t : ℝ) :
      HasDerivAt (fun r => (⟪(f r).1,(g r).2⟫_ℂ).im + (⟪(f r).2,(g r).1⟫_ℂ).im) 0 t := by
    have h := (hIm (hCoords f hf t).1 (hCoords g hg t).2).add
      (hIm (hCoords f hf t).2 (hCoords g hg t).1)
    simp only [inner_add_right, inner_add_left, Complex.add_im, hSkewA, hSkewB] at h
    exact h.congr_deriv (by ring)
  have h₁ := is_const_of_deriv_eq_zero (fun t => (hFirst t).differentiableAt)
    (fun t => (hFirst t).deriv) 1 0
  have h₂ := is_const_of_deriv_eq_zero (fun t => (hMixed t).differentiableAt)
    (fun t => (hMixed t).deriv) 1 0
  exact ⟨by simpa only [hf₀, hf₁, hg₀, hg₁] using h₁,
    by simpa only [hf₀, hf₁, hg₀, hg₁] using h₂⟩

end QG.Scalar.Fields
