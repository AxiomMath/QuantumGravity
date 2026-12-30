import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedDuhamel
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationWeights
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Weight decoding on the two-crossing formula and differentiation on the
original time and angular measures. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition

private theorem crossingKernelLp_decode {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (K T d e : H →L[ℂ] H) (h : ∀ v, d (T v) = K (e v))
    (f : Lp H 2 μ) (g : Lp H 2 ν)
    {ω : X × Y → ℂ} (hω : AEStronglyMeasurable ω (μ.prod ν))
    {M : ℝ} (hM : 0 ≤ M) (hωB : ∀ᵐ z ∂(μ.prod ν), ‖ω z‖ ≤ M) :
    crossingKernelLp K f (e.compLp g) hω hM hωB =
      crossingKernelLp T (d.adjoint.compLp f) g hω hM hωB := by
  apply Lp.ext
  have hf := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae_eq_comp
    (d.adjoint.coeFn_compLp f)
  have hg := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae_eq_comp
    (e.coeFn_compLp g)
  filter_upwards [coe_crossingKernelLp K f (e.compLp g) hω hM hωB,
    coe_crossingKernelLp T (d.adjoint.compLp f) g hω hM hωB, hf, hg] with z h₁ h₂ h₃ h₄
  dsimp only [Function.comp_apply] at h₃ h₄
  rw [h₁, h₂, h₃, h₄, ContinuousLinearMap.adjoint_inner_left, h]

private abbrev RestHilbert := fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future
private abbrev ExitColumn := Lp RestHilbert.E 2 angularPhase

/-- The original physical Duhamel kernel has the same value when the
right column is encoded and the output decoder is moved to the left column. -/
theorem fixedTotalPhysicalMixedDuhamel_eq_weighted
    (A : CollisionData) (c : Constants) (profile : ℝ → ℝ)
    (hprofile : ContinuousOn profile (Ioi 0)) (P : futureCone)
    (G : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property))
    (T : ℝ → Op RestHilbert) (g : ℝ → ExitColumn) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hT : ∀ t v, fixedTotalWeightDecode β hβ (T t v) =
      (fixedTotalRestGroup P P.property G).U t (fixedTotalWeightDecode α hα v))
    (hg : ∀ t, (fixedTotalWeightDecode α hα).compLp (g t) =
      fixedTotalDressedPhysicalMixedColumn A c profile hprofile P t)
    {ω : AngularIndex × AngularIndex → ℂ}
    (hω : AEStronglyMeasurable ω (angularPhase.prod angularPhase))
    {M : ℝ} (hM : 0 ≤ M) (hωB : ∀ᵐ z ∂(angularPhase.prod angularPhase), ‖ω z‖ ≤ M) :
    fixedTotalPhysicalMixedDuhamel A c profile hprofile P G hω hM hωB =
      mixedRestDuhamelKernel (fun s => T (s.2-s.1))
        (fun s => (fixedTotalWeightDecode β hβ).adjoint.compLp
          (fixedTotalDressedPhysicalMixedColumn A c profile hprofile P (s.2-1)))
        (fun s => g s.1) hω hM hωB := by
  unfold fixedTotalPhysicalMixedDuhamel mixedRestDuhamelKernel
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun s => by
    dsimp only
    rw [← hg s.1]
    exact crossingKernelLp_decode _ _ _ _ (hT (s.2-s.1)) _ _ hω hM hωB

/-- At any order at which the measured integrand has a dominated
next derivative, the time integral has that derivative on the same
simplex and product of angular measures. -/
theorem hasDerivAt_fixedTotalPhysicalMixedDuhamel_of_integrand
    (A : CollisionData) (c : Constants) (profile : ℝ → ℝ)
    (hprofile : ContinuousOn profile (Ioi 0)) (P : ℝ → futureCone)
    (G : ∀ x, BoundedInteraction.Group (fixedTotalOccupationSumHilbert (P x) (P x).property))
    {ω : AngularIndex × AngularIndex → ℂ}
    (hω : AEStronglyMeasurable ω (angularPhase.prod angularPhase))
    {M : ℝ} (hM : 0 ≤ M) (hωB : ∀ᵐ z ∂(angularPhase.prod angularPhase), ‖ω z‖ ≤ M)
    (x : ℝ) {S : Set ℝ} (hS : S ∈ 𝓝 x)
    (J : ℝ → ℝ × ℝ → Lp ℂ 2 (angularPhase.prod angularPhase))
    (bound : ℝ × ℝ → ℝ) (hbound : Integrable bound mixedDuhamelMeasure) :
    let Φ (y : ℝ) (s : ℝ × ℝ) :=
      crossingKernelLp (fixedTotalCrossingMiddle (P y) (P y).property (G y) s)
        (fixedTotalDressedPhysicalMixedColumn A c profile hprofile (P y) (s.2-1))
        (fixedTotalDressedPhysicalMixedColumn A c profile hprofile (P y) s.1) hω hM hωB
    (∀ᶠ y in 𝓝 x, AEStronglyMeasurable (Φ y) mixedDuhamelMeasure) →
    Integrable (Φ x) mixedDuhamelMeasure →
    AEStronglyMeasurable (J x) mixedDuhamelMeasure →
    (∀ᵐ s ∂mixedDuhamelMeasure, ∀ y ∈ S, ‖J y s‖ ≤ bound s) →
    (∀ᵐ s ∂mixedDuhamelMeasure, ∀ y ∈ S, HasDerivAt (fun y => Φ y s) (J y s) y) →
    HasDerivAt
      (fun y => fixedTotalPhysicalMixedDuhamel A c profile hprofile (P y) (G y) hω hM hωB)
      (-(∫ s, J x s ∂mixedDuhamelMeasure)) x := by
  intro Φ hΦm hΦi hJm hJb hJ
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hS hΦm hΦi hJm hJb hbound hJ).2.neg

end QG.Scalar.Scattering
