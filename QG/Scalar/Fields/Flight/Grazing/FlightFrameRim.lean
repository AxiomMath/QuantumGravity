import QG.Scalar.Fields.Flight.Columns.FlightFrameWeighted
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingFourier

noncomputable section

open Filter MeasureTheory Set
open scoped SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory Boson QG.Scalar.Geometry

set_option autoImplicit false

open private normAmp_componentwise from QG.Scalar.Geometry.Radial.Mesh.RadialMeshPhysicalNorm
open private lpNorm_two_sq_complex from QG.Scalar.Geometry.Radial.Mesh.RadialPlacedOverlap

theorem flight_frame_rim {b : ℝ} (hb : 0 ≤ b)
    {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E) {U : Set Space3} (hU : MeasurableSet U)
    (f : Component → 𝓢(Space3, ℂ))
    (hf : ∀ a, let F := faceFlatComplexFourier (f a)
      (∫ k, (((1+b*‖k‖)^8)⁻¹ * ‖F k‖)^2) ≤ D^2 ∧ (∫ k in U, ‖F k‖^2) ≤ E^2)
    {z : Amp} (hz : Amplitude z) (he : ∀ᵐ k ∂volume,
      z k = radialMeshFibreProjection k (fun a => faceFlatComplexFourier (f a) k)) :
    let C := Real.sqrt (Fintype.card Component)
    normAmp (weightedAmp z (fun k => ((1+b*‖k‖)^8)⁻¹)) ≤ C*D ∧
      ∀ a, (∫ k in U, ‖z k a‖^2) ≤ (C*E)^2 := by

  intro C
  let F (a : Component) := faceFlatComplexFourier (f a)
  have hProject (w : Space3 → ℝ) (hw : Measurable w) (hwBound : ∀ k, w k ∈ Icc 0 1)
      {ε : ℝ} (hε : 0 ≤ ε) (hNorm : ∀ a, (∫ k, ‖w k • F a k‖^2) ≤ ε^2) :
      Amplitude (weightedAmp z w) ∧ normAmp (weightedAmp z w) ≤ C * ε := by
    have hInput (a : Component) :
        MemLp (fun k => w k • (F a k - (0 : Amp) k a)) 2 volume ∧
        (∫ k, ‖w k • (F a k - (0 : Amp) k a)‖^2) ≤ ε^2 := by
      simp only [Pi.zero_apply, sub_zero]
      refine ⟨((F a).memLp 2 volume).mono
        (hw.aestronglyMeasurable.smul (F a).continuous.aestronglyMeasurable)
        (.of_forall fun k => ?_), hNorm a⟩
      rw [norm_smul, Real.norm_of_nonneg (hwBound k).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hwBound k).2
    simpa only [sub_zero, C] using
      flight_frame_weighted (f := fun k a => F a k) hz zero_amplitude he hw hε hInput

  let w (k : Space3) := ((1+b*‖k‖)^8)⁻¹
  have hw : Measurable w := by dsimp only [w]; fun_prop
  have hwBound (k : Space3) : w k ∈ Icc 0 1 := by
    have hbase : 1 ≤ 1 + b * ‖k‖ := le_add_of_nonneg_right (mul_nonneg hb (norm_nonneg _))
    have hpow : 1 ≤ (1 + b * ‖k‖)^8 := one_le_pow₀ hbase
    exact ⟨inv_nonneg.mpr (zero_le_one.trans hpow), inv_le_one_of_one_le₀ hpow⟩
  refine ⟨(hProject w hw hwBound hD (fun a => ?_)).2, ?_⟩
  · simpa only [norm_smul, fun k => Real.norm_of_nonneg (hwBound k).1] using (hf a).1
  · let v : Space3 → ℝ := U.indicator (fun _ => 1)
    have hv : Measurable v := measurable_const.indicator hU
    have hvBound (k : Space3) : v k ∈ Icc 0 1 := by
      by_cases hk : k ∈ U <;> simp [v, hk]
    have hIndicator (A : Space3 → ℂ) (k : Space3) :
        ‖v k • A k‖^2 = U.indicator (fun x => ‖A x‖^2) k := by
      by_cases hk : k ∈ U <;> simp [v, hk]
    have hInput (a : Component) : (∫ k, ‖v k • F a k‖^2) ≤ E^2 := by
      simp_rw [hIndicator (F a), integral_indicator hU]
      exact (hf a).2
    obtain ⟨hAmp, hNorm⟩ := hProject v hv hvBound hE hInput
    have hSq : normAmp (weightedAmp z v)^2 ≤ (C * E)^2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hNorm 2
    rw [normAmp_componentwise hAmp.1] at hSq
    intro a
    calc
      _ = lpNorm (fun k => weightedAmp z v k a) 2 volume ^ 2 := by
        rw [lpNorm_two_sq_complex (hAmp.1 a).aestronglyMeasurable]
        change (∫ k in U, ‖z k a‖^2) = ∫ k, ‖v k • z k a‖^2
        simp_rw [hIndicator (fun k => z k a), integral_indicator hU]
      _ ≤ ∑ c, lpNorm (fun k => weightedAmp z v k c) 2 volume ^ 2 :=
        Finset.single_le_sum (fun c _ => sq_nonneg (lpNorm (fun k => weightedAmp z v k c) 2 volume))
          (Finset.mem_univ a)
      _ ≤ _ := hSq

end QG.Scalar.Fields
