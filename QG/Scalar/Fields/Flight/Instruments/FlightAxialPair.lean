import QG.Boson.AmpSpace
import QG.Scalar.Fields.Flight.Instruments.FlightAxialBorel
import QG.Scalar.Fields.Flight.Instruments.FlightAxialFixed

/-! A spherically calibrated character pairs trivially with every pure tensor test. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Binding
open private rotate_pair rotate_amplitude rotate_ae from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow

set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem flight_axial_ae {a : Amp} (ha : Amplitude a)
    (h : ∀ (R : VacancyRotation) f, Amplitude f →
      pairAmp a (QG.Scalar.Laboratory.facePastRotateAmp R.val f) = pairAmp a f)
    (R : VacancyRotation) : QG.Scalar.Laboratory.facePastRotateAmp R.val a =ᵐ[volume] a := by
  have hr := rotate_amplitude R.val ha
  have hd : ampLp a = ampLp (QG.Scalar.Laboratory.facePastRotateAmp R.val a) := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply (sq_eq_sq₀ (norm_nonneg _) le_rfl).mp
    rw [norm_sub_sq (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),
      ampLp_inner ha ha,ampLp_inner ha hr,ampLp_inner hr hr,rotate_pair,h R a ha]
    ring
  have he := frameRep_ampLp ha
  rw [hd] at he
  exact (frameRep_ampLp hr).symm.trans he

/-- The fitted centre has no transverse-traceless part, even for an
arbitrary a.e. representative of the amplitude. -/
theorem flight_axial_pair {a : Amp} (ha : Amplitude a)
    (h : ∀ (R : VacancyRotation) f, Amplitude f →
      pairAmp a (QG.Scalar.Laboratory.facePastRotateAmp R.val f) = pairAmp a f)
    {f : Amp} (hf : ∀ᵐ k ∂volume, f k sc = 0) : pairAmp a f = 0 := by
  have hm : AEStronglyMeasurable a volume := (MemLp.of_eval ha.1).aestronglyMeasurable
  have he := hm.ae_eq_mk
  have hFixed := flight_axial_borel hm.measurable_mk (fun R =>
    (rotate_ae R.val he).symm.trans ((flight_axial_ae ha h R).trans he))
  apply integral_eq_zero_of_ae
  filter_upwards [hFixed,he,ha.2,hf,Measure.ae_ne (volume : Measure Space3) 0]
    with k hk heq hs hsc hne
  rw [← heq] at hk
  have ht := flight_axial_fixed hne hs hk
  apply Finset.sum_eq_zero
  rintro (⟨i,j⟩ | ⟨⟩) _
  · change conj (a k (tt i j)) * _ = 0
    rw [ht, map_zero, zero_mul]
  · change _ * f k sc = 0
    rw [hsc,mul_zero]

end QG.Scalar.Fields
