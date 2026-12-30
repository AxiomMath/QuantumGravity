import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingTensorAngularTail
import QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalExterior

/-! Weighted Lebesgue bounds for the centered scalar Fourier residual.
The unnormalized scalar envelope contributes exactly the cube volume. -/

noncomputable section

open MeasureTheory
open scoped SchwartzMap ContDiff InnerProductSpace

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel
open private grazingComplexFourier_apply from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSchwartzFourier
open private faceFlatComplexFourier_apply from QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality
open private phase_norm phase_circle from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredEnvelope
open private carrierPhase_add from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensorBank
open private fourierFactor from QG.Boson.Labels.Fourier
open private exteriorDensity exteriorDensity_sq_integrable exteriorDensity_sq_shift_integrable
  exteriorDensity_sq_integral from QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalExterior

set_option autoImplicit false
set_option maxHeartbeats 1800000

local notation "Schwartz" => 𝓢(Space3, ℂ)

private theorem grazingComplexFourier_eq_faceFlat (f : Schwartz) (k : Space3) :
    grazingComplexFourier f k = faceFlatComplexFourier f k := by
  rw [grazingComplexFourier_apply]
  rfl

private theorem grazingComplexFourier_profile (f e : Schwartz) (z ξ : Space3) {d : ℝ}
    (hd : 0 < d) (a : ℂ)
    (profile : ∀ y, f (z + d • y) = a * grazingCarrierPhase ξ (z + d • y) * e y)
    (k : Space3) :
    grazingComplexFourier f k =
      (d^3 : ℝ) • (a * grazingCarrierPhase (ξ - k) z *
        faceFlatComplexFourier e (d • (k - ξ))) := by
  rw [grazingComplexFourier_eq_faceFlat, faceFlatComplexFourier_apply, faceFlatComplexFourier_apply]
  have hNeg (v x : Space3) : Complex.exp (-Complex.I * ⟪v,x⟫_ℝ) = grazingCarrierPhase (-v) x := by
    rw [grazingCarrierPhase, inner_neg_left, Complex.ofReal_neg, mul_neg, neg_mul]
  simp_rw [hNeg]
  let G (y : Space3) : ℂ := grazingCarrierPhase (-k) y * f y
  let P (y : Space3) : ℂ := grazingCarrierPhase (-(d • (k-ξ))) y * e y
  have hArg (y : Space3) :
      grazingCarrierPhase (ξ - k) (d • y) = grazingCarrierPhase (-(d • (k - ξ))) y := by
    unfold grazingCarrierPhase
    congr 2
    rw [inner_smul_right, inner_neg_left, real_inner_smul_left, inner_sub_left, inner_sub_left]
    push_cast
    ring
  have hProfile (y : Space3) : G (z + d • y) = (a * grazingCarrierPhase (ξ - k) z) * P y := by
    dsimp only [G]
    rw [profile]
    calc
      _ = a * (grazingCarrierPhase (-k) (z + d • y) *
          grazingCarrierPhase ξ (z + d • y)) * e y := by ring
      _ = _ := by rw [phase_circle, carrierPhase_add, hArg]; dsimp only [P]; ring
  have hJac : (∫ y, G y) = (d^3 : ℝ) • ∫ y, G (z + d • y) := by
    have hScale := Measure.integral_comp_smul_of_nonneg (volume : Measure Space3)
      (fun y : Space3 => G (y + z)) d (hR := hd.le)
    rw [finrank_euclideanSpace_fin, integral_add_right_eq_self] at hScale
    simp_rw [add_comm _ z] at hScale
    rw [hScale, smul_smul, mul_inv_cancel₀ (pow_ne_zero 3 hd.ne'), one_smul]
  change (fourierFactor : ℂ) * (∫ y, G y) =
    (d^3 : ℝ) • (a * grazingCarrierPhase (ξ-k) z * ((fourierFactor : ℂ) * ∫ y, P y))
  rw [hJac]
  simp_rw [hProfile, integral_const_mul, Complex.real_smul]
  ring

private theorem shifted_fourier_decay (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q)
    {V : ℝ} (hV : 0 ≤ V) (j : ℕ) :
    ∃ C ≥ 0, ∀ {d K : ℝ}, 0 < d → 0 < K → 1 ≤ K*d →
      ∀ (e : Schwartz) (ξ : Space3), ‖ξ‖ ≤ V*K →
      (∀ q, schwartzSeminormFamily ℝ Space3 ℂ q e ≤ S q) →
      ∀ k : Space3, (1 + ‖k‖ / K)^j * ‖faceFlatComplexFourier e (d • (k-ξ))‖ ≤
        C * exteriorDensity (d • (k-ξ)) := by
  obtain ⟨B, hB, bound⟩ := grazingEnvelope_fourier_decay S hS (j+2)
  refine ⟨(V+2)^j * B, by positivity, ?_⟩
  intro d K hd hK hKd e ξ hξ he k
  let u := d • (k-ξ)
  let t := 1 + ‖u‖
  have hNorm : ‖k‖ ≤ ‖k-ξ‖ + V*K := by
    have h := norm_add_le (k-ξ) ξ
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add_right hξ _)
  have hFraction : ‖k‖ / K ≤ ‖u‖ + V := by
    apply (div_le_iff₀ hK).2
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg hd.le]
    nlinarith only [hNorm, mul_le_mul_of_nonneg_right hKd (norm_nonneg (k-ξ))]
  have hWeight : 1 + ‖k‖ / K ≤ (V+2) * t := by
    dsimp only [t]
    nlinarith only [hFraction, hV, norm_nonneg u, mul_nonneg hV (norm_nonneg u)]
  have hD : 1 + ‖u‖^2 ≤ t^2 := by dsimp only [t]; nlinarith [norm_nonneg u]
  have hBound := bound (d := 1) zero_lt_one e (by simpa only [div_one] using he) u
  rw [div_one] at hBound
  change _ ≤ (V+2)^j * B * (1+‖u‖^2)⁻¹
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < 1+‖u‖^2)).2
  calc
    _ ≤ (((V+2)*t)^j * ‖faceFlatComplexFourier e u‖) * t^2 := by gcongr
    _ = (V+2)^j * (t^(j+2) * ‖faceFlatComplexFourier e u‖) := by rw [mul_pow, pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hBound (by positivity)

theorem grazingAngularFourier_weighted_of_profiles
    (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q) {V : ℝ} (hV : 0 ≤ V) (j : ℕ) :
    ∃ B ≥ 0, ∀ {d K : ℝ}, 0 < d → 0 < K → 1 ≤ K*d →
      ∀ (fPlus fMinus ePlus eMinus : Schwartz) (z ξ : Space3) (aPlus aMinus : ℂ),
      ‖ξ‖ ≤ V*K →
      (∀ q, schwartzSeminormFamily ℝ Space3 ℂ q ePlus ≤ S q) →
      (∀ q, schwartzSeminormFamily ℝ Space3 ℂ q eMinus ≤ S q) →
      (∀ y, fPlus (z + d • y) = aPlus * grazingCarrierPhase ξ (z + d • y) * ePlus y) →
      (∀ y, fMinus (z + d • y) = aMinus * grazingCarrierPhase (-ξ) (z + d • y) * eMinus y) →
      let G := fun k : Space3 => ((1 + ‖k‖ / K)^j * ‖grazingComplexFourier (fPlus + fMinus) k‖)^2
      Integrable G ∧ ∫ k, G k ≤ B * d^3 * (‖aPlus‖^2 + ‖aMinus‖^2) := by
  obtain ⟨C, hC, dec⟩ := shifted_fourier_decay S hS hV j
  let L := ∫ k, exteriorDensity k^2
  have hL : 0 ≤ L := integral_nonneg fun _ => sq_nonneg _
  refine ⟨2*C^2*L, by positivity, ?_⟩
  intro d K hd hK hKd fPlus fMinus ePlus eMinus z ξ aPlus aMinus hξ hp hm hfp hfm G
  let pp := fun k : Space3 => (d^3 * C * ‖aPlus‖)^2 * exteriorDensity (d • (k-ξ))^2
  let pm := fun k : Space3 => (d^3 * C * ‖aMinus‖)^2 * exteriorDensity (d • (k - -ξ))^2
  have hiP : Integrable pp := (exteriorDensity_sq_shift_integrable ξ hd).const_mul _
  have hiM : Integrable pm := (exteriorDensity_sq_shift_integrable (-ξ) hd).const_mul _
  have hi : Integrable (fun k => 2 * (pp k + pm k)) := (hiP.add hiM).const_mul _
  have hOne (f e : Schwartz) (a : ℂ) (ν k : Space3) (hν : ‖ν‖ ≤ V*K)
      (he : ∀ q, schwartzSeminormFamily ℝ Space3 ℂ q e ≤ S q)
      (hf : ∀ y, f (z+d • y) = a * grazingCarrierPhase ν (z+d • y) * e y) :
      (1+‖k‖/K)^j * ‖grazingComplexFourier f k‖ ≤
        (d^3*C*‖a‖) * exteriorDensity (d • (k-ν)) := by
    rw [grazingComplexFourier_profile f e z ν hd a hf, norm_smul, norm_mul, norm_mul,
      phase_norm, mul_one, Real.norm_of_nonneg (by positivity : 0 ≤ d^3)]
    have h := mul_le_mul_of_nonneg_left (dec hd hK hKd e ν hν he k)
      (show 0 ≤ d^3 * ‖a‖ by positivity)
    convert h using 1 <;> ring
  have hPoint (k : Space3) : G k ≤ 2 * (pp k + pm k) := by
    let p := (d^3*C*‖aPlus‖) * exteriorDensity (d • (k-ξ))
    let m := (d^3*C*‖aMinus‖) * exteriorDensity (d • (k - -ξ))
    have hW : 0 ≤ (1 + ‖k‖ / K)^j := by positivity
    have he : (1 + ‖k‖ / K)^j * ‖grazingComplexFourier (fPlus + fMinus) k‖ ≤ p+m := by
      rw [map_add, add_apply]
      calc
        _ ≤ (1 + ‖k‖ / K)^j *
            (‖grazingComplexFourier fPlus k‖ + ‖grazingComplexFourier fMinus k‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hW
        _ ≤ _ := by
          rw [mul_add]
          exact add_le_add (hOne fPlus ePlus aPlus ξ k hξ hp hfp)
            (hOne fMinus eMinus aMinus (-ξ) k (by rwa [norm_neg]) hm hfm)
    change ((1 + ‖k‖ / K)^j * ‖grazingComplexFourier (fPlus + fMinus) k‖)^2 ≤ _
    refine (pow_le_pow_left₀ (by positivity) he 2).trans ?_
    have hep : p^2 = pp k := mul_pow _ _ _
    have hem : m^2 = pm k := mul_pow _ _ _
    rw [← hep, ← hem]
    nlinarith only [sq_nonneg (p-m)]
  have hG : Integrable G := hi.mono' (by
    exact Continuous.aestronglyMeasurable (by dsimp only [G]; fun_prop))
    (ae_of_all _ fun k => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hPoint k)
  refine ⟨hG, (integral_mono hG hi hPoint).trans_eq ?_⟩
  rw [integral_const_mul, integral_add hiP hiM]
  simp only [pp, pm, integral_const_mul, exteriorDensity_sq_integral _ hd, L]
  field_simp

end QG.Scalar.Laboratory.NativePilotAdmission
