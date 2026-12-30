import QG.Scalar.Fields.Newton.Angular.HighConeAngle
import QG.Scalar.Fields.Newton.Angular.HighConeVector
import QG.Scalar.Fields.Operators.Infrared

/-! A small commutator controls the increase of the physical cone defect. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open private pointMul_apply_bound raw_amp_of_X_two from QG.Scalar.Fields.Operators.Infrared

set_option autoImplicit false

/-- The angular multiplier preserves the order-two weighted amplitude domain. -/
theorem high_cone_angle_X {ν : Space3} (hν : ‖ν‖ = 1) {f : Amp} (hf : X 2 f) :
    X 2 (weightAmp (highConeAngle ν) f) := by
  change Amplitude (xWeight 2 (weightAmp (highConeAngle ν) f))
  have hcomm : xWeight 2 (weightAmp (highConeAngle ν) f) =
      weightAmp (highConeAngle ν) (xWeight 2 f) := by
    funext k
    exact smul_comm (bracket k ^ 2) (highConeAngle ν k : ℂ) (f k)
  rw [hcomm]
  exact high_cone_angle_valid hν hf

private theorem high_cone_angle_norm_le {ν : Space3} (hν : ‖ν‖ = 1) {f : Amp}
    (hf : Amplitude f) : normAmp (weightAmp (highConeAngle ν) f) ≤ 2 * normAmp f :=
  (pointMul_apply_bound hf
    (Complex.continuous_ofReal.measurable.comp (high_cone_angle_measurable ν))
    (fun k => by
      change ‖(highConeAngle ν k : ℂ)‖ ≤ 2
      simpa only [Complex.norm_real, Real.norm_eq_abs] using high_cone_angle_abs_le hν k)).2

/-- Uniformly on the bounded weak ball, a small convolution majorant for the
angular commutator bounds the increase of the defect under a contraction. -/
theorem high_cone_defect (B K ε : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ η > 0, ∀ {F : Space3 → ℝ}, Measurable F → Integrable F volume →
      (∀ z, 0 ≤ F z) → (∫ z, F z) ≤ η →
      ∀ U : Amp → Amp, (∀ f, X 2 f → X 2 (U f) ∧ normAmp (U f) ≤ normAmp f) →
      ∀ f, X 2 f → normAmp f ≤ B →
      (∀ ν, ‖ν‖ = 1 → ∀ᵐ p ∂(volume : Measure Space3), ∀ i : Component,
        ‖(weightAmp (highConeAngle ν) (U f) - U (weightAmp (highConeAngle ν) f)) p i‖ ≤
          K * ∫ k, F (k - p) * Real.sqrt (ScalarModel.sq f k)) →
      trialOrderedPhysicalDefect (U f) ≤ trialOrderedPhysicalDefect f + ε := by
  let N : ℝ := Fintype.card Component
  let T := 4 * B ^ 2 * N * K
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hden : 0 < 1 + T := by linarith
  let η := ε / (1 + T)
  have hη : 0 < η := div_pos hε hden
  refine ⟨η, hη, ?_⟩
  intro F hF hFi hF₀ hmass U hU f hf hbf h
  have hfAmp := raw_amp_of_X_two hf
  obtain ⟨ν, hν, hmin⟩ := high_cone_angle_attains_defect hfAmp
  let m := weightAmp (highConeAngle ν)
  have hUfAmp := raw_amp_of_X_two (hU f hf).1
  have hmUf : Amplitude (m (U f)) := high_cone_angle_valid hν hUfAmp
  have hmfX : X 2 (m f) := high_cone_angle_X hν hf
  have hUmf := hU (m f) hmfX
  have hUmfAmp := raw_amp_of_X_two hUmf.1
  have hdiffAmp := amplitude_sub hmUf hUmfAmp
  let E := N * (K * η) * B
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hdiff : normAmp (m (U f) - U (m f)) ≤ E := by
    apply (high_cone_vector hF hFi hF₀ hfAmp hdiffAmp hK (h ν hν)).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass hK) hN)
      hbf (Real.sqrt_nonneg _) (by positivity)
  let a := normAmp (m (U f))
  let b := normAmp (m f)
  have htriangle : a ≤ normAmp (m (U f) - U (m f)) + normAmp (U (m f)) := by
    dsimp only [a]
    rw [← ampLp_norm hmUf, ← ampLp_norm hdiffAmp, ← ampLp_norm hUmfAmp, ampLp_sub hmUf hUmfAmp]
    exact norm_le_norm_sub_add _ _
  have hab : a - b ≤ E :=
    sub_le_iff_le_add.mpr (htriangle.trans (add_le_add hdiff hUmf.2))
  have ha : a ≤ 2 * B := (high_cone_angle_norm_le hν hUfAmp).trans
    (mul_le_mul_of_nonneg_left ((hU f hf).2.trans hbf) (by norm_num))
  have hb : b ≤ 2 * B := (high_cone_angle_norm_le hν hfAmp).trans
    (mul_le_mul_of_nonneg_left hbf (by norm_num))
  have hab0 : 0 ≤ a + b := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have habB : a + b ≤ 4 * B := by linarith
  have hprice : E * (4 * B) ≤ ε := by
    calc
      _ = T * η := by dsimp only [E, T]; ring
      _ ≤ (1 + T) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
      _ = ε := by rw [mul_comm, show η = ε / (1 + T) from rfl, div_mul_cancel₀ _ hden.ne']
  have hsq : a ^ 2 ≤ b ^ 2 + ε := by
    have hs : a ^ 2 - b ^ 2 ≤ ε := by
      rw [sq_sub_sq, mul_comm (a + b) (a - b)]
      exact (mul_le_mul hab habB hab0 hE).trans hprice
    linarith
  rw [hmin]
  exact (high_cone_angle_defect_le hν hUfAmp).trans hsq

end QG.Scalar.Fields
