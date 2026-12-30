import QG.Scalar.Dynamics.Radiation.SoftModes.PulseRegionPrice
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

/-! Uniform Taylor parameters on the bounded-count region, including
zero strength. The same constants apply to every signed subinterval. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private amplitude_of_ae_eq normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

theorem pulse_subpower_small {F : ℝ → ℝ} (h : subpower atTop id F 0)
    {D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ L : ℝ in atTop, ∀ {b : ℝ}, L*b^2 ≤ D → |F L| * |b| ≤ L^(-1/4:ℝ) := by
  have hF := radialSubpower_mul h (radialSubpower_const (Real.sqrt D))
  filter_upwards [eventually_ge_atTop (1:ℝ), hF (1/4) (by norm_num)] with L hL hF
  intro b hb
  have hL₀ := zero_lt_one.trans_le hL
  have hRoot : Real.sqrt L * |b| ≤ Real.sqrt D := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rwa [mul_pow,Real.sq_sqrt hL₀.le,sq_abs,Real.sq_sqrt hD]
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hL₀)
  rw [mul_assoc, mul_comm |b|]
  refine (mul_le_mul_of_nonneg_left hRoot (abs_nonneg _)).trans ?_
  simp only [id_eq,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),zero_add] at hF
  rw [Real.sqrt_eq_rpow L, ← Real.rpow_add hL₀, show (-1/4:ℝ) + 1/2 = 1/4 by norm_num]
  exact hF

theorem pulse_subpower_bounded {F : ℝ → ℝ} (h : subpower atTop id F 0)
    {D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ L : ℝ in atTop, ∀ {b : ℝ}, L*b^2 ≤ D → |F L| * |b| ≤ 1 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),pulse_subpower_small h hD] with L hL hF
  exact fun {_} hb => (hF hb).trans (Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num))

theorem pulseRegion_size_mono {L : ℝ} (hL : 1 ≤ L) {q p : ℕ} (h : q ≤ p)
    (hSize : 6*pulseWidth L^p ≤ L) : 6*pulseWidth L^q ≤ L :=
  le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (pulseWidth_one hL) h)
    (by norm_num)) hSize

private theorem pulseRegion_label {L : ℝ} (hL : 2 ≤ L) {q : ℕ}
    (hSize : 6*pulseWidth L^q ≤ L) (k : Space3) (hk : k ∈ pulseRegion L q) :
    |labelWeight 1 k| ≤ 4 * L^2 := by
  have hl : 1 ≤ L := by linarith
  have hw := pulseWidth_one hl
  have hL₀ := zero_lt_one.trans_le hl
  have hW : pulseWidth L^q ≤ L := by linarith [one_le_pow₀ (n:=q) hw]
  have h₁ : ‖k‖ ≤ 1 := hk.2.trans ((div_le_one hL₀).mpr hW)
  have hp : 0 < ‖k‖ := lt_of_lt_of_le (by positivity) hk.1
  have h₂ : ‖k‖ ^ (-3/4:ℝ) ≤ L^2 := calc
    _ ≤ ‖k‖ ^ (-(1:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hp h₁ (by norm_num)
    _ = ‖k‖⁻¹ := by rw [Real.rpow_neg_one]
    _ ≤ L*pulseWidth L^q := by
      rw [inv_le_comm₀ hp (by positivity)]
      simpa only [one_div] using hk.1
    _ ≤ L^2 := by rw [pow_two]; gcongr
  unfold labelWeight
  rw [abs_of_nonneg (by positivity),pow_one]
  calc
    _ ≤ 2 * (2*L^2) := mul_le_mul (by linarith) (by linarith [one_le_pow₀ (n:=2) hl])
      (by positivity) (by norm_num)
    _ = _ := by ring

theorem pulseRegion_label_weight {L : ℝ} (hL : 2 ≤ L) {q : ℕ}
    (hSize : 6*pulseWidth L^q ≤ L) {X : Amp} (hX : Amplitude X)
    (hs : ∀ᵐ k ∂volume, k ∉ pulseRegion L q → X k = 0) :
    Amplitude (weightAmp (labelWeight 1) X) ∧
      normAmp (weightAmp (labelWeight 1) X) ≤ 4*L^2*normAmp X := by
  obtain ⟨ha,hn⟩ := pulse_weight_indicator hX (pulseRegion_measurable L q)
    (LabelBounds.measurable_labelWeight 1) (by positivity : 0 ≤ 4*L^2)
    (pulseRegion_label hL hSize)
  have he : weightAmp (labelWeight 1) ((pulseRegion L q).indicator X) =ᵐ[volume]
      weightAmp (labelWeight 1) X := by
    filter_upwards [hs] with k hk
    by_cases h : k ∈ pulseRegion L q <;> simp [weightAmp,h]
    rw [hk h, smul_zero]
  exact ⟨amplitude_of_ae_eq ha he,(normAmp_ae_eq he).symm.trans_le hn⟩

end QG.Scalar.Dynamics.Radiation
