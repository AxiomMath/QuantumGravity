import QG.Scalar.Dynamics.Einstein.Opening.OpeningAnnulus

/-! `sp:II:dy:annular`. The logarithmic occupation sees every leg in a retained shell, at
the actual meeting radius. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering Radiation
open private window_weight_pair energy_annuli_density_norm from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private newtonChargeWeight_abs_le_cap from QG.Scalar.Fields.Newton.Profiles.NewtonChargeScaling

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {c : Constants} {N : ℕ} (w : SplittingWindows N c) (i : ℕ) {L B : ℝ}

private theorem opening_charge_integral (hL : 0 < L)
    (hB : c.length * (6 / idealColourCutRadius w i) ≤ (Real.sqrt B)⁻¹)
    {f : Amp} (hf : Amplitude f) :
    let R := idealColourCutRadius w i
    let u := wickVertexDyadicStageLength (w.J i)
    let m := min c.length 1 * L / (24*R*u)
    (m * normAmp ((openingAnnulus w i L).indicator f))^2 ≤ newtonProfileCentre c L B (1/R) f := by
  intro R u m
  let I := openingAnnulus w i L
  let g := I.indicator f
  let W := newtonChargeWeight c L B (1/R)
  have hg : Amplitude g := amplitude_indicator hf (openingAnnulus_measurable w i L)
  have hR : 0 < R := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hu : 1 ≤ u := (idealColourCut_stage w i).1
  have hc : 0 ≤ c.length := Real.sqrt_nonneg _
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hw (k : Space3) : 0 ≤ W k := by unfold W newtonChargeWeight; split <;> positivity
  have hLeg (k : Space3) (hk : k ∈ I) : m^2 ≤ W k := by
    obtain ⟨h₁,h₂⟩ := openingAnnulus_bounds w i hL hk
    have hTop : frequency c k ≤ L * (Real.sqrt B)⁻¹ := calc
      _ ≤ c.length * (6*L/R) := mul_le_mul_of_nonneg_left h₂ hc
      _ = L * (c.length * (6/R)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hB hL.le
    have hFreq : m ≤ frequency c k := by
      unfold m
      rw [mul_div_assoc]
      exact mul_le_mul (min_le_left ..) h₁ (by positivity) hc
    have hCap : m ≤ L*(1/R) := calc
      _ ≤ 1 * L / (24*R*u) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right ..) hL.le)
          (by positivity)
      _ ≤ L / R := by
        rw [one_mul]
        exact div_le_div_of_nonneg_left hL.le hR
          ((show R ≤ 24*R by linarith only [hR]).trans (le_mul_of_one_le_right (by positivity) hu))
      _ = _ := by ring
    rw [show W k = min (frequency c k ^ 2) ((L*(1/R))^2) from ite_eq_left hTop]
    exact le_min (pow_le_pow_left₀ hm hFreq 2) (pow_le_pow_left₀ hm hCap 2)
  have hSq (k : Space3) : 0 ≤ ScalarModel.sq f k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hInt : Integrable (ScalarModel.sq f) volume := integrable_finsetSum _ fun j _ => sqInt (hf.1 j)
  have hIntG : Integrable (ScalarModel.sq g) volume := integrable_finsetSum _ fun j _ => sqInt (hg.1 j)
  have hIntW : Integrable (fun k => W k * ScalarModel.sq f k) volume := by
    refine (hInt.const_mul ((L*(1/R))^2)).mono_nonneg
      ((newtonChargeWeight_measurable c L B (1/R)).aestronglyMeasurable.mul
        hInt.aestronglyMeasurable) (.of_forall fun k => mul_nonneg (hw k) (hSq k)) ?_
    exact .of_forall fun k => mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (newtonChargeWeight_abs_le_cap c L B (1/R) k)) (hSq k)
  change (m * normAmp g)^2 ≤ _
  rw [newtonProfileCentre, window_weight_pair, mul_pow, ← energy_annuli_density_norm _ hg,
    ← integral_const_mul]
  refine integral_mono (hIntG.const_mul _) hIntW fun k => ?_
  by_cases hk : k ∈ I
  · have he : ScalarModel.sq g k = ScalarModel.sq f k := by simp only [g, ScalarModel.sq, indicator_of_mem hk]
    rw [he]
    exact mul_le_mul_of_nonneg_right (hLeg k hk) (hSq k)
  · have he : ScalarModel.sq g k = 0 := by simp [g, ScalarModel.sq, hk]
    rw [he,mul_zero]
    exact mul_nonneg (hw k) (hSq k)

/-- No lower bound on the whole incident energy is used. -/
theorem opening_local_charge (hL : 0 < L)
    (hB : c.length * (6 / idealColourCutRadius w i) ≤ (Real.sqrt B)⁻¹)
    {f : Amp} (hf : Amplitude f) :
    let R := idealColourCutRadius w i
    let u := wickVertexDyadicStageLength (w.J i)
    (openingLoad w i L f)^2 ≤ (24 / min c.length 1 * u)^2 * newtonProfileCentre c L B (1/R) f := by
  intro R u
  have hR : 0 < R := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hu : 0 < u := zero_lt_one.trans_le (idealColourCut_stage w i).1
  have hc : 0 < min c.length 1 :=
    lt_min (Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)) zero_lt_one
  have he : openingLoad w i L f = (24 / min c.length 1 * u) *
      (min c.length 1 * L / (24*R*u) * normAmp ((openingAnnulus w i L).indicator f)) := by
    unfold openingLoad
    rw [(opening_local_center w i hL hf).1]
    change L * _ / R = _
    field_simp
  rw [he,mul_pow]
  exact mul_le_mul_of_nonneg_left (opening_charge_integral w i hL hB hf) (sq_nonneg _)

end QG.Scalar.Dynamics.Einstein
