import QG.Scalar.Fields.Newton.Profiles.NewtonProfileSpectral
import QG.Scalar.Fields.Newton.Activation.NewtonReadingEnergy

/-! The linear energy bound and the constant region of the logarithmic profile. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition
open private window_weight_pair energy_annuli_density_norm from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
open private energy_density from QG.Scalar.Fields.Newton.Activation.NewtonReadingEnergy
open private logFactor_eventually_const from QG.Scalar.Fields.Newton.Profiles.NewtonProfileJets

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The capped occupation centre is bounded by its cap times the energy
in mass units. The bound is uniform in the small-leg window. -/
theorem newton_profile_centre_bound (c : Constants) {L t : ℝ} (hL : 0 < L)
    (B : ℝ) (ht : 0 ≤ t) {f : Amp} (hf : Amplitude f) (hE : Amplitude (toEnergy c f)) :
    0 ≤ newtonProfileCentre c L B t f ∧
      newtonProfileCentre c L B t f ≤ (L*t)*(normAmp (toEnergy c f)^2/c.mass) := by
  let w := newtonChargeWeight c L B t
  have hCap := mul_nonneg hL.le ht
  have hWeight (k : Space3) : 0 ≤ w k ∧ w k ≤ (L*t)*frequency c k := by
    have hk : 0 ≤ frequency c k :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg k)
    unfold w newtonChargeWeight
    split
    · refine ⟨le_min (sq_nonneg _) (sq_nonneg _), ?_⟩
      rcases le_total (frequency c k) (L*t) with h | h
      · exact (min_le_left _ _).trans (by
          simpa only [pow_two] using mul_le_mul_of_nonneg_right h hk)
      · exact (min_le_right _ _).trans (by
          simpa only [pow_two] using mul_le_mul_of_nonneg_left h hCap)
    · exact ⟨le_rfl, mul_nonneg hCap hk⟩
  have hFrequency (k : Space3) : c.hbar*‖k‖/c.mass = frequency c k := by
    simpa only [freeTotal_time, sumEnergy, Fin.sum_univ_one, id_eq] using
      freeTotal_div_mass c (fun _ : Fin 1 => k)
  let g (k : Space3) := (L*t)*(ScalarModel.sq (toEnergy c f) k / c.mass)
  have hSq (k : Space3) : 0 ≤ ScalarModel.sq f k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hLower (k : Space3) : 0 ≤ w k * ScalarModel.sq f k := mul_nonneg (hWeight k).1 (hSq k)
  have hUpper (k : Space3) : w k * ScalarModel.sq f k ≤ g k := by
    calc
      _ ≤ ((L*t)*frequency c k) * ScalarModel.sq f k := mul_le_mul_of_nonneg_right (hWeight k).2 (hSq k)
      _ = _ := by dsimp only [g]; rw [← hFrequency, energy_density]; ring
  have hSqInt : Integrable (ScalarModel.sq f) volume := integrable_finsetSum _ fun i _ => sqInt (hf.1 i)
  have hEnergyInt : Integrable (ScalarModel.sq (toEnergy c f)) volume :=
    integrable_finsetSum _ fun i _ => sqInt (hE.1 i)
  have hg : Integrable g volume := (hEnergyInt.div_const c.mass).const_mul (L*t)
  have hw : Integrable (fun k => w k * ScalarModel.sq f k) volume :=
    hg.mono_nonneg ((newtonChargeWeight_measurable c L B t).aestronglyMeasurable.mul
      hSqInt.aestronglyMeasurable) (.of_forall hLower) (.of_forall hUpper)
  rw [newtonProfileCentre, window_weight_pair]
  refine ⟨integral_nonneg hLower, (integral_mono hw hg hUpper).trans_eq ?_⟩
  dsimp only [g]
  rw [integral_const_mul, integral_div, energy_annuli_density_norm _ hE]

/-- On shells with radius at least `L*j^32` the logarithmic factor is
identically one in a neighbourhood of the first occupation centre.
The stage threshold is uniform on the bounded energy ball. -/
theorem newton_profile_log_plateau {c : Constants} {δ a A : ℝ}
    (hδ : 0 < δ) (ha : 0 < a) (hA : 0 < A) :
    ∀ᶠ j : ℝ in atTop, ∀ L ≥ (1:ℝ), ∀ B ≥ (0:ℝ), ∀ s ≥ L*j^32,
      ∀ {f : Amp}, Amplitude f → Amplitude (toEnergy c f) →
        normAmp (toEnergy c f)^2 ≤ A →
        newtonColourLogFactor δ a j =ᶠ[𝓝 (newtonProfileCentre c L B (1/s) f)] fun _ => (1:ℝ) := by
  have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  filter_upwards [eventually_ge_atTop (2:ℝ), eventually_gt_atTop (a*(A/c.mass)/δ^2)]
    with j hj hThreshold L hL B _ s hs f hf hE hEnergy
  have hj₁ : 1 < j := (by norm_num : (1:ℝ) < 2).trans_le hj
  have hj₀ := zero_lt_one.trans hj₁
  have hL₀ := zero_lt_one.trans_le hL
  have hs₀ := (mul_pos hL₀ (pow_pos hj₀ 32)).trans_le hs
  have hScale : L*(1/s) ≤ (j^32)⁻¹ := by
    rw [mul_one_div, ← one_div (j^32), div_le_div_iff₀ hs₀ (pow_pos hj₀ 32), one_mul]
    exact hs
  have hGap := (div_lt_iff₀ (pow_pos hδ 2)).mp
    (hThreshold.trans_le (le_self_pow₀ hj₁.le (by decide : (31:ℕ) ≠ 0)))
  have hStrict : (j^32)⁻¹*(A/c.mass) < δ^2/(a*j) := by
    rw [inv_mul_eq_div, div_lt_div_iff₀ (pow_pos hj₀ 32) (mul_pos ha hj₀)]
    calc
      _ = (a*(A/c.mass))*j := by ring
      _ < (j^31*δ^2)*j := mul_lt_mul_of_pos_right hGap hj₀
      _ = δ^2*j^32 := by rw [show (32:ℕ) = 31+1 from rfl, pow_succ]; ring
  have hCentre := newton_profile_centre_bound c hL₀ B (one_div_nonneg.mpr hs₀.le) hf hE
  apply logFactor_eventually_const hδ ha hj₁
  rw [abs_of_nonneg hCentre.1]
  calc
    _ ≤ (L*(1/s))*(normAmp (toEnergy c f)^2/c.mass) := hCentre.2
    _ ≤ (L*(1/s))*(A/c.mass) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hEnergy hMass.le) (mul_nonneg hL₀.le (one_div_nonneg.mpr hs₀.le))
    _ ≤ (j^32)⁻¹*(A/c.mass) := mul_le_mul_of_nonneg_right hScale (div_nonneg hA.le hMass.le)
    _ < _ := hStrict

end QG.Scalar.Fields
