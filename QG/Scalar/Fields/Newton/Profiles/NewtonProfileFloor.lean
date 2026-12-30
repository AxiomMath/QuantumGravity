import QG.Scalar.Fields.Newton.Profiles.NewtonChargeScaling
import QG.Scalar.Fields.Newton.Activation.NewtonReadingEnergy

/-! Positive lower bound for the actual affine charge centre near a nonzero energy label. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition
open QG.Canonical.RadialDelay (legEnergy)
open private window_weight_pair from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
open private energy_density from QG.Scalar.Fields.Newton.Activation.NewtonReadingEnergy
open private newtonChargeWeight_abs_le_cap from QG.Scalar.Fields.Newton.Profiles.NewtonChargeScaling

set_option autoImplicit false

/-- The actual affine charge centre has a positive lower bound near a
fixed nonzero energy-coordinate amplitude, uniformly for `B ≤ A * L`
and `1 ≤ L * t` at large `L`. -/
theorem newton_profile_floor (c : Constants) {p : Amp} (hp : Amplitude p)
    (hpNorm : 0 < normAmp p) {A : ℝ} (hA : 0 < A) :
    ∃ ρ > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ {f : Amp}, Amplitude f → Amplitude (toEnergy c f) →
        normAmp (toEnergy c f - p) ≤ ρ →
        ∀ {B t : ℝ}, 0 < B → B ≤ A * L → 1 ≤ L * t →
          κ ≤ (pairAmp f (weightAmp (newtonChargeWeight c L B t) f)).re := by
  obtain ⟨I, b, C, ρ, hb, hC, hρ, hI, hLower, _, hAnnuli⟩ :=
    newton_energy_annuli c hp hpNorm
  let upper := C / b
  let lowerWeight := min (b^2) 1
  have hUpper : 0 < upper := div_pos hC hb
  have hLowerWeight : 0 < lowerWeight := lt_min (pow_pos hb 2) zero_lt_one
  refine ⟨ρ, hρ, lowerWeight * b, mul_pos hLowerWeight hb, ?_⟩
  filter_upwards [eventually_ge_atTop (A * upper^2)] with L hLarge
  intro f hf hfE hClose B t hB hBL hLt
  have hLpos : 0 < L := (mul_pos hA (pow_pos hUpper 2)).trans_le hLarge
  have hCap : upper ≤ L * (Real.sqrt B)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 hB)]
    have hSquare : (upper * Real.sqrt B)^2 ≤ L^2 := calc
      _ = upper^2 * B := by rw [mul_pow, Real.sq_sqrt hB.le]
      _ ≤ upper^2 * (A * L) := mul_le_mul_of_nonneg_left hBL (sq_nonneg _)
      _ = (A * upper^2) * L := by ring
      _ ≤ L * L := mul_le_mul_of_nonneg_right hLarge hLpos.le
      _ = L^2 := (pow_two L).symm
    have hRoot := Real.sqrt_le_sqrt hSquare
    rwa [Real.sqrt_sq (mul_nonneg hUpper.le (Real.sqrt_nonneg _)),
      Real.sqrt_sq hLpos.le] at hRoot
  let e := legEnergy c
  let density := ScalarModel.sq f
  let S := e ⁻¹' I 0
  let J := S ∩ e ⁻¹' Iic upper
  let w := newtonChargeWeight c L B t
  have hMass : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have he : Measurable e := by
    change Measurable (fun k : Space3 => c.hbar * ‖k‖ / c.mass)
    fun_prop
  have he₀ (k : Space3) : 0 ≤ e k :=
    div_nonneg (mul_nonneg c.quantum.le (norm_nonneg _)) hMass.le
  have hUnits : c.length * c.mass = c.hbar := by
    unfold Constants.length Constants.mass
    rw [← Real.sqrt_mul (mul_nonneg c.gravity.le c.quantum.le),
      show c.G * c.hbar * (c.hbar / c.G) = c.hbar^2 by field_simp [c.gravity.ne'],
      Real.sqrt_sq c.quantum.le]
  have hFrequency (k : Space3) : frequency c k = e k := by
    change c.length * ‖k‖ = c.hbar * ‖k‖ / c.mass
    apply (eq_div_iff hMass.ne').mpr
    rw [mul_right_comm, hUnits]
  have hS : MeasurableSet S := he (hI 0)
  have hJ : MeasurableSet J := hS.inter (he measurableSet_Iic)
  have hDensity : Integrable density volume :=
    integrable_finsetSum _ fun j _ => sqInt (hf.1 j)
  have hDensity₀ (k : Space3) : 0 ≤ density k :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEnergy : Integrable (fun k => e k * density k) volume := by
    have hEnergyDensity : Integrable (ScalarModel.sq (toEnergy c f)) volume :=
      integrable_finsetSum _ fun j _ => sqInt (hfE.1 j)
    have hEq (k : Space3) : ScalarModel.sq (toEnergy c f) k / c.mass = e k * density k := by
      rw [energy_density]
      dsimp only [e, legEnergy, density]
      ring
    exact (hEnergyDensity.div_const c.mass).congr (ae_of_all _ hEq)
  have hAnn := hAnnuli f hf hfE hClose
  have hTotal : (∫ k, e k * density k) ≤ C := by
    have hEnergyBound := hAnn.2.1
    change (pairAmp f (weightAmp e f)).re + b ≤ C at hEnergyBound
    rw [window_weight_pair] at hEnergyBound
    linarith only [hEnergyBound, hb]
  have hCount : 2 * b ≤ ∫ k, S.indicator density k := by
    have hRead := hAnn.2.2 (0 : Fin 3)
    change 2 * b ≤ (pairAmp f (weightAmp (newtonWindowWeight c I (some 0)) f)).re at hRead
    rw [window_weight_pair] at hRead
    refine hRead.trans_eq (integral_congr_ae (ae_of_all _ fun k => ?_))
    by_cases hk : k ∈ S
    · have hk' : legEnergy c k ∈ I 0 := hk
      simp [newtonWindowWeight, hk', indicator_of_mem hk, density]
    · have hk' : legEnergy c k ∉ I 0 := hk
      simp [newtonWindowWeight, hk', indicator_of_notMem hk]
  have hDensityCompare (k : Space3) :
      S.indicator density k ≤ J.indicator density k + (b / C) * (e k * density k) := by
    have hNonneg : 0 ≤ (b / C) * (e k * density k) :=
      mul_nonneg (div_nonneg hb.le hC.le) (mul_nonneg (he₀ k) (hDensity₀ k))
    by_cases hk : k ∈ S
    · by_cases hkUpper : e k ≤ upper
      · have hkJ : k ∈ J := ⟨hk, hkUpper⟩
        rw [indicator_of_mem hk, indicator_of_mem hkJ]
        exact le_add_of_nonneg_right hNonneg
      · have hkJ : k ∉ J := fun h => hkUpper h.2
        rw [indicator_of_mem hk, indicator_of_notMem hkJ, zero_add, ← mul_assoc]
        have hRatio : 1 ≤ (b / C) * e k := calc
          _ = (b / C) * upper := by dsimp only [upper]; field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_ge hkUpper) (div_nonneg hb.le hC.le)
        exact le_mul_of_one_le_left (hDensity₀ k) hRatio
    · have hkJ : k ∉ J := fun h => hk h.1
      rw [indicator_of_notMem hk, indicator_of_notMem hkJ, zero_add]
      exact hNonneg
  have hCountRestricted : b ≤ ∫ k, J.indicator density k := by
    have hCompare := integral_mono (hDensity.indicator hS)
      ((hDensity.indicator hJ).add (hEnergy.const_mul (b / C))) hDensityCompare
    simp only [Pi.add_apply] at hCompare
    rw [integral_add (hDensity.indicator hJ) (hEnergy.const_mul (b / C)),
      integral_const_mul] at hCompare
    have hTail : (b / C) * (∫ k, e k * density k) ≤ b :=
      (mul_le_mul_of_nonneg_left hTotal (div_nonneg hb.le hC.le)).trans_eq
        (div_mul_cancel₀ b hC.ne')
    linarith only [hCount, hCompare, hTail]
  have hWeight₀ (k : Space3) : 0 ≤ w k := by
    dsimp only [w, newtonChargeWeight]
    split
    · exact le_min (sq_nonneg _) (sq_nonneg _)
    · exact le_rfl
  have hWeightInt : Integrable (fun k => w k * density k) volume :=
    hDensity.bdd_mul (newtonChargeWeight_measurable c L B t).aestronglyMeasurable
      (ae_of_all _ fun k => by
        simpa only [Real.norm_eq_abs] using newtonChargeWeight_abs_le_cap c L B t k)
  rw [window_weight_pair]
  calc
    lowerWeight * b ≤ lowerWeight * (∫ k, J.indicator density k) :=
      mul_le_mul_of_nonneg_left hCountRestricted hLowerWeight.le
    _ = ∫ k, lowerWeight * J.indicator density k := (integral_const_mul _ _).symm
    _ ≤ _ := by
      apply integral_mono ((hDensity.indicator hJ).const_mul lowerWeight) hWeightInt
      intro k
      change lowerWeight * J.indicator density k ≤ w k * density k
      by_cases hk : k ∈ J
      · have hFreqUpper : frequency c k ≤ upper := (hFrequency k).trans_le hk.2
        have hFreqLower : b ≤ frequency c k := (hLower 0 _ hk.1).trans_eq (hFrequency k).symm
        have hWeight : lowerWeight ≤ w k := by
          dsimp only [w, newtonChargeWeight]
          rw [ite_eq_left (hFreqUpper.trans hCap)]
          exact le_min ((min_le_left _ _).trans (pow_le_pow_left₀ hb.le hFreqLower 2))
            ((min_le_right _ _).trans (one_le_pow₀ hLt))
        rw [indicator_of_mem hk]
        exact mul_le_mul_of_nonneg_right hWeight (hDensity₀ k)
      · rw [indicator_of_notMem hk, mul_zero]
        exact mul_nonneg (hWeight₀ k) (hDensity₀ k)

end QG.Scalar.Fields
