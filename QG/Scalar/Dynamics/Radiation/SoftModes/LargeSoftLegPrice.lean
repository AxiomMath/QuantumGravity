import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftConcentration
import QG.Scalar.Fields.Operators.MarkedMovingDisplacement
import QG.Scalar.Fields.Operators.MomentumFlights
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix
import QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
import QG.Scalar.Fields.Returns.Sharp.SharpReturnModeSupport
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
import QG.Scalar.Scattering.Collision.Generators.CountAnalytic

/-! Cut the centre at a physical one-leg energy, with a half-order Stone price. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields Removal Scattering
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
open private softConcentration_half_energy from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftConcentrationLinear

variable {H : Hilbert} {c : Constants}

private def softLegModes (c : Constants) (B : ℝ) : Set Space3 :=
  {k | c.hbar * ‖k‖ ≤ B}

private theorem softLegModes_measurable (c : Constants) (B : ℝ) :
    MeasurableSet (softLegModes c B) := by
  exact measurableSet_le (measurable_const.mul measurable_norm) measurable_const

private theorem softLeg_tail_weight (c : Constants) (N : ℕ) {B : ℝ} (hB : 1 ≤ B)
    {g : Amp} (hg : Amplitude g)
    (hw : Amplitude (weightAmp (softConcentrationWeight c (N+1)) g)) :
    let gHi := (softLegModes c B)ᶜ.indicator g
    Amplitude (weightAmp (linearRemovalWeight 0) gHi) ∧
      normAmp (weightAmp (linearRemovalWeight 0) gHi) ≤
        ((1 + Real.sqrt c.hbar)*c.hbar^(N+1)/B^(N+1)) *
          normAmp (weightAmp (softConcentrationWeight c (N+1)) g) := by
  classical
  let U := softLegModes c B
  let w := Uᶜ.indicator (linearRemovalWeight 0)
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hm : Measurable w := by
    apply Measurable.indicator _ (softLegModes_measurable c B).compl
    unfold linearRemovalWeight removalWeight
    fun_prop
  have heq : weightAmp w g = weightAmp (linearRemovalWeight 0) (Uᶜ.indicator g) := by
    funext k
    by_cases hk : k ∈ U <;> simp [w, weightAmp, hk]
  dsimp only
  rw [← heq]
  apply weightAmp_budget hg hm hw (by positivity [c.quantum])
  intro k
  by_cases hk : k ∈ U
  · simpa only [w, mem_compl_iff, not_not, hk, indicator_of_notMem, abs_zero] using
      (show 0 ≤ (1 + Real.sqrt c.hbar)*c.hbar^(N+1)/B^(N+1) *
        |softConcentrationWeight c (N+1) k| by positivity [c.quantum])
  have hFreq : B < c.hbar * ‖k‖ := lt_of_not_ge hk
  have hNorm : 1/c.hbar ≤ ‖k‖ := (div_le_iff₀ c.quantum).2
    (by simpa only [mul_comm] using hB.trans hFreq.le)
  have hIR : ‖k‖ ^ (-1/2 : ℝ) ≤ Real.sqrt c.hbar := by
    calc
      _ ≤ (1/c.hbar) ^ (-1/2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity [c.quantum]) hNorm (by norm_num)
      _ = _ := by
        rw [one_div, Real.inv_rpow c.quantum.le, ← Real.rpow_neg c.quantum.le,
          Real.sqrt_eq_rpow]
        congr 1
        ring
  have hRoot : 1 ≤ Real.sqrt (c.hbar * ‖k‖) := by
    simpa using Real.sqrt_le_sqrt (hB.trans hFreq.le)
  have hSize : B / c.hbar ≤ 1 + ‖k‖ := by
    apply (div_le_iff₀ c.quantum).2
    nlinarith [c.quantum]
  have hPow : B^(N+1) ≤ c.hbar^(N+1) * (1 + ‖k‖)^(N+1) := by
    have h := pow_le_pow_left₀ (div_nonneg hB₀.le c.quantum.le) hSize (N+1)
    rw [div_pow, div_le_iff₀ (pow_pos c.quantum _)] at h
    simpa only [mul_comm] using h
  have hFactor : 1 ≤ c.hbar^(N+1)/B^(N+1) * softConcentrationWeight c (N+1) k := by
    rw [softConcentrationWeight, ← mul_assoc, div_mul_eq_mul_div]
    exact one_le_mul_of_one_le_of_one_le ((one_le_div₀ (pow_pos hB₀ _)).2 hPow) hRoot
  rw [show w k = linearRemovalWeight 0 k from indicator_of_mem hk _,
    abs_of_nonneg (by unfold linearRemovalWeight removalWeight; positivity),
    abs_of_nonneg (by unfold softConcentrationWeight; positivity [c.quantum])]
  calc
    _ ≤ 1 + Real.sqrt c.hbar := by simpa [linearRemovalWeight, removalWeight] using add_le_add_left hIR 1
    _ ≤ (1 + Real.sqrt c.hbar) *
        (c.hbar^(N+1)/B^(N+1) * softConcentrationWeight c (N+1) k) :=
      le_mul_of_one_le_right (by positivity) hFactor
    _ = _ := by ring

private theorem softLeg_displacement_price (S : Sectors H) (N : ℕ) :
    ∃ K > (0 : ℝ), ∀ {B : ℝ}, 1 ≤ B →
      ∀ {g : Amp}, Amplitude g →
      Amplitude (weightAmp (softConcentrationWeight c (N+1)) g) →
      ∀ {v : H.E}, (S.fock c.hbar).energy.P (Iic B) v = v →
      ‖S.displacement g v - S.displacement ((softLegModes c B).indicator g) v‖ ≤
        (K/B^N) * normAmp (weightAmp (softConcentrationWeight c (N+1)) g) * ‖v‖ := by
  obtain ⟨C, hC, hPrice⟩ := softConcentration_half_energy (c := c) S 0
  refine ⟨2*C*(1+Real.sqrt c.hbar)*c.hbar^(N+1), by positivity [c.quantum],
    fun {B} hB {g} hg hw {v} hv => ?_⟩
  classical
  let U := softLegModes c B
  let gLo := U.indicator g
  let gHi := Uᶜ.indicator g
  let E := (S.fock c.hbar).energy
  have hU := softLegModes_measurable c B
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hLo : Amplitude gLo := amplitude_indicator hg hU
  have hHi : Amplitude gHi := amplitude_indicator hg hU.compl
  have hSum : gLo + gHi = g := by
    funext k
    by_cases hk : k ∈ U <;> simp [gLo, gHi, hk]
  have hPair : pairAmp gLo gHi = 0 := by
    unfold pairAmp
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall fun k => by
      by_cases hk : k ∈ U <;> simp [gLo, gHi, hk]
  have hComp : S.displacement gLo (S.displacement gHi v) = S.displacement g v := by
    rw [S.displacement_mul hLo hHi, hSum]
    simp [ordinaryPhase, hPair]
  have hCap : ∀ᵐ e ∂E.law v, e ≤ B := by
    change E.P (Iic B) v = v at hv
    conv in E.law v => rw [← hv, projLaw E measurableSet_Iic]
    exact ae_restrict_mem measurableSet_Iic
  obtain ⟨z, hz, hzNorm⟩ := positivePower_of_upper_support E
    (S.energyScale c.quantum).nonnegative (show (0 : ℝ) ≤ 1/2 by norm_num) hB₀.le hCap
  have hZN : ‖z‖ ≤ 2*B*‖v‖ := by
    apply hzNorm.trans
    rw [← Real.sqrt_eq_rpow]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  obtain ⟨hHighWeight, hWeightNorm⟩ := softLeg_tail_weight c N hB hg hw
  obtain ⟨X, hX⟩ := ordinaryStone_exists S hHi
  obtain ⟨y, hy, y', hy', hyNorm⟩ := hPrice 0 le_rfl (by simp) hHi hHighWeight hX
    (by simpa only [zero_add] using hz)
  rw [powerZero] at hy'
  subst y'
  have hb := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s : ℝ => S.displacement (s • gHi) v)
    (f' := fun s => Complex.I • S.displacement (s • gHi) y)
    (fun s _ => (stoneAlong hX hy s).2.hasDerivWithinAt) (fun s _ => by
      simpa only [norm_smul, Complex.norm_I, one_mul, LinearIsometryEquiv.norm_map] using hyNorm)
  have hDisp : ‖S.displacement gHi v - v‖ ≤
      C * normAmp (weightAmp (linearRemovalWeight 0) gHi) * ‖z‖ := by
    simpa only [one_smul, zero_smul, S.displacement_zero] using hb
  rw [← hComp, ← map_sub, LinearIsometryEquiv.norm_map]
  apply hDisp.trans
  calc
    _ ≤ (C * (((1 + Real.sqrt c.hbar)*c.hbar^(N+1)/B^(N+1)) *
        normAmp (weightAmp (softConcentrationWeight c (N+1)) g))) * (2*B*‖v‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hWeightNorm hC.le) hZN (norm_nonneg _)
        (mul_nonneg hC.le (mul_nonneg (by positivity [c.quantum]) (Real.sqrt_nonneg _)))
    _ = _ := by rw [pow_succ B]; field_simp

private theorem softLeg_cutoff_support {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {B : ℝ} {g : Amp} (hg : Amplitude g)
    {v : x.H.E} (hv : boundedEnergy x B v) :
    RareReturnLegCap x B (S.displacement ((softLegModes c B).indicator g) v) := by
  classical
  let U := softLegModes c B
  have hU := softLegModes_measurable c B
  have hG : Amplitude (U.indicator g) := amplitude_indicator hg hU
  have hgSupp : ∀ᵐ k ∂volume, ∀ i, (U.indicator g) k i ≠ 0 →
      k ∈ if i = sc then U else U := by
    exact Eventually.of_forall fun k i hi => by
      rw [ite_self]
      by_contra hk
      exact hi (by simp [hk])
  have hvSupp : ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 →
      ∀ j, k j ∈ if σ j = sc then U else U := by
    intro n
    filter_upwards [(boundedEnergy_iff B v).mp hv n] with k hk σ hσ j
    rw [ite_self]
    change c.hbar * ‖k j‖ ≤ B
    apply le_of_not_gt
    intro hj
    have hsum : c.hbar * ‖k j‖ ≤ (freeTotal c.hbar k).1 := by
      rw [freeTotal_time]
      exact Finset.single_le_sum (fun i _ => mul_nonneg c.quantum.le (norm_nonneg (k i)))
        (Finset.mem_univ j)
    have hz := hk ((show B < c.hbar * ‖k j‖ from hj).trans_le hsum)
    rw [hF] at hz
    exact hσ (congrFun hz σ)
  have hOut := sharpReturn_displacement_preserves_modes S hU hU hG hgSupp hvSupp
  unfold RareReturnLegCap
  rw [hF]
  intro n
  filter_upwards [hOut n] with k hk hHard
  obtain ⟨j, hj⟩ := hHard
  funext σ
  by_contra hσ
  have he := hk σ hσ j
  rw [ite_self] at he
  exact (not_le_of_gt hj) he

end QG.Scalar.Dynamics.Radiation
