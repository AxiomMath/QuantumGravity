import QG.Scalar.Dynamics.Radiation.Shares.BroadHigh
import QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy

/-! Rapid approximation of a broad displaced column with a cap on its high-frequency energy. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields Removal Scattering Canonical.BodyPlacement

open private softLegModes softLegModes_measurable softLeg_tail_weight
  from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLegPrice
open private softFlight_high_tail from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight
open private softLabel_unscaled from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel
open private softConcentration_half_energy from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftConcentrationLinear
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private ordinaryStone_exists weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
open private amp_real_smul from QG.Scalar.Fields.Operators.Continuity
open private normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {H : Hilbert} {c : Constants}

private theorem broadHigh_displacement_price (S : Sectors H) (N : ℕ) :
    ∃ K > (0 : ℝ), ∀ {A B : ℝ}, 1 ≤ A → 1 ≤ B →
      ∀ {g : Amp}, Amplitude g →
      Amplitude (weightAmp (softConcentrationWeight c (N+1)) g) →
      ∀ {v : H.E}, (S.fock c.hbar).energy.P (Iic A) v = v →
      ‖S.displacement g v - S.displacement ((softLegModes c B).indicator g) v‖ ≤
        (K*A/B^(N+1)) * normAmp (weightAmp (softConcentrationWeight c (N+1)) g) * ‖v‖ := by
  obtain ⟨C, hC, hPrice⟩ := softConcentration_half_energy (c := c) S 0
  refine ⟨2*C*(1+Real.sqrt c.hbar)*c.hbar^(N+1), by positivity [c.quantum],
    fun {A B} hA hB {g} hg hw {v} hv => ?_⟩
  classical
  let U := softLegModes c B
  let gLo := U.indicator g
  let gHi := Uᶜ.indicator g
  let E := (S.fock c.hbar).energy
  have hU := softLegModes_measurable c B
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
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
  have hCap : ∀ᵐ e ∂E.law v, e ≤ A := by
    change E.P (Iic A) v = v at hv
    conv in E.law v => rw [← hv, projLaw E measurableSet_Iic]
    exact ae_restrict_mem measurableSet_Iic
  obtain ⟨z, hz, hzNorm⟩ := positivePower_of_upper_support E
    (S.energyScale c.quantum).nonnegative (show (0 : ℝ) ≤ 1/2 by norm_num) hA₀.le hCap
  have hZN : ‖z‖ ≤ 2*A*‖v‖ := by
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
        normAmp (weightAmp (softConcentrationWeight c (N+1)) g))) * (2*A*‖v‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hWeightNorm hC.le) hZN (norm_nonneg _)
        (mul_nonneg hC.le (mul_nonneg (by positivity [c.quantum]) (Real.sqrt_nonneg _)))
    _ = _ := by ring

private theorem broadHigh_displacement_cap {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {A B : ℝ} {g : Amp} (hg : Amplitude g)
    {v : x.H.E} (hv : boundedEnergy x A v) :
    BroadHighCap x B A (S.displacement ((softLegModes c B).indicator g) v) := by
  classical
  let U := softLegModes c B
  let e (k : Space3) := c.hbar * ‖k‖
  let w := Uᶜ.indicator (fun k => -e k)
  have hU := softLegModes_measurable c B
  have hw : Measurable w := ((measurable_const.mul measurable_norm).neg :
    Measurable (fun k : Space3 => -(c.hbar * ‖k‖))).indicator hU.compl
  have hgLo : Amplitude (U.indicator g) := amplitude_indicator hg hU
  have hZero : ∀ᵐ k ∂volume, w k ≠ 0 → U.indicator g k = 0 :=
    ae_of_all _ fun k hk =>
      indicator_of_notMem (fun h => hk (indicator_of_notMem (notMem_compl_iff.mpr h) _)) _
  have hwEq (k : Space3) : w k = -(if B < e k then e k else 0) := by
    by_cases hk : B < e k
    · rw [ite_eq_left hk]
      have hOutside : k ∈ Uᶜ := mem_compl (not_le.mpr hk)
      exact indicator_of_mem hOutside _
    · rw [ite_eq_right hk, neg_zero]
      have hInside : k ∈ U := le_of_not_gt hk
      exact indicator_of_notMem (notMem_compl_iff.mpr hInside) _
  have hIn : ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → -A ≤ ∑ j, w (k j) := by
    intro n
    filter_upwards [(boundedEnergy_iff A v).mp hv n] with k hk σ hσ
    have hTotal : (freeTotal c.hbar k).1 ≤ A := by
      apply le_of_not_gt
      intro h
      have hz := hk h
      rw [hF] at hz
      exact hσ (congrFun hz σ)
    simp only [hwEq, Finset.sum_neg_distrib, neg_le_neg_iff]
    apply le_trans _ hTotal
    rw [freeTotal_time]
    exact Finset.sum_le_sum fun j _ => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg c.quantum.le (norm_nonneg _)
  have hOut := sharpAdditiveObservable_lower_support S hw hgLo hZero v hIn
  unfold BroadHighCap Supported
  rw [hF]
  intro n
  filter_upwards [hOut n] with k hk σ hσ
  simpa only [hwEq, Finset.sum_neg_distrib, neg_le_neg_iff] using hk σ hσ

/-- Truncate the incident energy and the displacement independently. The low
part of the displacement preserves the total energy in modes above its cutoff. -/
theorem BroadInputs.high {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {L R D : ℕ → ℝ} {v : ℕ → x.H.E} {a : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (ha : BroadCentre c L a) (h : BroadInputs x L R D v)
    {δ ξ p : ℝ} (hδ : 0 < δ) (hξ : 0 < ξ) (hp : 0 < p) :
    ∀ᶠ n in atTop, ∃ u : x.H.E,
      ‖S.displacement (a n) (v n) - u‖ ≤ (L n)^(-p)*D n ∧
      ‖u‖ ≤ D n ∧ BroadHighCap x ((L n)^δ) ((L n)^ξ * R n) u := by
  obtain ⟨k,hk⟩ := exists_nat_ge ((p+2)/ξ)
  have hk₀ : 0 ≤ (k : ℝ) := (div_nonneg (add_nonneg hp.le (by norm_num)) hξ.le).trans hk
  have hkPrice := (div_le_iff₀ hξ).mp hk
  obtain ⟨N,hN⟩ := exists_nat_ge ((p+ξ+4)/δ)
  have hNPrice := (div_le_iff₀ hδ).mp hN
  obtain ⟨M,hM,hCentre⟩ := ha
  obtain ⟨K,hK,hPrice⟩ := broadHigh_displacement_price (c := c) S N
  let C := (2 : ℝ)^(N+1)*M (N+1)
  have hC : 0 ≤ C := mul_nonneg (by positivity) (hM _)
  filter_upwards [hL.eventually_ge_atTop 2, hL.eventually_ge_atTop (K*C), h.1, h.2 k,
    hCentre 1 one_pos] with n hn hLarge hInput hGraph hCentre
  obtain ⟨hR,hRmax,hNorm⟩ := hInput
  obtain ⟨z,hz,hzN⟩ := hGraph
  obtain ⟨y,hy,hyM,hyAmp,_,haEq⟩ := hCentre
  let l := L n
  let A := l^ξ * R n
  let B := l^δ
  let E := x.F.energy
  let vCut := E.P (Iic A) (v n)
  have hl : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 2).trans hn
  have hlpos := zero_lt_one.trans_le hl
  have hRpos := zero_lt_one.trans_le hR
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hl hξ.le) hR
  have hB : 1 ≤ B := Real.one_le_rpow hl hδ.le
  have hApos := zero_lt_one.trans_le hA
  have hBpos := zero_lt_one.trans_le hB
  have hD : 0 ≤ D n := (norm_nonneg _).trans hNorm
  have hCap : boundedEnergy x A vCut := by
    change (E.P (Iic A) * E.P (Iic A)) (v n) = vCut
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hCutNorm : ‖vCut‖ ≤ D n :=
    (response_projection_contract E measurableSet_Iic _).trans hNorm
  have hSplit : v n - vCut = E.P (Ioi A) (v n) := by
    apply sub_eq_iff_eq_add.2
    simpa only [vCut, E, compl_Iic, add_comm] using
      (response_projection_complement (x := x) (Iic A) measurableSet_Iic (v n)).symm
  have hTailFactor : A^(-(k : ℝ))*(R n)^k = l^(-(ξ*(k : ℝ))) := by
    dsimp only [A]
    rw [Real.mul_rpow (Real.rpow_nonneg hlpos.le _) hRpos.le, ← Real.rpow_mul hlpos.le,
      Real.rpow_neg hRpos.le, Real.rpow_natCast, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hRpos.ne'),
      mul_one, mul_neg]
  have hTail : ‖v n - vCut‖ ≤ l^(-(p+1))*D n := by
    rw [hSplit]
    refine (softFlight_high_tail E hk₀ hApos.le hz).trans ?_
    calc
      _ ≤ A^(-(k : ℝ))*(2*D n*(R n)^k) := mul_le_mul
        (Real.rpow_le_rpow_of_nonpos hApos (by linarith) (neg_nonpos.mpr hk₀))
        hzN (norm_nonneg _) (Real.rpow_nonneg hApos.le _)
      _ = 2*l^(-(ξ*(k : ℝ)))*D n := by rw [← hTailFactor]; ring
      _ ≤ l*l^(-(ξ*(k : ℝ)))*D n := by gcongr
      _ = l^(1-ξ*(k : ℝ))*D n := by
        nth_rw 1 [← Real.rpow_one l]
        rw [← Real.rpow_add hlpos, sub_eq_add_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hl (by linarith)) hD
  have haAmp : Amplitude (a n) := by rw [haEq]; exact line_valid hyAmp l
  have hWeight : Amplitude (weightAmp (softConcentrationWeight c (N+1)) (a n)) ∧
      normAmp (weightAmp (softConcentrationWeight c (N+1)) (a n)) ≤ l*C := by
    obtain ⟨hw,hwN⟩ := softLabel_unscaled c hy (N+1)
    rw [haEq, weightAmp_real_smul]
    refine ⟨line_valid hw l,?_⟩
    rw [amp_real_smul, normAmp_smul_eq hw, Complex.norm_real, Real.norm_of_nonneg hlpos.le]
    exact mul_le_mul_of_nonneg_left
      (hwN.trans (mul_le_mul_of_nonneg_left (hyM _) (by positivity))) hlpos.le
  have hAmax : A ≤ l^(ξ+1) := calc
    _ ≤ l^ξ * l^1 := mul_le_mul_of_nonneg_left
      (hRmax.trans (Real.rpow_le_rpow_of_exponent_le hl (by norm_num))) (Real.rpow_nonneg hlpos.le _)
    _ = _ := (Real.rpow_add hlpos _ _).symm
  have hCut : (S.fock c.hbar).energy.P (Iic A) vCut = vCut := by
    simpa only [boundedEnergy, hF] using hCap
  let u := S.displacement ((softLegModes c B).indicator (a n)) vCut
  have hDisp : ‖S.displacement (a n) vCut - u‖ ≤ l^(-(p+1))*D n := by
    refine (hPrice hA hB haAmp hWeight.1 hCut).trans ?_
    calc
      _ ≤ (K*l^(ξ+1)/B^(N+1))*(l*C)*D n := by
        have hKN : 0 ≤ K*l^(ξ+1)/B^(N+1) := by positivity
        exact mul_le_mul
          (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAmax hK.le)
            (by positivity)) hWeight.2 (Real.sqrt_nonneg _) hKN)
          hCutNorm (norm_nonneg _) (mul_nonneg hKN (mul_nonneg hlpos.le hC))
      _ = (K*C)*(l^(ξ+1)*l/B^(N+1))*D n := by ring
      _ ≤ l*(l^(ξ+1)*l/B^(N+1))*D n := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hLarge (by positivity)) hD
      _ = l^(ξ+3-δ*(N+1))*D n := by
        have hBPow : B^(N+1) = l^(δ*((N : ℝ)+1)) := by
          rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
          exact (Real.rpow_mul hlpos.le _ _).symm
        have hNum : l*(l^(ξ+1)*l) = l^(ξ+3) := calc
          _ = l^(1 : ℝ)*(l^(ξ+1)*l^(1 : ℝ)) := by rw [Real.rpow_one]
          _ = l^(1+(ξ+1+1)) := by rw [← Real.rpow_add hlpos, ← Real.rpow_add hlpos]
          _ = _ := by congr 1; ring
        rw [← mul_div_assoc, hNum, hBPow, ← Real.rpow_sub hlpos]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hl (by nlinarith)) hD
  refine ⟨u,?_,by simpa only [u, LinearIsometryEquiv.norm_map] using hCutNorm,
    broadHigh_displacement_cap S hF haAmp hCap⟩
  have hAbsorb : 2*l^(-(p+1)) ≤ l^(-p) := calc
    _ ≤ l*l^(-(p+1)) := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hlpos.le _)
    _ = _ := by
      nth_rw 1 [← Real.rpow_one l]
      rw [← Real.rpow_add hlpos]
      congr 1
      ring
  calc
    _ ≤ ‖S.displacement (a n) (v n) - S.displacement (a n) vCut‖ +
        ‖S.displacement (a n) vCut - u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ l^(-(p+1))*D n + l^(-(p+1))*D n := by
      rw [← map_sub, LinearIsometryEquiv.norm_map]
      exact add_le_add hTail hDisp
    _ = (2*l^(-(p+1)))*D n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hAbsorb hD

end QG.Scalar.Dynamics.Radiation
