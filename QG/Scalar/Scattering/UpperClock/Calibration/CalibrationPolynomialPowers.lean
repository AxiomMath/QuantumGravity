import QG.Scalar.Scattering.UpperClock.Calibration.FittedJointPowers

/-! Polynomial energy support gives both graph bounds at one input order.
The energy tail uses the lower spectral projection and the inverse
polynomial threshold before the layer-cake integral. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Recognition QG.Spectral
open private fockEnergy_nonnegative from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits
open private spectralLaw_apply measure_rpow_superlevel from QG.Scalar.Scattering.UpperClock.Operators.FittedUnitaryPowers
open private projection_Iic_fixed projection_Ioi_sub law_polyTail_eq
  from QG.Scalar.Scattering.LowerClock.FittedJointPowersTail
open private countGraph_of_jointSupport from QG.Scalar.Scattering.UpperClock.Calibration.FittedJointPowers

variable {c : Constants} {x : Realized c}

private theorem polynomialEnergyTail_le (U : Unitary x.H x.H) {C : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hC : 1 ≤ C)
    (hE : ∀ D ≥ (0 : ℝ), ∀ v,
      boundedEnergy x D v → boundedEnergy x (C * (1 + D)^k) (U v))
    (v : x.H.E) {y : ℝ} (hy : 0 ≤ y) :
    x.F.energy.law (U v) {e | y < 1 + e} ≤
      x.F.energy.law v {e | y < (1 + C) * (1 + e)^k} := by
  let A := x.F.energy
  let S := 1 + C
  let D := (y / S) ^ ((k : ℝ)⁻¹) - 1
  have hS : 0 < S := by dsimp [S]; linarith
  have hout : {e : ℝ | y < 1 + e} = Ioi (y - 1) := by
    ext e
    change (y < 1 + e) ↔ y - 1 < e
    constructor <;> intro h <;> linarith
  rw [hout, law_polyTail_eq A (fockEnergy_nonnegative x.F) v hk hS hy]
  change A.law (U v) (Ioi (y - 1)) ≤ A.law v (Ioi D)
  by_cases hD : 0 ≤ D
  · have hbase : 1 + D = (y / S) ^ ((k : ℝ)⁻¹) := by dsimp [D]; ring
    have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hscale : (1 + C) * (1 + D)^k = y := by
      change S * (1 + D)^k = y
      rw [← Real.rpow_natCast, hbase, Real.rpow_inv_rpow (div_nonneg hy hS.le) hk'.ne',
        mul_div_cancel₀ _ hS.ne']
    have hpow : 1 ≤ (1 + D)^k := one_le_pow₀ (by linarith)
    have hle : C * (1 + D)^k ≤ y - 1 := by linarith
    have hlow : boundedEnergy x (y - 1) (U (A.P (Iic D) v)) :=
      boundedEnergy_mono hle (hE D hD _ (projection_Iic_fixed A D v))
    have hzero : A.P (Ioi (y - 1)) (U (A.P (Iic D) v)) = 0 := by
      change A.P (Iic (y - 1)) (U (A.P (Iic D) v)) = U (A.P (Iic D) v) at hlow
      rw [projection_Ioi_sub, hlow, sub_self]
    have htail : A.P (Ioi (y - 1)) (U v) = A.P (Ioi (y - 1)) (U (A.P (Ioi D) v)) := by
      rw [projection_Ioi_sub A D v, map_sub, map_sub, hzero, sub_zero]
    calc
      _ = A.law (U (A.P (Ioi D) v)) (Ioi (y - 1)) := by
        rw [spectralLaw_apply A _ measurableSet_Ioi, spectralLaw_apply A _ measurableSet_Ioi, htail]
      _ ≤ A.law (U (A.P (Ioi D) v)) univ := measure_mono (subset_univ _)
      _ = A.law v (Ioi D) := by
        rw [spectralLaw_apply A _ MeasurableSet.univ, A.unit, one_apply_eq_self,
          U.norm_map, spectralLaw_apply A _ measurableSet_Ioi]
  · have hfull : A.law v (Ioi D) = A.law v univ := by
      apply measure_congr
      filter_upwards [positiveAE (fockEnergy_nonnegative x.F) v] with e he
      exact eq_true ((lt_of_not_ge hD).trans_le he)
    have hmass : A.law (U v) univ = A.law v univ := by
      simp only [spectralLaw_apply A _ MeasurableSet.univ, A.unit, one_apply_eq_self, U.norm_map]
    exact (measure_mono (subset_univ _)).trans_eq (hmass.trans hfull.symm)

private theorem energyGraph_of_polynomialSupport (U : Unitary x.H x.H) {C : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hC : 1 ≤ C)
    (hE : ∀ D ≥ (0 : ℝ), ∀ v,
      boundedEnergy x D v → boundedEnergy x (C * (1 + D)^k) (U v))
    {p : ℝ} (hp : 0 < p) {v w : x.H.E} (hw : Graph (x.F.energy.power ((k : ℝ) * p)) v w) :
    x.F.energy.graphBound p (U v) ((1 + C)^p * ‖w‖) := by
  let A := x.F.energy
  let S := 1 + C
  let q := 2 * p
  let f (e : ℝ) := 1 + e
  let g (e : ℝ) := S * (1 + e)^k
  have hS : 0 ≤ S := by dsimp [S]; linarith
  have hq : 0 < q := by dsimp [q]; positivity
  have hA : A.nonnegative := fockEnergy_nonnegative x.F
  have hf (u : x.H.E) : 0 ≤ᵐ[A.law u] f :=
    (positiveAE hA u).mono fun _ he => by dsimp [f]; positivity
  have hg : 0 ≤ᵐ[A.law v] g :=
    (hf v).mono fun _ he => mul_nonneg hS (pow_nonneg he _)
  have hfq : 0 ≤ᵐ[A.law (U v)] fun e => f e ^ q :=
    (hf (U v)).mono fun _ he => Real.rpow_nonneg he _
  have hgq : 0 ≤ᵐ[A.law v] fun e => g e ^ q :=
    hg.mono fun _ he => Real.rpow_nonneg he _
  have hfm : Measurable (fun e => f e ^ q) := by unfold f; fun_prop
  have hgm : Measurable (fun e => g e ^ q) := by unfold g; fun_prop
  have hle : (∫⁻ e, ENNReal.ofReal (f e ^ q) ∂A.law (U v)) ≤
      ∫⁻ e, ENNReal.ofReal (g e ^ q) ∂A.law v := by
    rw [lintegral_eq_lintegral_meas_lt _ hfq hfm.aemeasurable,
      lintegral_eq_lintegral_meas_lt _ hgq hgm.aemeasurable]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    rw [measure_rpow_superlevel (hf (U v)) hq ht, measure_rpow_superlevel hg hq ht]
    exact polynomialEnergyTail_le U hk hC hE v (Real.rpow_nonneg ht.le _)
  let input (e : ℝ) := (1 + e) ^ (2 * ((k : ℝ) * p))
  have hi : Integrable input (A.law v) := (powerMoment hA ((k : ℝ) * p) v).mp hw.choose
  have hg_eq : (fun e => g e ^ q) =ᵐ[A.law v] fun e => S ^ q * input e := by
    filter_upwards [hf v] with e he
    dsimp only [f] at he
    dsimp only [g, q, input]
    rw [Real.mul_rpow hS (pow_nonneg he _), ← Real.rpow_natCast_mul he]
    ring_nf
  have hgi : Integrable (fun e => g e ^ q) (A.law v) := (hi.const_mul (S ^ q)).congr hg_eq.symm
  have hfi : Integrable (fun e => f e ^ q) (A.law (U v)) :=
    ⟨hfm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hfq).mpr
      (hle.trans_lt ((hasFiniteIntegral_iff_ofReal hgq).mp hgi.2))⟩
  obtain ⟨z,hz⟩ := graphExists.mp ((powerMoment hA p (U v)).mpr hfi)
  refine ⟨z,hz,(sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg hS p)
    (norm_nonneg _))).mp ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hfq, ← ofReal_integral_eq_lintegral_ofReal hgi hgq] at hle
  apply ENNReal.toReal_mono (by simp : ENNReal.ofReal (∫ e, g e ^ q ∂A.law v) ≠ ∞) at hle
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hfq),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hgq), integral_congr_ae hg_eq, integral_const_mul] at hle
  change (∫ e, (1 + e) ^ (2 * p) ∂A.law (U v)) ≤
    S ^ (2 * p) * (∫ e, (1 + e) ^ (2 * ((k : ℝ) * p)) ∂A.law v) at hle
  rw [← powerNorm hA hz, ← powerNorm hA hw] at hle
  change ‖z‖ ^ 2 ≤ (S ^ p * ‖w‖)^2
  rw [mul_pow, ← Real.rpow_two (S ^ p), ← Real.rpow_mul hS, mul_comm p 2]
  exact hle

/-- Polynomial energy and count support give one input order `k * p`
for both output power graphs at each order `p > 0`. -/
theorem graphControl_jointPowers_of_polynomialSupport (U : Unitary x.H x.H) {K C : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hK : 0 ≤ K) (hC : 1 ≤ C) (hN : FittedCountSupport x U K k)
    (hE : ∀ D ≥ (0 : ℝ), ∀ v, boundedEnergy x D v → boundedEnergy x (C * (1 + D)^k) (U v)) :
    GraphControl x.F.energy U ∧ Canonical.DS.jointPowers x.F U := by
  constructor
  · intro p hp
    by_cases hp' : 0 < p
    · refine ⟨(k : ℝ) * p,(1 + C)^p,by positivity,Real.rpow_pos_of_pos (by linarith) _,?_⟩
      intro v
      exact energyGraph_of_polynomialSupport U hk hC hE hp' ⟨v.property,rfl⟩
    · have hzero : p = 0 := le_antisymm (le_of_not_gt hp') hp
      subst p
      refine ⟨0,1,le_rfl,zero_lt_one,fun v => ⟨U v,(powerZero _ _ _).mpr rfl,?_⟩⟩
      have hv := (powerZero x.F.energy v (x.F.energy.power 0 v)).mp ⟨v.property,rfl⟩
      rw [← hv, U.norm_map, one_mul]
  · intro p hp
    by_cases hp' : 0 < p
    · let S := (K + 2)^p
      let E := (1 + C)^p
      have hS : 0 < S := Real.rpow_pos_of_pos (by linarith) _
      have hE₀ : 0 < E := Real.rpow_pos_of_pos (by linarith) _
      refine ⟨(k : ℝ) * p,S + E,by positivity,add_pos hS hE₀,fun v n e hn he => ?_⟩
      obtain ⟨a,ha,hna⟩ := countGraph_of_jointSupport U hk hK hN hp' hn he
      obtain ⟨b,hb,heb⟩ := energyGraph_of_polynomialSupport U hk hC hE hp' he
      refine ⟨a,b,ha,hb,?_⟩
      change ‖a‖ ≤ S * (‖n‖ + ‖e‖) at hna
      change ‖b‖ ≤ E * ‖e‖ at heb
      rw [add_mul]
      exact add_le_add hna (heb.trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg n)) hE₀.le))
    · have hzero : p = 0 := le_antisymm (le_of_not_gt hp') hp
      subst p
      refine ⟨0,1,le_rfl,zero_lt_one,fun v n e hn he => ?_⟩
      refine ⟨U v,U v,(powerZero _ _ _).mpr rfl,(powerZero _ _ _).mpr rfl,?_⟩
      rw [← (powerZero _ _ _).mp hn, ← (powerZero _ _ _).mp he, U.norm_map, one_mul]

end QG.Scalar.Scattering
