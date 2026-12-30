import QG.Scalar.Scattering.LowerClock.FittedJointPowersTail
import QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinPhysicalFit
import QG.Cosmology.Canonical.ParticleLaw

/-! Joint power graphs for the fitted map, with one input order for both
the occupation and energy outputs. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering

open ScalarModel Recognition QG.Spectral
open Canonical LogMass RadialDelay UpperClock
open private fockEnergy_nonnegative from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits
open private measure_rpow_superlevel from QG.Scalar.Scattering.UpperClock.Operators.FittedUnitaryPowers
open private fittedNumber_nonnegative from QG.Scalar.Scattering.LowerClock.FittedJointPowersTail

variable {c : Constants} {x : Realized c}

private theorem countGraph_of_jointSupport (U : Unitary x.H x.H) {K : ℝ} {k : ℕ} (hk : 1 ≤ k) (hK : 0 ≤ K)
    (hU : FittedCountSupport x U K k) {p : ℝ} (hp : 0 < p) {v n e : x.H.E}
    (hn : Graph (x.F.number.power ((k : ℝ) * p)) v n)
    (he : Graph (x.F.energy.power ((k : ℝ) * p)) v e) :
    x.F.number.graphBound p (U v) ((K + 2) ^ p * (‖n‖ + ‖e‖)) := by
  let N := x.F.number
  let A := x.F.energy
  let S := K + 2
  let q := 2 * p
  let μ := N.law (U v)
  let ν := N.law v + A.law v
  let f (a : ℝ) : ℝ := 1 + a
  let g (a : ℝ) : ℝ := S * (1 + a)^k
  let hpN := fittedNumber_nonnegative x
  let hpA := fockEnergy_nonnegative x.F
  have hS : 0 ≤ S := by dsimp [S]; linarith
  have hq : 0 < q := by dsimp [q]; positivity
  have hf : 0 ≤ᵐ[μ] f := (positiveAE hpN (U v)).mono fun _ ha => by dsimp [f]; positivity
  have hν : 0 ≤ᵐ[ν] fun a : ℝ => a := ae_add_measure_iff.mpr ⟨positiveAE hpN v, positiveAE hpA v⟩
  have hg : 0 ≤ᵐ[ν] g := hν.mono fun a ha => by
    change 0 ≤ a at ha
    exact mul_nonneg hS (pow_nonneg (by positivity) _)
  have hfq : 0 ≤ᵐ[μ] fun a => f a ^ q := hf.mono fun _ ha => Real.rpow_nonneg ha _
  have hgq : 0 ≤ᵐ[ν] fun a => g a ^ q := hg.mono fun _ ha => Real.rpow_nonneg ha _
  have hfm : Measurable (fun a => f a ^ q) := by unfold f; fun_prop
  have hgm : Measurable (fun a => g a ^ q) := by unfold g; fun_prop
  have hle : (∫⁻ a, ENNReal.ofReal (f a ^ q) ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (g a ^ q) ∂ν := by
    rw [lintegral_eq_lintegral_meas_lt _ hfq hfm.aemeasurable,
      lintegral_eq_lintegral_meas_lt _ hgq hgm.aemeasurable]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    rw [measure_rpow_superlevel hf hq ht, measure_rpow_superlevel hg hq ht]
    change N.law (U v) {a | t ^ q⁻¹ < 1 + a} ≤
      (N.law v + A.law v) {a | t ^ q⁻¹ < (K + 2) * (1 + a) ^ k}
    rw [Measure.add_apply]
    exact shiftedCountTail_le U hk hK hU v _ (Real.rpow_nonneg ht.le _)
  let h (a : ℝ) : ℝ := (1 + a) ^ (2 * ((k : ℝ) * p))
  have hN : Integrable h (N.law v) := (powerMoment hpN ((k : ℝ) * p) v).mp hn.choose
  have hA : Integrable h (A.law v) := (powerMoment hpA ((k : ℝ) * p) v).mp he.choose
  have hh : Integrable h ν := integrable_add_measure.mpr ⟨hN, hA⟩
  have heq : (fun a => g a ^ q) =ᵐ[ν] fun a => S ^ q * h a := by
    filter_upwards [hν] with a ha
    change 0 ≤ a at ha
    have hpos : 0 ≤ 1 + a := by positivity
    dsimp only [g, h, q]
    rw [Real.mul_rpow hS (pow_nonneg hpos _), ← Real.rpow_natCast_mul hpos]
    ring_nf
  have hgi : Integrable (fun a => g a ^ q) ν := (hh.const_mul (S ^ q)).congr heq.symm
  have hfi : Integrable (fun a => f a ^ q) μ :=
    ⟨hfm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hfq).mpr
      (hle.trans_lt ((hasFiniteIntegral_iff_ofReal hgq).mp hgi.2))⟩
  obtain ⟨z, hz⟩ := graphExists.mp ((powerMoment hpN p (U v)).mpr hfi)
  refine ⟨z, hz, (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg hS p)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)))).mp ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hfq, ← ofReal_integral_eq_lintegral_ofReal hgi hgq] at hle
  apply ENNReal.toReal_mono (by simp : ENNReal.ofReal (∫ a, g a ^ q ∂ν) ≠ ∞) at hle
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hfq),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hgq), integral_congr_ae heq, integral_const_mul] at hle
  have hsum : (∫ a, h a ∂ν) = (∫ a, h a ∂N.law v) + ∫ a, h a ∂A.law v :=
    integral_add_measure hN hA
  have hbound : ‖z‖ ^ 2 ≤ S ^ (2 * p) * (‖n‖ ^ 2 + ‖e‖ ^ 2) := by
    rw [hsum, ← powerNorm hpN hn, ← powerNorm hpA he] at hle
    rw [powerNorm hpN hz]
    exact hle
  rw [mul_pow, ← Real.rpow_two (S ^ p), ← Real.rpow_mul hS, mul_comm p 2]
  exact hbound.trans (mul_le_mul_of_nonneg_left (by
    nlinarith [mul_nonneg (norm_nonneg n) (norm_nonneg e)]) (Real.rpow_nonneg hS _))

private theorem energyGraphControl_of_boundedEnergy (U : Unitary x.H x.H) {C : ℝ} (hC : 1 ≤ C)
    (hU : ∀ D ≥ (0 : ℝ), ∀ v, boundedEnergy x D v → boundedEnergy x (C * (1 + D)) (U v)) :
    GraphControl x.F.energy U := by
  intro p hp
  by_cases hp' : 0 < p
  · refine ⟨p, (1 + C) ^ p, hp, Real.rpow_pos_of_pos (by linarith) _, fun v => ?_⟩
    exact graphBound_of_boundedEnergy U hC hU p hp' ⟨v.property, rfl⟩
  · have hzero : p = 0 := le_antisymm (le_of_not_gt hp') hp
    subst p
    refine ⟨0, 1, le_rfl, zero_lt_one, fun v => ⟨U v, (powerZero _ _ _).mpr rfl, ?_⟩⟩
    have hv := (powerZero x.F.energy v (x.F.energy.power 0 v)).mp ⟨v.property, rfl⟩
    rw [← hv, U.norm_map, one_mul]

/-- One-sided affine energy support and polynomial count growth supply the
energy graph control and joint power graphs of a unitary. -/
theorem graphControl_jointPowers_of_support (U : Unitary x.H x.H) {K C : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hK : 0 ≤ K) (hC : 1 ≤ C) (hN : FittedCountSupport x U K k)
    (hE : ∀ D ≥ (0 : ℝ), ∀ v, boundedEnergy x D v → boundedEnergy x (C * (1 + D)) (U v)) :
    GraphControl x.F.energy U ∧ Canonical.DS.jointPowers x.F U := by
  refine ⟨energyGraphControl_of_boundedEnergy U hC hE, ?_⟩
  intro p hp
  by_cases hp' : 0 < p
  · let S := (K + 2) ^ p
    let E := (1 + C) ^ p
    have hS : 0 < S := Real.rpow_pos_of_pos (by linarith) _
    have hE₀ : 0 < E := Real.rpow_pos_of_pos (by linarith) _
    refine ⟨(k : ℝ) * p, S + E, by positivity, add_pos hS hE₀, fun v n e hn he => ?_⟩
    obtain ⟨a, ha, hna⟩ := countGraph_of_jointSupport U hk hK hN hp' hn he
    have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    obtain ⟨w, hw, hwe⟩ := powerMono (fockEnergy_nonnegative x.F)
      (le_mul_of_one_le_left hp hk') he
    obtain ⟨b, hb, heb⟩ := graphBound_of_boundedEnergy U hC hE p hp' hw
    refine ⟨a, b, ha, hb, ?_⟩
    change ‖a‖ ≤ S * (‖n‖ + ‖e‖) at hna
    change ‖b‖ ≤ E * ‖w‖ at heb
    have heb' := heb.trans (mul_le_mul_of_nonneg_left hwe hE₀.le)
    rw [add_mul]
    exact add_le_add hna (heb'.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (norm_nonneg n)) hE₀.le))
  · have hzero : p = 0 := le_antisymm (le_of_not_gt hp') hp
    subst p
    refine ⟨0, 1, le_rfl, zero_lt_one, fun v n e hn he => ?_⟩
    refine ⟨U v, U v, (powerZero _ _ _).mpr rfl, (powerZero _ _ _).mpr rfl, ?_⟩
    rw [← (powerZero _ _ _).mp hn, ← (powerZero _ _ _).mp he, U.norm_map, one_mul]

/-- The installed fit and its inverse preserve the energy graph and have the
joint count and energy graphs required by the canonical particle law. -/
theorem fitted_graphs {M : Canonical.RadialDelay.UpperMesh} {ϑ : LogMass.Cutoff}
    {d : Canonical.RadialDelay.Design c M}
    {V : CellReserve.Data x M ϑ} (F : Canonical.UpperClock.Fit d V) (h : FittedClassMatch F)
    (k : FittedCountBound F) :
    GraphControl x.F.energy F.map ∧ GraphControl x.F.energy F.map.symm ∧
      Canonical.DS.jointPowers x.F F.map ∧ Canonical.DS.jointPowers x.F F.map.symm := by
  obtain ⟨C, hC, hE⟩ := h.energy
  obtain ⟨K, hK, hN⟩ := k
  obtain ⟨hf, hf'⟩ := graphControl_jointPowers_of_support F.map (k := 8) (by decide) hK hC
    (fun n D hD v hnv hDv => (hN n D hD v hnv hDv).1) (fun D hD v hDv => (hE D hD v hDv).1)
  obtain ⟨hr, hr'⟩ := graphControl_jointPowers_of_support F.map.symm (k := 8) (by decide) hK hC
    (fun n D hD v hnv hDv => (hN n D hD v hnv hDv).2) (fun D hD v hDv => (hE D hD v hDv).2)
  exact ⟨hf, hr, hf', hr'⟩

end QG.Scalar.Scattering
