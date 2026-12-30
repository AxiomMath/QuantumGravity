import QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockResolventTail

/-! Ordinary scalar resolvent tails under the corresponding one-body moment. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null QG.Scalar.Laboratory
open scoped Topology

namespace QG.Scalar.Measurements.Area.Resolvent

open private multiplier_bounds from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockDualValue
open private spectralWeight_total from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockOrdinaryEntropy
open private weighted_resolvent_tail primal_exp_nonneg primal_exp_antitone resolventLogDate_eq
  exp_neg_le_invpow from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockResolventTail

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

/-- The original scalar ordinary primal value has an integrable,
rapidly decreasing positive upper tail, uniformly for log resolvent
parameter (U \ge 1) for a given vector with the stated moment. -/
theorem ordinaryPrimal_tail (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (k : ℕ)
    (hMoment : Integrable (fun p => ‖(areaMonopoleLogitPhysicalEquiv B t).symm
      (u : AreaMonopoleOneBody B t) p‖^2 * |2 * Real.pi * p|^(k+1))
        (areaMonopoleLogitMeasure c)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : ℝ, 1 ≤ U →
      IntegrableOn (fun r => areaMonopoleFockPrimalSupremum B t u (Real.exp r)) (Ioi U) ∧
      (∫ r in Ioi U, areaMonopoleFockPrimalSupremum B t u (Real.exp r)) ≤ C*(2/U)^k := by
  let a : AreaMonopoleOneBody B t := u
  let ρ := fun n (p : Fin n → ℝ) => areaMonopoleFockSpectralDensity B t a p
  let q := fun n (p : Fin n → ℝ) => areaMonopoleFockFrequency p
  let μ := areaMonopoleFockFrequencyMeasure c
  let W := fun n => areaMonopoleFockSpectralMass B t n a
  let M (n : ℕ) := ∫ p, ρ n p * |q n p|^(k+1) ∂μ n
  obtain ⟨hM,hS⟩ : (∀ n, Integrable (fun p => ρ n p * |q n p|^(k+1)) (μ n)) ∧
      Summable (fun n => W n * M n) :=
    areaMonopoleFockSpectral_summable_moment B t a k hMoment
  have hρ (n : ℕ) := areaMonopoleFockSpectralDensity_integrable B t n a
  have hρ0 (n : ℕ) (p : Fin n → ℝ) : 0 ≤ ρ n p := Finset.prod_nonneg fun i _ => sq_nonneg _
  have hW (n : ℕ) : 0 ≤ W n := by dsimp only [W,areaMonopoleFockSpectralMass]; positivity
  have hq (n : ℕ) : Measurable (q n) := by unfold q areaMonopoleFockFrequency; fun_prop
  let A (n : ℕ) := W n * ((k.factorial : ℝ)*(∫ p, ρ n p ∂μ n)+3*M n)
  have hSumA : Summable A := by
    have h := ((spectralWeight_total B t a).summable.mul_left (k.factorial : ℝ)).add
      (hS.mul_left 3)
    exact h.congr fun n => by dsimp only [A]; ring
  have hA0 (n : ℕ) : 0 ≤ A n :=
    mul_nonneg (hW n) (add_nonneg
      (mul_nonneg (by positivity) (integral_nonneg (hρ0 n)))
      (mul_nonneg (by norm_num) (integral_nonneg fun p => mul_nonneg (hρ0 n p)
        (pow_nonneg (abs_nonneg _) _))))
  refine ⟨∑' n, A n, tsum_nonneg hA0, fun U hU => ?_⟩
  let ν := (volume : Measure ℝ).restrict (Ioi U)
  let F (n : ℕ) (u : ℝ) := W n * ∫ p, ρ n p *
    areaMonopoleFockResolventMultiplier (Real.exp u) (q n p) ∂μ n
  have hF0 (n : ℕ) (r : ℝ) : 0 ≤ F n r :=
    mul_nonneg (hW n) (integral_nonneg fun p => mul_nonneg (hρ0 n p)
      (multiplier_bounds (Real.exp_pos r) _).1)
  have hF (n : ℕ) : Integrable (F n) ν ∧ (∫ r, F n r ∂ν) ≤ (2/U)^k * A n := by
    obtain ⟨hI,hB⟩ := weighted_resolvent_tail (μ n) (hρ n) (hρ0 n) (hq n) hU k (hM n)
    refine ⟨hI.const_mul _, ?_⟩
    change (∫ r, W n * ∫ p, ρ n p *
      areaMonopoleFockResolventMultiplier (Real.exp r) (q n p) ∂μ n ∂ν) ≤ _
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hB (hW n)).trans_eq (by dsimp only [A,M]; ring)
  have hFS : Summable (fun n => ∫ r, ‖F n r‖ ∂ν) := by
    simp_rw [Real.norm_of_nonneg (hF0 _ _)]
    exact Summable.of_nonneg_of_le (fun n => integral_nonneg (hF0 n)) (fun n => (hF n).2)
      (hSumA.mul_left _)
  have hValue (r : ℝ) : HasSum (fun n => F n r) (areaMonopoleFockPrimalSupremum B t u (Real.exp r)) :=
    areaMonopoleFockPrimalSupremum_hasSum B t u (Real.exp_pos r)
  have hEq (r : ℝ) := (hValue r).tsum_eq
  simp_rw [← hEq]
  refine ⟨?_, ?_⟩
  · change Integrable (fun r => ∑' n, F n r) ν
    have hFM (n : ℕ) : AEStronglyMeasurable (F n) ν := (hF n).1.aestronglyMeasurable
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (f := fun n r => ∑ i ∈ Finset.range n, F i r)
      (fun n => by
        have h := Finset.aestronglyMeasurable_sum (Finset.range n) fun i _ => hFM i
        convert h using 1
        ext r
        simp)
      (ae_of_all _ fun r => (hValue r).summable.tendsto_sum_tsum_nat), ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have he (r : ℝ) : ‖∑' n, F n r‖ₑ = ∑' n, ‖F n r‖ₑ := by
      rw [Real.enorm_of_nonneg (tsum_nonneg fun n => hF0 n r),
        ENNReal.ofReal_tsum_of_nonneg (fun n => hF0 n r) (hValue r).summable]
      simp_rw [Real.enorm_of_nonneg (hF0 _ r)]
    simp_rw [he]
    rw [lintegral_tsum fun n => (hFM n).enorm]
    have hNorm (n : ℕ) : ∫⁻ r, ‖F n r‖ₑ ∂ν = ENNReal.ofReal (∫ r, ‖F n r‖ ∂ν) := by
      simp_rw [← ofReal_norm]
      exact (ofReal_integral_eq_lintegral_ofReal (hF n).1.norm (ae_of_all _ fun r => norm_nonneg _)).symm
    simp_rw [hNorm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hFS]
    exact ENNReal.ofReal_lt_top
  · change (∫ r, ∑' n, F n r ∂ν) ≤ _
    rw [← integral_tsum_of_summable_integral_norm (fun n => (hF n).1) hFS, mul_comm,
      ← tsum_mul_left]
    exact ((hasSum_integral_of_summable_integral_norm (fun n => (hF n).1) hFS).summable).tsum_le_tsum
      (fun n => (hF n).2) (hSumA.mul_left _)

/-- The ordinary dual trial approximates the complete original coherently
occupied vector at every fixed inverse power of the log parameter. -/
theorem ordinaryDual_column_tail (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (k : ℕ)
    (hMoment : Integrable (fun p => ‖(areaMonopoleLogitPhysicalEquiv B t).symm
      (u : AreaMonopoleOneBody B t) p‖^2 * |2 * Real.pi * p|^(2*k+1))
        (areaMonopoleLogitMeasure c)) :
    let v := x.F.D (frameRep (u : AreaMonopoleOneBody B t)) x.F.o
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : ℝ, 2 ≤ U →
      ‖v - areaMonopoleFockDualTrial B t u (Real.exp U) x.F.o‖ ≤ C*(2/(U-1))^k := by
  intro v
  obtain ⟨C,hC,hPr⟩ := ordinaryPrimal_tail B t u (2*k) hMoment
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun U hU => ?_⟩
  obtain ⟨hI,hB⟩ := hPr (U-1) (by linarith)
  let Q := fun r => areaMonopoleFockPrimalSupremum B t u (Real.exp r)
  have hQ : Q U ≤ ∫ r in Ioc (U-1) U, Q r := by
    have hb : IntegrableOn Q (Ioc (U-1) U) :=
      hI.mono_set fun _ h => h.1
    have hc : IntegrableOn (fun _ : ℝ => Q U) (Ioc (U-1) U) :=
      integrableOn_const (by simp)
    have h := setIntegral_mono_on hc hb measurableSet_Ioc
      (fun r hr => primal_exp_antitone B t u hr.2)
    have hVol : (volume : Measure ℝ).real (Ioc (U-1) U) = 1 := by
      rw [Measure.real, Real.volume_Ioc]
      ring_nf
      simp
    rw [setIntegral_const, hVol, one_smul] at h
    exact h
  have hQ' := hQ.trans ((setIntegral_mono_set hI
    (ae_of_all _ fun r => primal_exp_nonneg B t u r)
    (ae_of_all _ (show Ioc (U-1) U ⊆ Ioi (U-1) from fun _ h => h.1))).trans hB)
  have hsq : ‖v - areaMonopoleFockDualTrial B t u (Real.exp U) x.F.o‖^2 ≤
      C*(2/(U-1))^(2*k) := by
    have hId := areaMonopoleFockPrimalSupremum_eq B t u (Real.exp_pos U)
    exact (show _ ≤ Q U by
      unfold Q
      rw [hId]
      exact le_add_of_nonneg_right (by positivity)).trans hQ'
  have hU1 : 0 < U-1 := by linarith
  refine le_of_sq_le_sq ?_ (by positivity : 0 ≤ Real.sqrt C * (2/(U-1))^k)
  rw [mul_pow, Real.sq_sqrt hC, ← pow_mul, mul_comm k 2]
  exact hsq

/-- The ordinary subtracted relative tail in the manuscript's measure
`ds/s` is absolutely integrable and rapid in the original log parameter. -/
theorem ordinaryEntropy_relative_tail (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (k : ℕ)
    (hMoment : Integrable (fun p => ‖(areaMonopoleLogitPhysicalEquiv B t).symm
      (u : AreaMonopoleOneBody B t) p‖^2 * |2 * Real.pi * p|^(k+1))
        (areaMonopoleLogitMeasure c)) :
    let D := fun s => |(areaMonopoleFockPrimalSupremum B t u s - 1/(1+s))/s|
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : ℝ, 1 ≤ U →
      IntegrableOn D (Ioi (Real.exp U)) ∧ (∫ s in Ioi (Real.exp U), D s) ≤ C*(2/U)^k := by
  intro D
  obtain ⟨C,hC,hPr⟩ := ordinaryPrimal_tail B t u k hMoment
  refine ⟨C + k.factorial, add_nonneg hC (by positivity), fun U hU => ?_⟩
  obtain ⟨hI,hQ⟩ := hPr U hU
  let Q := fun r => areaMonopoleFockPrimalSupremum B t u (Real.exp r)
  let J := fun r => 1/(1+Real.exp r)
  change IntegrableOn Q (Ioi U) at hI
  change (∫ r in Ioi U, Q r) ≤ _ at hQ
  have hJ (r : ℝ) : J r = areaMonopoleFockResolventMultiplier (Real.exp r) 0 := by
    change 1/(1+Real.exp r) = _
    rw [resolventLogDate_eq, sub_zero, one_div]
  have hJ0 (r : ℝ) : 0 ≤ J r := by unfold J; positivity
  have hJI : IntegrableOn J (Ioi U) :=
    (areaResolvent_integral_tail 0 U).1.congr (ae_of_all _ fun r => (hJ r).symm)
  have hJT : (∫ r in Ioi U, J r) ≤ (k.factorial : ℝ)*(2/U)^k := by
    rw [show J = fun r => areaMonopoleFockResolventMultiplier (Real.exp r) 0 from funext hJ,
      (areaResolvent_integral_tail 0 U).2]
    have h := Real.log_le_sub_one_of_pos (x := 1+Real.exp (0-U)) (by positivity)
    simp only [zero_sub, add_sub_cancel_left] at h
    rw [zero_sub]
    exact h.trans ((Real.exp_le_exp.mpr (by linarith)).trans
      (exp_neg_le_invpow (zero_lt_one.trans_le hU) k))
  have hComp (r : ℝ) : Real.exp r • D (Real.exp r) = |Q r-J r| := by
    rw [smul_eq_mul]
    change Real.exp r * |(Q r-J r)/Real.exp r| = _
    rw [abs_div, abs_of_pos (Real.exp_pos r), mul_div_left_comm, div_self (Real.exp_pos r).ne', mul_one]
  refine ⟨(integrableOn_comp_exp_Ioi D U).mp ?_, ?_⟩
  · simpa only [IntegrableOn, hComp, Real.norm_eq_abs, Pi.sub_apply] using (hI.sub hJI).norm
  · rw [← integral_comp_exp_Ioi D U]
    simp_rw [hComp]
    have hM : (∫ r in Ioi U, |Q r-J r|) ≤ ∫ r in Ioi U, Q r+J r := by
      refine integral_mono ?_ (hI.add hJI) fun r => ?_
      · simpa only [IntegrableOn, Real.norm_eq_abs, Pi.sub_apply] using (hI.sub hJI).norm
      · have hQ0 : 0 ≤ Q r := primal_exp_nonneg B t u r
        simpa only [abs_of_nonneg hQ0, abs_of_nonneg (hJ0 r), Pi.add_apply] using abs_sub (Q r) (J r)
    refine hM.trans ?_
    rw [integral_add hI hJI, add_mul]
    exact add_le_add hQ hJT

end QG.Scalar.Measurements.Area.Resolvent
