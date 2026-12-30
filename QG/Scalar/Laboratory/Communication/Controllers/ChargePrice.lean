import QG.Canonical.LabTrials
import QG.Witness.Global
import QG.Recognition.JointDomains
import QG.Scalar.Laboratory.Controls.LabDiagonal
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

/-! From the true four-charge law to the mean and tail bill, at the
same centre for the actual and vacant physical columns. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ENNReal Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab QG.Canonical.Timing
open private QG.Scalar.Laboratory.controller_subpower from QG.Scalar.Laboratory.Controls.LabDiagonal
open private QG.Scalar.Fields.tubeRatio_subpower_const QG.Scalar.Fields.tubeRatio_subpower_mul
  QG.Scalar.Fields.tubeRatio_subpower_add
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private theorem physicalLaw_fst_nonneg (ρ : State x.H) :
    ∀ᵐ p ∂physicalLaw x ρ, 0 ≤ p.1 := by
  apply Measure.ae_sum_iff.mpr
  intro i
  filter_upwards [Recognition.coneAE x.C (ρ.vec i)] with p hp
  exact (norm_nonneg _).trans hp

/-- The physical square charge error pays the first moment and places
the Bochner mean inside the same norm ball. -/
theorem finiteCharge_fourMean_of_chargeError {ρ : State x.H} {p₀ : Four} {r : ℝ}
    (hr : 0 ≤ r) (h : chargeError x ρ p₀ r) :
    FiniteCharge x ρ ∧ ‖fourMean x ρ - p₀‖ ≤ r := by
  let μ := physicalLaw x ρ
  let _ : IsProbabilityMeasure μ := Witness.probabilityLaw ρ x.C.charge
  have hμ : μ.real Set.univ = 1 := by
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  let f (p : Four) := p - p₀
  have hf : Continuous f := continuous_id.sub continuous_const
  have hSq : (∫⁻ p, ENNReal.ofReal (‖f p‖^2) ∂μ) ≤ ENNReal.ofReal (r^2) := by
    unfold chargeError at h
    rw [Witness.trueCharges] at h
    exact h
  have hSqInt : Integrable (fun p => ‖f p‖^2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (hf.norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSq)
  have hSqBound : (∫ p, ‖f p‖^2 ∂μ) ≤ r^2 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hSqInt (ae_of_all _ fun _ => sq_nonneg _)] at hSq
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg r)).mp hSq
  have hLp : MemLp f 2 μ := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr hSqInt
  have hInt := hLp.integrable (by norm_num)
  have hCharge : FiniteCharge x ρ := by
    exact (hInt.add (integrable_const p₀)).congr
      (ae_of_all _ fun p => show p - p₀ + p₀ = p from sub_add_cancel p p₀)
  have hCauchy := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := fun p => ‖f p‖) (g := fun _ => (1 : ℝ)) (μ := μ)
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => zero_le_one)
    (by simpa only [ENNReal.ofReal_ofNat] using hLp.norm) (memLp_const 1)
  have hNormInt : (∫ p, ‖f p‖ ∂μ) ≤ Real.sqrt (∫ p, ‖f p‖^2 ∂μ) := by
    simpa only [mul_one, Real.rpow_two, one_pow, integral_const, hμ,
      one_smul, Real.one_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_one] using hCauchy
  refine ⟨hCharge, ?_⟩
  have he : (∫ p, f p ∂μ) = fourMean x ρ - p₀ := by
    rw [show f = (fun p : Four => p - p₀) from rfl, integral_sub hCharge (integrable_const p₀),
      integral_const, hμ, one_smul]
    rfl
  rw [← he]
  exact (norm_integral_le_integral_norm f).trans
    (hNormInt.trans ((Real.sqrt_le_sqrt hSqBound).trans_eq (Real.sqrt_sq hr)))

private theorem fourMean_fst_integral {ρ : State x.H} (h : FiniteCharge x ρ) :
    (∫ p, p.1 ∂physicalLaw x ρ) = (fourMean x ρ).1 :=
  (ContinuousLinearMap.fst ℝ ℝ Space3).integral_comp_comm h

private theorem physicalLaw_fst_integrable {ρ : State x.H} (h : FiniteCharge x ρ) :
    Integrable (fun p => p.1) (physicalLaw x ρ) :=
  (ContinuousLinearMap.fst ℝ ℝ Space3).integrable_comp h

/-- The energy mean is the time component of the actual joint
four-charge integral, read in the ordinary positive energy spectrum. -/
theorem mean_eq_of_finiteCharge {ρ : State x.H} (h : FiniteCharge x ρ) :
    ρ.mean x.D.energy = ENNReal.ofReal ((fourMean x ρ).1) := by
  rw [Witness.trueMean, ← Witness.energyMarginal]
  rw [lintegral_map (show Measurable (fun e : ℝ => ENNReal.ofReal e) from ENNReal.measurable_ofReal)
    measurable_fst]
  change (∫⁻ p, ENNReal.ofReal p.1 ∂physicalLaw x ρ) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (physicalLaw_fst_integrable h) (physicalLaw_fst_nonneg ρ),
    fourMean_fst_integral h]

theorem stateMean_eq_fourMean_of_finiteCharge {ρ : State x.H} (h : FiniteCharge x ρ) :
    stateMean ρ x.D.energy = (fourMean x ρ).1 := by
  rw [stateMean, mean_eq_of_finiteCharge h, ENNReal.toReal_ofReal]
  rw [← fourMean_fst_integral h]
  exact integral_nonneg_of_ae (physicalLaw_fst_nonneg ρ)

private theorem fourMean_fst_error {ρ : State x.H} {p₀ : Four} {r : ℝ}
    (h : ‖fourMean x ρ - p₀‖ ≤ r) : |(fourMean x ρ).1 - p₀.1| ≤ r := by
  have hFst := norm_fst_le (fourMean x ρ - p₀)
  exact (show |(fourMean x ρ).1 - p₀.1| ≤ ‖fourMean x ρ - p₀‖ by
    simpa only [Real.norm_eq_abs, Prod.fst_sub] using hFst).trans h

/-- The two exact four-charge means pay the signed time-component
difference between the actual output and the contemporaneous blank. -/
theorem fourMean_work_le_of_chargeErrors {ρ blank : State x.H} {p₀ : Four} {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hρ : chargeError x ρ p₀ r) (hb : chargeError x blank p₀ s) :
    |(fourMean x ρ - fourMean x blank).1| ≤ r + s := by
  have h₁ := fourMean_fst_error (finiteCharge_fourMean_of_chargeError hr hρ).2
  have h₂ := fourMean_fst_error (finiteCharge_fourMean_of_chargeError hs hb).2
  change |(fourMean x ρ).1 - (fourMean x blank).1| ≤ r + s
  exact (abs_sub_le _ p₀.1 _).trans (add_le_add h₁ (by rwa [abs_sub_comm]))

/-- One scale tail suffices for the comparison with the centre plus
the largest admitted tolerance. -/
theorem eventually_baseMass_add_one_le :
    ∀ᶠ j : ℕ in atTop, baseMass j + 1 ≤ (physicalS j)^(0.05 : ℝ) := by
  have hj : subpower atTop physicalS (fun j => (j : ℝ)) 0 :=
    QG.Scalar.Laboratory.controller_subpower id (fun j => by dsimp only [id]; omega)
  have hSlow : subpower atTop physicalS (fun j => 4780 * ((j : ℝ) + 2) + 1) 0 :=
    QG.Scalar.Fields.tubeRatio_subpower_add
      (QG.Scalar.Fields.tubeRatio_subpower_mul (QG.Scalar.Fields.tubeRatio_subpower_const 4780)
        (QG.Scalar.Fields.tubeRatio_subpower_add hj (QG.Scalar.Fields.tubeRatio_subpower_const 2)))
      (QG.Scalar.Fields.tubeRatio_subpower_const 1)
  filter_upwards [hSlow 0.05 (by norm_num)] with j h
  have h₁ : 1 ≤ (j : ℝ) + Real.sqrt 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) j, (Real.le_sqrt (by norm_num) (by norm_num)).mpr
      (by norm_num : (1 : ℝ)^2 ≤ 2)]
  have h₂ : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hCarrier : carrier j ≤ (j : ℝ) + 2 := by
    unfold carrier
    calc
      _ ≤ ((j : ℝ) + Real.sqrt 2)^(1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num)
      _ ≤ _ := by rw [Real.rpow_one]; linarith
  change 4780 * carrier j + 1 ≤ _
  refine (add_le_add (mul_le_mul_of_nonneg_left hCarrier (by norm_num : (0 : ℝ) ≤ 4780))
    (le_refl (1 : ℝ))).trans ?_
  simpa only [zero_add, abs_of_nonneg (by positivity : 0 ≤ 4780 * ((j : ℝ)+2)+1)] using h

private theorem energy_tail_le_of_fourMean {ρ : State x.H} (h : FiniteCharge x ρ)
    {T d : ℝ} (hT : 0 < T) (hMean : (fourMean x ρ).1 ≤ T * d) :
    probability ρ (x.D.energy.P (Set.Ioi T)) ≤ d := by
  let μ := physicalLaw x ρ
  let _ : IsProbabilityMeasure μ := Witness.probabilityLaw ρ x.C.charge
  rw [probability, x.C.energy _ measurableSet_Ioi, Witness.readProjection _ _ (measurable_fst measurableSet_Ioi),
    Complex.ofReal_re]
  change μ.real (Prod.fst ⁻¹' Set.Ioi T) ≤ d
  apply le_of_mul_le_mul_left _ hT
  calc
    _ ≤ T * μ.real {p : Four | T ≤ p.1} := by
      apply mul_le_mul_of_nonneg_left _ hT.le
      exact measureReal_mono fun p hp => show T ≤ p.1 from le_of_lt (show T < p.1 from hp)
    _ ≤ ∫ p, p.1 ∂μ :=
      mul_meas_ge_le_integral_of_nonneg (physicalLaw_fst_nonneg ρ) (physicalLaw_fst_integrable h) T
    _ ≤ _ := by rw [fourMean_fst_integral h]; exact hMean

/-- Small square charge errors for both outputs prove the laboratory
price on the same actual state and same blank. -/
theorem prices_of_chargeError {j : ℕ} {ε : ℝ} {ρ blank : State x.H}
    (hScale : baseMass j + 1 ≤ (physicalS j)^(0.05 : ℝ)) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hρ : chargeError x ρ (c.mass*baseMass j, 0) (ε/4*c.mass))
    (hb : chargeError x blank (c.mass*baseMass j, 0) (ε/4*c.mass)) :
    Prices x j ε blank ρ := by
  let S := physicalS j
  have hS : 0 < S := by unfold S physicalS; positivity
  have hc : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have hε : 0 ≤ ε/4*c.mass := by positivity
  obtain ⟨hFinite, hClose⟩ := finiteCharge_fourMean_of_chargeError hε hρ
  obtain ⟨hBlank, _⟩ := finiteCharge_fourMean_of_chargeError hε hb
  have hTime : |(fourMean x ρ).1 - c.mass*baseMass j| ≤ ε/4*c.mass :=
    fourMean_fst_error hClose
  have hMean : (fourMean x ρ).1 ≤ c.mass*S^(0.05 : ℝ) := by
    calc
      _ ≤ c.mass*baseMass j + ε/4*c.mass := by linarith [(abs_le.mp hTime).2]
      _ ≤ c.mass*(baseMass j+1) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hScale hc.le
  have hε' : ε/4*c.mass ≤ ε*c.mass := by nlinarith
  refine ⟨hρ.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε hε' 2)), ?_,
    ⟨?_, by positivity⟩, ?_⟩
  · rw [stateMean_eq_fourMean_of_finiteCharge hFinite, stateMean_eq_fourMean_of_finiteCharge hBlank]
    exact (fourMean_work_le_of_chargeErrors hε hε hρ hb).trans (by nlinarith)
  · rw [mean_eq_of_finiteCharge hFinite]
    exact ENNReal.ofReal_le_ofReal hMean
  · apply energy_tail_le_of_fourMean hFinite (by positivity : 0 < c.mass*S^(0.1 : ℝ))
    rw [mul_assoc, ← Real.rpow_add hS, show (0.1 : ℝ) + (-0.05) = 0.05 by norm_num]
    exact hMean

/-- The price tail is independent of both state presentations and of
the tolerance in the full interval from zero to one. -/
theorem eventually_prices_of_chargeErrors (x : Realized c) :
    ∀ᶠ j : ℕ in atTop, ∀ {ε : ℝ} {ρ blank : State x.H}, 0 ≤ ε → ε ≤ 1 →
      chargeError x ρ (c.mass*baseMass j, 0) (ε/4*c.mass) →
      chargeError x blank (c.mass*baseMass j, 0) (ε/4*c.mass) →
      Prices x j ε blank ρ :=
  eventually_baseMass_add_one_le.mono fun _ hj _ _ _ hε₀ hε₁ hρ hb =>
    prices_of_chargeError hj hε₀ hε₁ hρ hb

end QG.Scalar.Measurements.Laboratory
