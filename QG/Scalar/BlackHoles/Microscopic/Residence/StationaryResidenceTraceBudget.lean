import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryResidenceBudget
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryUpperResidence

/-! The ordinary zero-word exponential pays the first-zero trace tolerance at
the exact upper-residence cutoff. The strict-history mean is the input. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw

namespace QG.Scalar.Microscopic

/-- A polynomial count of possible first-zero slots and the stationary
one-level exponential together pay the squared norm budget times any
fixed inverse power of the dyadic scale. -/
theorem eventually_stationaryResidenceTrace_scale {decay : ℝ} (hdecay : 0 < decay)
    (p q : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ s : IdleLaw.Setting, s.1 = j → r s.1 / 3 ≤ s.2.1 →
      ∀ initial : ℕ, ((initial + 1 : ℕ) : ℝ) ≤ r s.1 ^ p →
      0 < stationaryResidenceThreshold (r s.1) / 8 ∧
        ((initial + 1 : ℕ) : ℝ) * Real.exp (-decay * length₂ s) ≤
          (stationaryResidenceThreshold (r s.1) / 8) * r s.1 ^ (-q) := by
  have hR : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hx := Real.tendsto_log_atTop.comp hR
  have hlogSmall := hx.eventually (Real.isLittleO_log_id_atTop.bound
    (show 0 < decay / 16 by positivity))
  filter_upwards [hx.eventually_ge_atTop 1, hx.eventually_ge_atTop (2 * Real.log 3),
    hx.eventually_ge_atTop (8 * (p + q + Real.log 32) / decay), hlogSmall] with
    j hlog hlog₃ hlarge hsmall s hs hmass initial hslots
  let R := r j
  let x := Real.log R
  have hR₀ : 0 < R := by unfold R r; positivity
  have hx₀ : 0 < x := zero_lt_one.trans_le hlog
  have hhalf : x / 2 ≤ Real.log s.2.1 := by
    have h := Real.log_le_log (div_pos hR₀ (by norm_num : (0 : ℝ) < 3))
      (show R / 3 ≤ s.2.1 by simpa only [hs] using hmass)
    rw [Real.log_div hR₀.ne' (by norm_num)] at h
    linarith only [h, show 2 * Real.log 3 ≤ x from hlog₃]
  have hL : x ^ 2 / 4 ≤ length₂ s := by
    unfold length₂
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ x / 2) hhalf 2
    nlinarith only [h]
  have hsmall' : Real.log x ≤ (decay / 16) * x := by
    change ‖Real.log x‖ ≤ decay / 16 * ‖x‖ at hsmall
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg (show 1 ≤ x from hlog)
    rwa [Real.norm_of_nonneg hlogx, Real.norm_of_nonneg hx₀.le] at hsmall
  have hcost : (p + q) * x + Real.log 32 ≤ decay * x ^ 2 / 8 := by
    have h₁ : 8 * (p + q + Real.log 32) / decay ≤ x := hlarge
    have h₂ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hdecay).mp h₁) hx₀.le
    have h₃ : Real.log 32 ≤ Real.log 32 * x :=
      le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) hlog
    nlinarith only [h₂, h₃]
  have hlogCost : 2 * (Real.log x * x) ≤ decay * x ^ 2 / 8 := by
    have h := mul_le_mul_of_nonneg_right hsmall' hx₀.le
    nlinarith only [h]
  rw [hs] at hslots ⊢
  have ht : stationaryResidenceThreshold R / 8 =
      Real.exp (-(2 * (Real.log x * x))) / 32 := by
    calc
      _ = (R ^ (-Real.log x)) ^ (2 : ℕ) / 32 := by
        unfold stationaryResidenceThreshold x
        ring
      _ = _ := by
        rw [Real.rpow_def_of_pos hR₀, ← Real.exp_nat_mul]
        norm_num
        exact mul_comm x (Real.log x)
  refine ⟨by rw [ht]; positivity, ?_⟩
  calc
    _ ≤ R ^ p * Real.exp (-decay * length₂ s) :=
      mul_le_mul_of_nonneg_right hslots (Real.exp_nonneg _)
    _ = Real.exp (p * x - decay * length₂ s) := by
      rw [Real.rpow_def_of_pos hR₀, ← Real.exp_add]
      congr 1
      change Real.log R * p + (-decay * length₂ s) = p * Real.log R - decay * length₂ s
      ring
    _ ≤ Real.exp (-q * x - 2 * (Real.log x * x) - Real.log 32) := by
      apply Real.exp_le_exp.mpr
      have hscale := mul_le_mul_of_nonneg_left hL hdecay.le
      nlinarith only [hcost, hlogCost, hscale]
    _ = _ := by
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 32), ht,
        Real.rpow_def_of_pos hR₀, div_mul_eq_mul_div, ← Real.exp_add]
      congr 1
      congr 1
      change -q * x - 2 * (Real.log x * x) = -(2 * (Real.log x * x)) + x * -q
      ring

/-- Markov's bound for the lower-mixer normalized trace at a fixed fraction and inverse power
of the upper-residence threshold. Integrability includes a.e. measurability. -/
theorem eventually_stationaryResidenceTrace_budget_power {decay : ℝ} (hdecay : 0 < decay)
    {fraction : ℝ} (hfraction : 0 < fraction) (p k q : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ s : IdleLaw.Setting, s.1 = j → r s.1 / 3 ≤ s.2.1 →
      ∀ initial : ℕ, ((initial + 1 : ℕ) : ℝ) ≤ r s.1 ^ p →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (normalizedTrace : Ω → ℝ), 0 ≤ᵐ[μ] normalizedTrace → Integrable normalizedTrace μ →
      (∫ z, normalizedTrace z ∂μ) ≤
        ((initial + 1 : ℕ) : ℝ) * Real.exp (-decay * length₂ s) →
      μ {z | r s.1 ^ (-k) * (fraction * stationaryResidenceThreshold (r s.1)) / 8 < normalizedTrace z} ≤
        ENNReal.ofReal (r s.1 ^ (-q)) := by
  have hR : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [eventually_stationaryResidenceTrace_scale hdecay p (q + k + 1),
    hR.eventually_ge_atTop fraction⁻¹] with
    j hj hRlarge s hs hmass initial hslots Ω mΩ μ hμ normalizedTrace htrace hint hmean
  obtain ⟨ht, hscale⟩ := hj s hs hmass initial hslots
  have hRpos : 0 < r s.1 := by unfold r; positivity
  have hInv : (r s.1)⁻¹ ≤ fraction := by
    rw [inv_le_comm₀ hRpos hfraction, hs]
    exact hRlarge
  have hpow : r s.1 ^ (-(q + k + 1)) ≤ (r s.1 ^ (-q) * r s.1 ^ (-k)) * fraction := by
    rw [show -(q + k + 1) = (-q + -k) + -1 by ring,
      Real.rpow_add hRpos, Real.rpow_add hRpos (-q) (-k), Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left hInv (by positivity)
  have hScale : ((initial + 1 : ℕ) : ℝ) * Real.exp (-decay * length₂ s) ≤
      (r s.1 ^ (-k) * (fraction * stationaryResidenceThreshold (r s.1)) / 8) * r s.1 ^ (-q) := calc
    _ ≤ (stationaryResidenceThreshold (r s.1) / 8) * r s.1 ^ (-(q + k + 1)) := hscale
    _ ≤ (stationaryResidenceThreshold (r s.1) / 8) * ((r s.1 ^ (-q) * r s.1 ^ (-k)) * fraction) :=
      mul_le_mul_of_nonneg_left hpow ht.le
    _ = _ := by ring
  have hT : 0 < r s.1 ^ (-k) * (fraction * stationaryResidenceThreshold (r s.1)) / 8 := by
    simp only [mul_div_assoc]
    exact mul_pos (Real.rpow_pos_of_pos hRpos _) (mul_pos hfraction ht)
  calc
    μ {z | r s.1 ^ (-k) * (fraction * stationaryResidenceThreshold (r s.1)) / 8 < normalizedTrace z} ≤
        μ {z | r s.1 ^ (-k) * (fraction * stationaryResidenceThreshold (r s.1)) / 8 ≤ normalizedTrace z} := by
      apply measure_mono
      intro z hz
      change r s.1 ^ (-k) * (fraction * stationaryResidenceThreshold (r s.1)) / 8 < normalizedTrace z at hz
      exact le_of_lt hz
    _ ≤ _ := (mixerTestFailure_le_of_integral htrace hint hT hmean).trans
      (ENNReal.ofReal_le_ofReal ((div_le_iff₀ hT).mpr (by simpa only [mul_comm] using hScale)))

/-- Markov's bound at a fixed positive fraction of the
upper-residence threshold. -/
theorem eventually_stationaryResidenceTrace_budget_scaled {decay : ℝ} (hdecay : 0 < decay)
    {fraction : ℝ} (hfraction : 0 < fraction) (p q : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ s : IdleLaw.Setting, s.1 = j → r s.1 / 3 ≤ s.2.1 →
      ∀ initial : ℕ, ((initial + 1 : ℕ) : ℝ) ≤ r s.1 ^ p →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (normalizedTrace : Ω → ℝ), 0 ≤ᵐ[μ] normalizedTrace → Integrable normalizedTrace μ →
      (∫ z, normalizedTrace z ∂μ) ≤
        ((initial + 1 : ℕ) : ℝ) * Real.exp (-decay * length₂ s) →
      μ {z | fraction * stationaryResidenceThreshold (r s.1) / 8 < normalizedTrace z} ≤
        ENNReal.ofReal (r s.1 ^ (-q)) := by
  simpa only [neg_zero, Real.rpow_zero, one_mul] using
    eventually_stationaryResidenceTrace_budget_power hdecay hfraction p 0 q

/-- Markov's bound for the lower-mixer normalized trace at the literal
upper-residence threshold. Integrability includes a.e. measurability. -/
theorem eventually_stationaryResidenceTrace_budget {decay : ℝ} (hdecay : 0 < decay)
    (p q : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ s : IdleLaw.Setting, s.1 = j → r s.1 / 3 ≤ s.2.1 →
      ∀ initial : ℕ, ((initial + 1 : ℕ) : ℝ) ≤ r s.1 ^ p →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (normalizedTrace : Ω → ℝ), 0 ≤ᵐ[μ] normalizedTrace → Integrable normalizedTrace μ →
      (∫ z, normalizedTrace z ∂μ) ≤
        ((initial + 1 : ℕ) : ℝ) * Real.exp (-decay * length₂ s) →
      μ {z | stationaryResidenceThreshold (r s.1) / 8 < normalizedTrace z} ≤
        ENNReal.ofReal (r s.1 ^ (-q)) := by
  simpa only [one_mul] using eventually_stationaryResidenceTrace_budget_scaled hdecay
    (fraction := 1) (by norm_num) p q

/-- Instantiation with the live key and the actual rounded opening entry.
The first-zero mean on the given lower-mixer law is supplied by the
physical history estimate. -/
theorem eventually_stationaryResidenceTrace_entry_budget_power_uniform
    {c : Constants} {x : Realized c}
    (C a : ℝ) (ha : 0 < a) {decay : ℝ} (hdecay : 0 < decay)
    {fraction : ℝ} (hfraction : 0 < fraction) (k q : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
        (B : QG.Canonical.BH.System w f J F), ∀ l : QG.Canonical.BH.IdleLaw.Live B, l.val.1 = j →
      ∀ d : Mesh l.val, d.C ≤ C → a ≤ d.x₀ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (normalizedTrace : Ω → ℝ), 0 ≤ᵐ[μ] normalizedTrace → Integrable normalizedTrace μ →
      (∫ z, normalizedTrace z ∂μ) ≤
        (((QG.Canonical.BH.IdleLaw.entry d B) + 1 : ℕ) : ℝ) *
          Real.exp (-decay * length₂ l.val) →
      μ {z | r l.val.1 ^ (-k) * (fraction * stationaryResidenceThreshold (r l.val.1)) / 8 < normalizedTrace z} ≤
        ENNReal.ofReal (r l.val.1 ^ (-q)) := by
  filter_upwards [eventually_stationaryResidenceTrace_budget_power hdecay hfraction 3 k q,
    StationaryUpperResidence.eventually_entry_cutoff_growth_uniform x C a ha
      (show (0 : ℝ) < 1 by norm_num)] with j hj hentry w f J F B l hl d hCd had
  have hmass : r l.val.1 / 3 ≤ l.val.2.1 := by
    have h := l.property.2.1.1
    change 0.45 * r l.val.1 ≤ l.val.2.1 at h
    have hR : 0 ≤ r l.val.1 := by unfold r; positivity
    linarith only [h, hR]
  have hslots := hentry B l hl d hCd had
  intro Ω mΩ μ hμ normalizedTrace htrace hint hmean
  exact hj l.val hl hmass (QG.Canonical.BH.IdleLaw.entry d B)
    (by simpa only [hl, show (2 : ℝ) + 1 = 3 by norm_num] using hslots)
    μ normalizedTrace htrace hint hmean

/-- Trace bound on the specified physical entry. -/
theorem eventually_stationaryResidenceTrace_entry_budget_power
    {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    (C a : ℝ) (ha : 0 < a) {decay : ℝ} (hdecay : 0 < decay)
    {fraction : ℝ} (hfraction : 0 < fraction) (k q : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ l : QG.Canonical.BH.IdleLaw.Live B, l.val.1 = j →
      ∀ d : Mesh l.val, d.C ≤ C → a ≤ d.x₀ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (normalizedTrace : Ω → ℝ), 0 ≤ᵐ[μ] normalizedTrace → Integrable normalizedTrace μ →
      (∫ z, normalizedTrace z ∂μ) ≤
        (((QG.Canonical.BH.IdleLaw.entry d B) + 1 : ℕ) : ℝ) *
          Real.exp (-decay * length₂ l.val) →
      μ {z | r l.val.1 ^ (-k) * (fraction * stationaryResidenceThreshold (r l.val.1)) / 8 < normalizedTrace z} ≤
        ENNReal.ofReal (r l.val.1 ^ (-q)) :=
  (eventually_stationaryResidenceTrace_entry_budget_power_uniform (x := x) C a ha
    hdecay hfraction k q).mono fun _ h => h B

/-- Instantiation with the live key and the actual rounded opening entry.
The first-zero mean on the given lower-mixer law is supplied by the
physical history estimate. -/
theorem eventually_stationaryResidenceTrace_entry_budget_scaled
    {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    (C a : ℝ) (ha : 0 < a) {decay : ℝ} (hdecay : 0 < decay)
    {fraction : ℝ} (hfraction : 0 < fraction) (q : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ l : QG.Canonical.BH.IdleLaw.Live B, l.val.1 = j →
      ∀ d : Mesh l.val, d.C ≤ C → a ≤ d.x₀ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (normalizedTrace : Ω → ℝ), 0 ≤ᵐ[μ] normalizedTrace → Integrable normalizedTrace μ →
      (∫ z, normalizedTrace z ∂μ) ≤
        (((QG.Canonical.BH.IdleLaw.entry d B) + 1 : ℕ) : ℝ) *
          Real.exp (-decay * length₂ l.val) →
      μ {z | fraction * stationaryResidenceThreshold (r l.val.1) / 8 < normalizedTrace z} ≤
        ENNReal.ofReal (r l.val.1 ^ (-q)) := by
  simpa only [neg_zero, Real.rpow_zero, one_mul] using
    eventually_stationaryResidenceTrace_entry_budget_power (B := B) C a ha hdecay hfraction 0 q

/-- Instantiation with the live key and the actual rounded opening entry.
The first-zero mean on the given lower-mixer law is supplied by the
physical history estimate. -/
theorem eventually_stationaryResidenceTrace_entry_budget
    {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    (C a : ℝ) (ha : 0 < a) {decay : ℝ} (hdecay : 0 < decay) (q : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ l : QG.Canonical.BH.IdleLaw.Live B, l.val.1 = j →
      ∀ d : Mesh l.val, d.C ≤ C → a ≤ d.x₀ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (normalizedTrace : Ω → ℝ), 0 ≤ᵐ[μ] normalizedTrace → Integrable normalizedTrace μ →
      (∫ z, normalizedTrace z ∂μ) ≤
        (((QG.Canonical.BH.IdleLaw.entry d B) + 1 : ℕ) : ℝ) *
          Real.exp (-decay * length₂ l.val) →
      μ {z | stationaryResidenceThreshold (r l.val.1) / 8 < normalizedTrace z} ≤
        ENNReal.ofReal (r l.val.1 ^ (-q)) := by
  simpa only [one_mul] using eventually_stationaryResidenceTrace_entry_budget_scaled
    (B := B) C a ha hdecay (fraction := 1) (by norm_num) q

end QG.Scalar.Microscopic
