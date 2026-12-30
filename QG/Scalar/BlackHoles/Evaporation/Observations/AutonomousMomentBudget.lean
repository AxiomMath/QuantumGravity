import QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentTransport
import QG.Scalar.BlackHoles.Microscopic.Residence.CavityTraceComparison
import QG.Scalar.BlackHoles.Records.Histories.ThermalContactCovariance
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Moments.Variance

/-! Quantitative conditional moment estimates for the original stationary
word law in Volume V, `sp:V:walk-drift` and `sp:V:statmom`. -/

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (Mesh Gates transition index main lowRange spacing conditional traceLaw)
open QG.Scalar.Microscopic

namespace QG.Scalar.Evaporation.AutonomousMomentBudget

open AutonomousMomentTransport TerminalWalkScore
open private words mem_words sum_words_one paths mem_paths sum_paths_one sourceLevel levelAt_stationary transitionMean_const projectedInnovation_scale expectation_const
  from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentTransport
open private transition_nonneg from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalWalkScore
open private cavityFrequency cavityTransmission thermalParameter thermalParameter_bounds
  cavityFrequency_pos cavityTransmission_bounds conditional_eq_geometric wordOn wordOnEquiv wordOn_apply
  from QG.Scalar.BlackHoles.Microscopic.Residence.CavityThermalTrace
open private occupationBox from QG.Scalar.BlackHoles.Microscopic.Residence.CavityCapacity
open private index_eq_cavity_sum from QG.Scalar.BlackHoles.Microscopic.Residence.CavityTraceComparison

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

/-- Cardinal of the strictly positive original transition words at a
stationary level. -/
def wordSupportCard (g : Gates F d) (m : ℕ) : ℕ := (words g m).card

/-- An ordinary level's support embeds in the finite cavity occupation box. -/
theorem wordSupportCard_le_occupationBox (g : Gates F d) {m : ℕ}
    (hm : m ∈ stationaryUsed d) (hband : main d m ∨ lowRange d m) :
    wordSupportCard g m ≤ (m + 1) ^ (g.slots.I m).card := by
  let I := g.slots.I m
  have hI : ∀ i ∈ I, 0 < i.2 := fun i hi => ((g.slots.bands m i).mp hi).1
  let e : ↥(words g m) ↪ CavityWords I m :=
    ⟨fun a => ⟨a.val, (stationaryTransition_ordinary hband ((mem_words g hm a.val).mp a.property)).2,
      (stationaryTransition_charge ((mem_words g hm a.val).mp a.property)).1⟩,
      fun a b h => Subtype.ext (congrArg (fun w : CavityWords I m => w.val) h)⟩
  have h := Fintype.card_le_of_injective ((occupationBox hI) ∘ e)
    ((occupationBox hI).injective.comp e.injective)
  simpa [wordSupportCard] using h

private theorem transition_le_one (g : Gates F d) {m : ℕ} (hm : m ∈ stationaryUsed d)
    {a : IdleLaw.Word} (ha : a ∈ words g m) : transition g m a ≤ 1 := by
  rw [← sum_words_one g hm]
  exact Finset.single_le_sum (fun b _ => transition_nonneg g m b) ha

private theorem surprisal_nonneg (g : Gates F d) {m : ℕ} (hm : m ∈ stationaryUsed d)
    {a : IdleLaw.Word} (ha : a ∈ words g m) : 0 ≤ -Real.log (transition g m a) :=
  neg_nonneg.mpr (Real.log_nonpos (transition_nonneg g m a) (transition_le_one g hm ha))

/-- Finite-support surprisal estimate for the unfloored transition
probabilities, including equality at the tail threshold. -/
theorem transition_surprisal_tail (g : Gates F d) {m : ℕ} (hm : m ∈ stationaryUsed d) (v : ℝ) :
    transitionMean g m (fun a => if v ≤ -Real.log (transition g m a) then (1 : ℝ) else 0) ≤
      (wordSupportCard g m : ℝ) * Real.exp (-v) := by
  unfold transitionMean wordSupportCard
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro a ha
  by_cases hv : v ≤ -Real.log (transition g m a)
  · have hp := (mem_words g hm a).mp ha
    have h := Real.exp_le_exp.mpr (show Real.log (transition g m a) ≤ -v by linarith)
    simpa [hv, smul_eq_mul, Real.exp_log hp] using h
  · simp [hv, (Real.exp_pos _).le]

private theorem power_le_exp_half {k : ℕ} (hk : 0 < k) {u : ℝ} (hu : 0 ≤ u) :
    u ^ k ≤ (2 * (k : ℝ)) ^ k * Real.exp (u / 2) := by
  have hkn : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  let A : ℝ := 2 * k
  have hA : 0 < A := by unfold A; positivity
  have h : u ≤ A * Real.exp (u / A) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u / A)) hA.le
    have he : A * (u / A) = u := by field_simp
    rw [mul_add, he, mul_one] at h
    linarith
  have hpow := pow_le_pow_left₀ hu h k
  rw [mul_pow, ← Real.exp_nat_mul] at hpow
  have he : (k : ℝ) * (u / A) = u / 2 := by
    unfold A
    field_simp
  rwa [he] at hpow

/-- The weighted logarithmic moment on the large-surprisal tail decays
exponentially, with the cardinal of the actual positive support. -/
theorem transition_surprisal_power_tail (g : Gates F d) {m : ℕ} (hm : m ∈ stationaryUsed d)
    {k : ℕ} (hk : 0 < k) (v : ℝ) :
    transitionMean g m (fun a =>
      if v ≤ -Real.log (transition g m a) then (-Real.log (transition g m a)) ^ k else 0) ≤
      (wordSupportCard g m : ℝ) * ((2 * (k : ℝ)) ^ k * Real.exp (-v / 2)) := by
  unfold transitionMean wordSupportCard
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro a ha
  let u := -Real.log (transition g m a)
  have hu : 0 ≤ u := surprisal_nonneg g hm ha
  change transition g m a * (if v ≤ u then u ^ k else 0) ≤ _
  split_ifs with hv
  · have hp := (mem_words g hm a).mp ha
    have he : Real.exp (-u) = transition g m a := by simp [u, Real.exp_log hp]
    calc
      _ ≤ transition g m a * ((2 * (k : ℝ)) ^ k * Real.exp (u / 2)) :=
        mul_le_mul_of_nonneg_left (power_le_exp_half hk hu) hp.le
      _ = (2 * (k : ℝ)) ^ k * Real.exp (-u / 2) := by
        rw [← he, mul_left_comm, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  · rw [mul_zero]
    positivity

/-- The reference unfloored product at the center of the stationary inverse-temperature
mixture. -/
def frozenWordWeight (g : Gates F d) (m : ℕ) (a : IdleLaw.Word) : ℝ :=
  conditional g m (2 * d.rate * IdleLaw.mass s m) a

private theorem frozenTemperature_pos (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m) :
    0 < 2 * d.rate * IdleLaw.mass s m :=
  mul_pos (mul_pos (by norm_num) d.allowed.2.2.2.2.1.1) (mul_pos (Nat.cast_pos.mpr hm) hs)

/-- The one-bin geometric ratio at the stationary reference temperature. -/
def frozenBinRatio (g : Gates F d) (m : ℕ) (i : g.slots.I m) : ℝ :=
  thermalParameter (cavityFrequency g.slots m i) (cavityTransmission g.slots F m i)
    (2 * d.rate * IdleLaw.mass s m)

/-- Exact positive-temperature product form on the canonical occupation coordinates. The
same one-mode ratio can be used in the moment formulas. -/
theorem frozenWordWeight_eq_geometric (g : Gates F d) (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    {a : IdleLaw.Word} (ha : IdleLaw.part a (g.slots.I m)) :
    frozenWordWeight g m a = ∏ i : g.slots.I m,
      QG.Scalar.Records.geometricOccupationWeight (frozenBinRatio g m i) (a i.val) :=
  conditional_eq_geometric g hs hm (frozenTemperature_pos (d := d) hs hm) ha

/-- The original traces and their Gaussian mixture are pointwise close
by the published total trace bound, with its unhalved factor of two. -/
theorem transition_gaussianWordMass_error (g : Gates F d) {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : traceLaw g m δ) (a : IdleLaw.Word) :
    |transition g m a - gaussianWordMass g m a| ≤ 2 * δ := by
  unfold traceLaw at h
  simp_rw [← gaussianWordMass_eq_canonical] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    ((ENNReal.le_tsum a).trans h)

/-- The relative good-window estimate follows once the centered Gaussian
mixture has the supplied pointwise comparison with the frozen word law
and the window has a positive lower bound on frozen word probabilities. -/
theorem relativeWordLaw_of_stationary_trace (g : Gates F d) (hs : 0 < spacing s)
    {m : ℕ} (hm : 0 < m) (hband : main d m ∨ lowRange d m) {b δ : ℝ}
    (hb : 0 < b) (hδ : 0 < δ)
    (hmin : ∀ i ∈ g.slots.I m, δ ≤ IdleLaw.mass s m * IdleLaw.mass s i.2)
    {a : IdleLaw.Word} {qmin ε : ℝ} (hfloor : 0 < qmin) (hq : qmin ≤ frozenWordWeight g m a)
    (hmix : |gaussianWordMass g m a - frozenWordWeight g m a| ≤ ε * frozenWordWeight g m a) :
    |transition g m a - frozenWordWeight g m a| ≤
      (ε + 2 * cavityTraceBudget g m b δ / qmin) * frozenWordWeight g m a := by
  let B := cavityTraceBudget g m b δ
  have hbase : 0 ≤ 1 - Real.exp (-(b * δ)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb.le hδ.le)))
  have hB : 0 ≤ B := by unfold B cavityTraceBudget; positivity
  have ht := transition_gaussianWordMass_error g hB
    (stationaryCavity_traceLaw g hs hm hband hb hδ hmin) a
  have hfloor' : 2 * B ≤ (2 * B / qmin) * frozenWordWeight g m a := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hfloor]
    exact mul_le_mul_of_nonneg_left hq (by positivity)
  exact (abs_sub_le _ (gaussianWordMass g m a) _).trans (by
    have h := add_le_add (ht.trans hfloor') hmix
    simpa only [add_mul, add_comm] using h)

/-- On a positive relative window a relative probability error of at
most one half controls the log probability error. -/
theorem relativeWordLaw_surprisal {p q ε : ℝ} (hq : 0 < q)
    (hε : ε ≤ 1 / 2) (h : |p - q| ≤ ε * q) :
    0 < p ∧ |-Real.log p - (-Real.log q)| ≤ 2 * ε := by
  have hε₀ : 0 ≤ ε := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) hq
  have hqHalf : q / 2 ≤ p := by linarith [(abs_le.mp h).1, mul_le_mul_of_nonneg_right hε hq.le]
  have hp : 0 < p := (half_pos hq).trans_le hqHalf
  have hu : Real.log p - Real.log q ≤ ε := by
    rw [← Real.log_div hp.ne' hq.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hp hq)).trans ?_
    rw [div_sub_one hq.ne', div_le_iff₀ hq]
    exact (abs_le.mp h).2
  have hl : Real.log q - Real.log p ≤ 2 * ε := by
    rw [← Real.log_div hq.ne' hp.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hq hp)).trans ?_
    rw [div_sub_one hp.ne', div_le_iff₀ hp]
    have hc := mul_le_mul_of_nonneg_left hqHalf (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε₀)
    linarith [(abs_le.mp h).1]
  refine ⟨hp, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith


private theorem frozenBinRatio_pos_lt_one (g : Gates F d) (hs : 0 < spacing s) {m : ℕ}
    (hm : 0 < m) (i : g.slots.I m) : 0 < frozenBinRatio g m i ∧ frozenBinRatio g m i < 1 := by
  have hω := cavityFrequency_pos g.slots hs m i
  have htemp := frozenTemperature_pos (d := d) hs hm
  have hT₀ : 0 < cavityTransmission g.slots F m i := by
    unfold cavityTransmission
    exact (QG.Scalar.Barriers.transmission_bounds F i.val.1.high
      (mul_pos (mul_pos (Nat.cast_pos.mpr hm) hs) hω)).1
  have hN : 0 < cavityTransmission g.slots F m i /
      (Real.exp ((2 * d.rate * IdleLaw.mass s m) * cavityFrequency g.slots m i) - 1) :=
    div_pos hT₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos htemp hω)))
  exact ⟨by unfold frozenBinRatio thermalParameter; positivity,
    (thermalParameter_bounds hω hT₀.le htemp).2⟩

/-- The geometric covariance formula on one actual stationary bin, in the signed
debit/surprisal coordinates of the autonomous projection. -/
theorem frozenBin_projectedVariance (g : Gates F d) (hs : 0 < spacing s) {m : ℕ}
    (hm : 0 < m) (i : g.slots.I m) (row : Fin 2 → ℝ) :
    let q := frozenBinRatio g m i
    let μ := q / (1 - q)
    QG.Scalar.Records.occupationProjectedVariance
      (QG.Scalar.Records.geometricOccupationWeight q)
      (-row 0 * IdleLaw.mass s i.val.2) (row 1) =
      μ * (1 + μ) * (-row 0 * IdleLaw.mass s i.val.2 + row 1 * Real.log (1 + μ⁻¹)) ^ 2 :=
  QG.Scalar.Records.geometricOccupation_projectedVariance
    (frozenBinRatio_pos_lt_one g hs hm i).1 (frozenBinRatio_pos_lt_one g hs hm i).2 _ _

/-- The uncentered scalar projection, with surprisal evaluated under the
displayed law. Both the reference and the original law use the same debit. -/
def rawProjection (s : IdleLaw.Setting) (row : Fin 2 → ℝ) (p : IdleLaw.Word → ℝ)
    (a : IdleLaw.Word) : ℝ :=
  row 0 * (-(index a : ℝ) * spacing s) + row 1 * (-Real.log (p a))


/-- One affine contribution of the frozen geometric reference, using
the actual stationary oscillator frequency and the projected score row. -/
def frozenLaneProjection (g : Gates F d) (m : ℕ) (row : Fin 2 → ℝ)
    (i : g.slots.I m) (n : ℕ) : ℝ :=
  row 1 * (-Real.log (1 - frozenBinRatio g m i)) +
    (-row 0 * IdleLaw.mass s i.val.2 + row 1 * (-Real.log (frozenBinRatio g m i))) * n

theorem frozenProjection_eq_laneSum (g : Gates F d) (hs : 0 < spacing s) {m : ℕ}
    (hm : 0 < m) (row : Fin 2 → ℝ) {a : IdleLaw.Word} (ha : IdleLaw.part a (g.slots.I m)) :
    rawProjection s row (frozenWordWeight g m) a =
      ∑ i : g.slots.I m, frozenLaneProjection g m row i (a i.val) := by
  have hlog (i : g.slots.I m) :
      Real.log (QG.Scalar.Records.geometricOccupationWeight (frozenBinRatio g m i) (a i.val)) =
        Real.log (1 - frozenBinRatio g m i) + Real.log (frozenBinRatio g m i) * (a i.val : ℝ) := by
    obtain ⟨hq₀, hq₁⟩ := frozenBinRatio_pos_lt_one g hs hm i
    rw [QG.Scalar.Records.geometricOccupationWeight,
      Real.log_mul (sub_pos.mpr hq₁).ne' (pow_ne_zero _ hq₀.ne'), Real.log_pow, mul_comm]
  have hnonzero : ∀ i ∈ (Finset.univ : Finset ↥(g.slots.I m)),
      QG.Scalar.Records.geometricOccupationWeight (frozenBinRatio g m i) (a i.val) ≠ 0 := by
    intro i _
    obtain ⟨hq₀, hq₁⟩ := frozenBinRatio_pos_lt_one g hs hm i
    exact mul_ne_zero (sub_pos.mpr hq₁).ne' (pow_ne_zero _ hq₀.ne')
  rw [rawProjection, frozenWordWeight_eq_geometric g hs hm ha, Real.log_prod hnonzero,
    index_eq_cavity_sum ha]
  simp only [hlog, Nat.cast_sum, Nat.cast_mul, frozenLaneProjection, ← Finset.sum_neg_distrib,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold IdleLaw.mass
  ring

private def frozenSuccess (g : Gates F d) (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    (i : g.slots.I m) : unitInterval :=
  ⟨1 - frozenBinRatio g m i, sub_nonneg.mpr (frozenBinRatio_pos_lt_one g hs hm i).2.le,
    sub_le_self _ (frozenBinRatio_pos_lt_one g hs hm i).1.le⟩

/-- The independent full natural-occupation law for the frozen reference
of this actual stationary contact. -/
def frozenOccupationMeasure (g : Gates F d) (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m) :
    Measure ((g.slots.I m) → ℕ) :=
  Measure.pi fun i => geometricMeasure (frozenSuccess g hs hm i)

/-- Each occupation vector has the frozen weight of its canonical word. -/
theorem frozenOccupationMeasure_real_singleton (g : Gates F d) (hs : 0 < spacing s)
    {m : ℕ} (hm : 0 < m) (a : (g.slots.I m) → ℕ) :
    (frozenOccupationMeasure g hs hm).real {a} = frozenWordWeight g m (wordOn (g.slots.I m) a) := by
  have ha : IdleLaw.part (wordOn (g.slots.I m) a) (g.slots.I m) :=
    (wordOnEquiv (g.slots.I m) a).property
  rw [frozenWordWeight_eq_geometric g hs hm ha, frozenOccupationMeasure, measureReal_def,
    Measure.pi_singleton, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  have hp₀ : frozenSuccess g hs hm i ≠ 0 := by
    intro h
    exact (sub_pos.mpr (frozenBinRatio_pos_lt_one g hs hm i).2).ne'
      (congrArg (fun p : unitInterval => (p : ℝ)) h)
  change (geometricMeasure (frozenSuccess g hs hm i)).real {a i} = _
  rw [geometricMeasure_real_singleton hp₀, wordOn_apply]
  change (1 - (1 - frozenBinRatio g m i)) ^ a i * (1 - frozenBinRatio g m i) = _
  rw [show 1 - (1 - frozenBinRatio g m i) = frozenBinRatio g m i by ring,
    QG.Scalar.Records.geometricOccupationWeight, mul_comm]

private theorem geometricLane_moments {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (p : unitInterval) (hp : (p : ℝ) = 1 - q) (A C : ℝ) :
    let μ := q / (1 - q)
    MemLp (fun n : ℕ => A + C * n) 2 (geometricMeasure p) ∧
    (∫ n : ℕ, A + C * n ∂geometricMeasure p) = A + C * μ ∧
    Var[fun n : ℕ => A + C * n; geometricMeasure p] = C ^ 2 * (μ * (1 + μ)) := by
  let μ := q / (1 - q)
  have hp₀ : p ≠ 0 := by
    intro h
    have hz := congrArg (fun p : unitInterval => (p : ℝ)) h
    exact (sub_pos.mpr hq₁).ne' (hp.symm.trans hz)
  have hw (n : ℕ) : (1 - p : ℝ) ^ n * p = QG.Scalar.Records.geometricOccupationWeight q n := by
    rw [hp, show 1 - (1 - q) = q by ring, QG.Scalar.Records.geometricOccupationWeight, mul_comm]
  obtain ⟨h₁, h₂⟩ := QG.Scalar.Records.geometricOccupation_number_moments hq₀ hq₁
  have hn : MemLp (fun n : ℕ => (n : ℝ)) 2 (geometricMeasure p) := by
    refine (memLp_two_iff_integrable_sq (measurable_from_nat).aestronglyMeasurable).mpr ?_
    rw [integrable_geometricMeasure_iff hp₀]
    simp only [hw, Real.norm_of_nonneg (sq_nonneg _)]
    simpa only [mul_comm] using h₂.summable
  have hmean : (∫ n : ℕ, (n : ℝ) ∂geometricMeasure p) = μ := by
    rw [integral_geometricMeasure hp₀]
    simpa only [hw, smul_eq_mul, mul_comm] using h₁.tsum_eq
  have hsecond : (∫ n : ℕ, (n : ℝ) ^ 2 ∂geometricMeasure p) = μ + 2 * μ ^ 2 := by
    rw [integral_geometricMeasure hp₀]
    simpa only [hw, smul_eq_mul, mul_comm] using h₂.tsum_eq
  have hvar : Var[fun n : ℕ => (n : ℝ); geometricMeasure p] = μ * (1 + μ) := by
    rw [variance_eq_sub hn, hmean]
    change (∫ n : ℕ, (n : ℝ) ^ 2 ∂geometricMeasure p) - μ ^ 2 = μ * (1 + μ)
    rw [hsecond]
    ring
  refine ⟨(memLp_const A).add (hn.const_mul C), ?_, ?_⟩
  · rw [integral_add (integrable_const A) ((hn.integrable (by norm_num)).const_mul C),
      integral_const, integral_const_mul, hmean]
    simp [μ]
  · rw [variance_const_add (measurable_from_nat).aestronglyMeasurable,
      variance_const_mul, hvar]

/-- Exact mean and covariance of the frozen word projection under the independent
occupation product. The word map is the canonical coordinate embedding and uses all natural
occupations. -/
theorem frozenProjection_product_moments (g : Gates F d) (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    (row : Fin 2 → ℝ) :
    let P := frozenOccupationMeasure g hs hm
    let X (a : (g.slots.I m) → ℕ) := rawProjection s row (frozenWordWeight g m) (wordOn (g.slots.I m) a)
    let μ (i : g.slots.I m) := frozenBinRatio g m i / (1 - frozenBinRatio g m i)
    let C (i : g.slots.I m) := -row 0 * IdleLaw.mass s i.val.2 + row 1 * (-Real.log (frozenBinRatio g m i))
    Integrable X P ∧
    ((∫ a, X a ∂P) = ∑ i : ↥(g.slots.I m),
      (row 1 * (-Real.log (1 - frozenBinRatio g m i)) + C i * μ i)) ∧
    Var[X; P] = ∑ i : ↥(g.slots.I m), C i ^ 2 * (μ i * (1 + μ i)) := by
  let I := g.slots.I m
  let P (i : I) := geometricMeasure (frozenSuccess g hs hm i)
  let X (a : I → ℕ) := rawProjection s row (frozenWordWeight g m) (wordOn I a)
  let μ (i : I) := frozenBinRatio g m i / (1 - frozenBinRatio g m i)
  let C (i : I) := -row 0 * IdleLaw.mass s i.val.2 + row 1 * (-Real.log (frozenBinRatio g m i))
  have hx : X = ∑ i : I, (fun a : I → ℕ => frozenLaneProjection g m row i (a i)) := by
    funext a
    rw [Finset.sum_apply]
    have ha : IdleLaw.part (wordOn I a) I := (wordOnEquiv I a).property
    exact (frozenProjection_eq_laneSum g hs hm row ha).trans
      (Finset.sum_congr rfl (fun i _ => congrArg (frozenLaneProjection g m row i) (wordOn_apply a i)))
  have hline (i : I) := geometricLane_moments (frozenBinRatio_pos_lt_one g hs hm i).1
    (frozenBinRatio_pos_lt_one g hs hm i).2 (frozenSuccess g hs hm i) rfl
    (row 1 * (-Real.log (1 - frozenBinRatio g m i)))
    (-row 0 * IdleLaw.mass s i.val.2 + row 1 * (-Real.log (frozenBinRatio g m i)))
  have hI (i : I) : MemLp (frozenLaneProjection g m row i) 2 (P i) := (hline i).1
  have hcomp (i : I) : Integrable (fun a : I → ℕ => frozenLaneProjection g m row i (a i))
      (Measure.pi P) :=
    ((hI i).comp_measurePreserving (measurePreserving_eval P i)).integrable (by norm_num)
  change Integrable X (Measure.pi P) ∧
    ((∫ a, X a ∂Measure.pi P) = ∑ i : I,
      (row 1 * (-Real.log (1 - frozenBinRatio g m i)) + C i * μ i)) ∧
    Var[X; Measure.pi P] = ∑ i : I, C i ^ 2 * (μ i * (1 + μ i))
  rw [hx]
  refine ⟨?_, ?_, ?_⟩
  · have hsum : (∑ i : I, fun a : I → ℕ => frozenLaneProjection g m row i (a i)) =
        (fun a : I → ℕ => ∑ i : I, frozenLaneProjection g m row i (a i)) := by
      funext a
      rw [Finset.sum_apply]
    rw [hsum]
    exact integrable_finsetSum Finset.univ (fun i _ => hcomp i)
  · simp_rw [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => hcomp i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_comp_eval (hI i).aestronglyMeasurable]
    exact (hline i).2.1
  · rw [variance_sum_pi hI]
    exact Finset.sum_congr rfl (fun i _ => (hline i).2.2)

/-- Deterministic bound on the magnitude of the projected debit allowed by
the positive-transition charge rule. -/
def debitBound (s : IdleLaw.Setting) (m : ℕ) (row : Fin 2 → ℝ) : ℝ :=
  |row 0| * ((m : ℝ) * spacing s)

private theorem rawProjection_abs_le (g : Gates F d) (hs : 0 ≤ spacing s) {m : ℕ}
    (hm : m ∈ stationaryUsed d) {a : IdleLaw.Word} (ha : a ∈ words g m) (row : Fin 2 → ℝ) :
    |rawProjection s row (transition g m) a| ≤
      debitBound s m row + |row 1| * (-Real.log (transition g m a)) := by
  refine (abs_add_le _ _).trans ?_
  have hdebit : |-(index a : ℝ) * spacing s| = (index a : ℝ) * spacing s := by
    rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hs]
  rw [abs_mul, hdebit, abs_mul, abs_of_nonneg (surprisal_nonneg g hm ha)]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (stationaryTransition_charge
    ((mem_words g hm a).mp ha)).1) hs

/-- Cost of a bad-word event for a raw moment, splitting at a chosen
surprisal cutoff. The mass of the bad event is charged separately. -/
def projectionTailBudget (g : Gates F d) (m : ℕ) (row : Fin 2 → ℝ) (k : ℕ)
    (cutoff badMass : ℝ) : ℝ :=
  (debitBound s m row + |row 1| * cutoff) ^ k * badMass +
    (debitBound s m row + |row 1|) ^ k *
      ((wordSupportCard g m : ℝ) * ((2 * (k : ℝ)) ^ k * Real.exp (-cutoff / 2)))

/-- Large-word events under the unfloored law can be controlled by their
mass and the exact finite-support logarithmic tail. -/
theorem rawProjection_bad_moment_le (g : Gates F d) (hs : 0 ≤ spacing s) {m : ℕ}
    (hm : m ∈ stationaryUsed d) (row : Fin 2 → ℝ) (good : Finset IdleLaw.Word)
    {k : ℕ} (hk : 0 < k) {v badMass : ℝ} (hv : 1 ≤ v)
    (hbad : transitionMean g m (fun a => if a ∉ good then (1 : ℝ) else 0) ≤ badMass) :
    transitionMean g m (fun a => if a ∉ good then |rawProjection s row (transition g m) a| ^ k else 0) ≤
      projectionTailBudget g m row k v badMass := by
  let A := debitBound s m row
  let B := |row 1|
  let U (a : IdleLaw.Word) := -Real.log (transition g m a)
  have hA : 0 ≤ A := by unfold A debitBound; positivity
  have hB : 0 ≤ B := abs_nonneg _
  let C := (A + B * v) ^ k
  let D := (A + B) ^ k
  have hC : 0 ≤ C := pow_nonneg (add_nonneg hA (mul_nonneg hB (by linarith))) _
  have hD : 0 ≤ D := pow_nonneg (add_nonneg hA hB) _
  calc
    _ ≤ ∑ a ∈ words g m, transition g m a *
      (C * (if a ∉ good then 1 else 0) + D * (if v ≤ U a then U a ^ k else 0)) := by
        unfold transitionMean
        apply Finset.sum_le_sum
        intro a ha
        apply mul_le_mul_of_nonneg_left _ (transition_nonneg g m a)
        have hx := rawProjection_abs_le g hs hm ha row
        change |rawProjection s row (transition g m) a| ≤ A + B * U a at hx
        have hU := surprisal_nonneg g hm ha
        by_cases hgood : a ∈ good
        · simp only [hgood, not_true_eq_false, ite_false, mul_zero, zero_add]
          positivity
        · simp only [hgood, not_false_eq_true, ite_true, mul_one]
          by_cases htail : v ≤ U a
          · rw [ite_eq_left htail]
            have hbig : A + B * U a ≤ (A + B) * U a := by
              rw [add_mul]
              exact add_le_add_left (le_mul_of_one_le_right hA (hv.trans htail)) _
            have hp := pow_le_pow_left₀ (abs_nonneg _) (hx.trans hbig) k
            rw [mul_pow] at hp
            exact hp.trans (le_add_of_nonneg_left hC)
          · rw [ite_eq_right htail, mul_zero, add_zero]
            exact pow_le_pow_left₀ (abs_nonneg _) (hx.trans
              (add_le_add_right (mul_le_mul_of_nonneg_left (le_of_not_ge htail) hB) A)) k
    _ = C * transitionMean g m (fun a => if a ∉ good then (1 : ℝ) else 0) +
        D * transitionMean g m (fun a => if v ≤ U a then U a ^ k else 0) := by
      simp only [transitionMean, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro a _ <;> ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hbad hC)
      (mul_le_mul_of_nonneg_left (transition_surprisal_power_tail g hm hk v) hD)

private theorem weighted_window_error {α : Type*} (G : Finset α) (p q x y : α → ℝ)
    {ε M δ : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hp : ∀ a ∈ G, 0 ≤ p a) (hp₁ : ∑ a ∈ G, p a ≤ 1)
    (hq₁ : ∑ a ∈ G, q a ≤ 1)
    (hrel : ∀ a ∈ G, |p a - q a| ≤ ε * q a)
    (hy : ∀ a ∈ G, |y a| ≤ M) (hxy : ∀ a ∈ G, |x a - y a| ≤ δ) :
    |(∑ a ∈ G, p a * x a) - ∑ a ∈ G, q a * y a| ≤ ε * M + δ := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ G, (ε * M * q a + δ * p a) := by
      apply Finset.sum_le_sum
      intro a ha
      rw [show p a * x a - q a * y a = (p a - q a) * y a + p a * (x a - y a) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hp a ha)]
      have hre := mul_le_mul (hrel a ha) (hy a ha) (abs_nonneg _) (le_trans (abs_nonneg _) (hrel a ha))
      have hxe := mul_le_mul_of_nonneg_left (hxy a ha) (hp a ha)
      exact (add_le_add hre hxe).trans_eq (by ring)
    _ = ε * M * (∑ a ∈ G, q a) + δ * ∑ a ∈ G, p a := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
      have hq' := mul_le_mul_of_nonneg_left hq₁ (mul_nonneg hε hM)
      have hp' := mul_le_mul_of_nonneg_left hp₁ hδ
      linarith


private theorem frozenWordWeight_sum_le_one (g : Gates F d) (hs : 0 < spacing s) {m : ℕ}
    (hm : 0 < m) (G : Finset IdleLaw.Word) : ∑ a ∈ G, frozenWordWeight g m a ≤ 1 := by
  have h := ENNReal.sum_le_tsum (f := ENNReal.ofReal ∘ frozenWordWeight g m) G
  change ∑ a ∈ G, ENNReal.ofReal (frozenWordWeight g m a) ≤ ∑' a, ENNReal.ofReal (frozenWordWeight g m a) at h
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => show 0 ≤ frozenWordWeight g m a from
      conditional_nonneg g hs hm _ a),
    show (∑' a, ENNReal.ofReal (frozenWordWeight g m a)) = 1
      from conditional_ofReal_tsum_one g hs hm _, ← ENNReal.ofReal_one] at h
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h

/-- On the relative good window the first two raw projected moments
transfer to the frozen law, and the actual third absolute moment is
bounded by its window cap. -/
theorem goodWindow_projection_moments (g : Gates F d) (hs : 0 < spacing s) {m : ℕ}
    (hm₀ : 0 < m) (hm : m ∈ stationaryUsed d) (row : Fin 2 → ℝ) (G : Finset IdleLaw.Word)
    {ε M : ℝ} (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hM : 0 ≤ M)
    (hq : ∀ a ∈ G, 0 < frozenWordWeight g m a)
    (hrel : ∀ a ∈ G, |transition g m a - frozenWordWeight g m a| ≤ ε * frozenWordWeight g m a)
    (hcap : ∀ a ∈ G, |rawProjection s row (frozenWordWeight g m) a| ≤ M) :
    let p := transition g m
    let q := frozenWordWeight g m
    let x := rawProjection s row p
    let y := rawProjection s row q
    let Δ := 2 * ε * |row 1|
    |(∑ a ∈ G, p a * x a) - ∑ a ∈ G, q a * y a| ≤ ε * M + Δ ∧
    |(∑ a ∈ G, p a * x a ^ 2) - ∑ a ∈ G, q a * y a ^ 2| ≤ ε * M ^ 2 + Δ * (2 * M + Δ) ∧
    (∑ a ∈ G, p a * |x a| ^ 3) ≤ (M + Δ) ^ 3 := by
  let p := transition g m
  let q := frozenWordWeight g m
  let x := rawProjection s row p
  let y := rawProjection s row q
  let Δ := 2 * ε * |row 1|
  have hΔ : 0 ≤ Δ := by unfold Δ; positivity
  have hpos (a : IdleLaw.Word) (ha : a ∈ G) :=
    relativeWordLaw_surprisal (hq a ha) hε (hrel a ha)
  have hsub : G ⊆ words g m := fun a ha => (mem_words g hm a).mpr (hpos a ha).1
  have hp₁ : ∑ a ∈ G, p a ≤ 1 := by
    rw [← sum_words_one g hm]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => transition_nonneg g m a)
  have hq₁ := frozenWordWeight_sum_le_one g hs hm₀ G
  have hxy (a : IdleLaw.Word) (ha : a ∈ G) : |x a - y a| ≤ Δ := by
    rw [show x a - y a = row 1 * (-Real.log (p a) - (-Real.log (q a))) by
      unfold x y rawProjection; ring, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hpos a ha).2 (abs_nonneg _)).trans_eq (by unfold Δ; ring)
  have hx (a : IdleLaw.Word) (ha : a ∈ G) : |x a| ≤ M + Δ := calc
    _ = |(x a - y a) + y a| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (by linarith only [hxy a ha, hcap a ha])
  have hsquare (a : IdleLaw.Word) (ha : a ∈ G) : |x a ^ 2 - y a ^ 2| ≤ Δ * (2 * M + Δ) := by
    rw [show x a ^ 2 - y a ^ 2 = (x a - y a) * (x a + y a) by ring, abs_mul]
    exact mul_le_mul (hxy a ha) ((abs_add_le _ _).trans (by linarith only [hx a ha, hcap a ha]))
      (abs_nonneg _) hΔ
  refine ⟨weighted_window_error G p q x y hε₀ hM hΔ (fun a _ => transition_nonneg g m a)
    hp₁ hq₁ hrel hcap hxy, weighted_window_error G p q (fun a => x a ^ 2) (fun a => y a ^ 2)
    hε₀ (sq_nonneg M) (by positivity) (fun a _ => transition_nonneg g m a) hp₁ hq₁ hrel
      (fun a ha => by rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcap a ha) _)
      hsquare, ?_⟩
  calc
    _ ≤ ∑ a ∈ G, p a * (M + Δ) ^ 3 := Finset.sum_le_sum fun a ha =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hx a ha) _) (transition_nonneg g m a)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left (by positivity) hp₁

/-- The exact one-step mean in the deterministic transported row. -/
def projectionMean (g : Gates F d) (m : ℕ) (row : Fin 2 → ℝ) : ℝ :=
  transitionMean g m (rawProjection s row (transition g m))

private theorem projectedInnovation_eq_raw (g : Gates F d) (m : ℕ) (row : Fin 2 → ℝ)
    (a : IdleLaw.Word) :
    projectedInnovation g row m a = rawProjection s row (transition g m) a - projectionMean g m row := by
  have h (b : IdleLaw.Word) : row 0 * increment g m b 0 + row 1 * increment g m b 1 =
      rawProjection s row (transition g m) b := by
    simp [increment, rawProjection, show (1 : Fin 2) ≠ 0 by decide]
  simp only [projectedInnovation, projectionMean, h]

/-- The exact raw-second-moment formula for the same conditional variance
used in the characteristic-function transport. -/
theorem projectionVariance_eq (g : Gates F d) {m : ℕ} (hm : m ∈ stationaryUsed d)
    (row : Fin 2 → ℝ) :
    transitionMean g m (fun a => projectedInnovation g row m a ^ 2) =
      transitionMean g m (fun a => rawProjection s row (transition g m) a ^ 2) -
        projectionMean g m row ^ 2 := by
  let p := transition g m
  let x := rawProjection s row p
  let μ := projectionMean g m row
  simp only [projectedInnovation_eq_raw]
  have he (a : IdleLaw.Word) : (x a - μ) ^ 2 = x a ^ 2 - 2 * μ * x a + μ ^ 2 := by ring
  change transitionMean g m (fun a => (x a - μ) ^ 2) = _
  simp only [he, transitionMean, smul_eq_mul, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hCross : (∑ a ∈ words g m, p a * (2 * μ * x a)) = 2 * μ * μ := by
    change _ = 2 * μ * (∑ a ∈ words g m, p a * x a)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hCross, ← Finset.sum_mul, sum_words_one g hm, one_mul]
  ring

private theorem transitionMean_partition (g : Gates F d) (m : ℕ) {G : Finset IdleLaw.Word}
    (hG : G ⊆ words g m) (f : IdleLaw.Word → ℝ) :
    transitionMean g m f = (∑ a ∈ G, transition g m a * f a) +
      transitionMean g m (fun a => if a ∉ G then f a else 0) := by
  unfold transitionMean
  simp only [smul_eq_mul, mul_ite, mul_zero, ← Finset.sum_filter]
  rw [show (words g m).filter (fun a => a ∉ G) = words g m \ G by ext a; simp [and_comm]]
  rw [add_comm, Finset.sum_sdiff hG]

private theorem transitionMean_abs_le (g : Gates F d) (m : ℕ) (f : IdleLaw.Word → ℝ) :
    |transitionMean g m f| ≤ transitionMean g m (fun a => |f a|) := by
  simp only [transitionMean, smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_of_nonneg (transition_nonneg g m a)]


private theorem rawMoment_comparison (g : Gates F d) (hs : 0 ≤ spacing s) {m : ℕ}
    (hm : m ∈ stationaryUsed d) (row : Fin 2 → ℝ) {G : Finset IdleLaw.Word}
    (hG : G ⊆ words g m) (f : IdleLaw.Word → ℝ) {k : ℕ} (hk : 0 < k)
    (hf : ∀ a, |f a| = |rawProjection s row (transition g m) a| ^ k)
    {v badMass : ℝ} (hv : 1 ≤ v)
    (hbad : transitionMean g m (fun a => if a ∉ G then (1 : ℝ) else 0) ≤ badMass)
    (qWindow ref : ℝ) {windowError refTail : ℝ}
    (hWindow : |(∑ a ∈ G, transition g m a * f a) - qWindow| ≤ windowError)
    (hRef : |qWindow - ref| ≤ refTail) :
    |transitionMean g m f - ref| ≤ windowError + projectionTailBudget g m row k v badMass + refTail := by
  have htail := rawProjection_bad_moment_le g hs hm row G hk hv hbad
  have h := transitionMean_abs_le g m (fun a => if a ∉ G then f a else 0)
  simp only [apply_ite, abs_zero, hf] at h
  have hsplit := transitionMean_partition g m hG f
  let pWindow := ∑ a ∈ G, transition g m a * f a
  have hdist : |transitionMean g m f - pWindow| ≤ projectionTailBudget g m row k v badMass := by
    unfold pWindow
    rw [hsplit, add_sub_cancel_left]
    exact h.trans htail
  have htotal := (abs_sub_le _ pWindow _).trans
    (add_le_add hdist ((abs_sub_le pWindow qWindow ref).trans (add_le_add hWindow hRef)))
  linarith only [htotal]

private theorem projectedInnovation_third_le (g : Gates F d) {m : ℕ} (hm : m ∈ stationaryUsed d)
    (row : Fin 2 → ℝ) :
    transitionMean g m (fun a => |projectedInnovation g row m a| ^ 3) ≤
      4 * (transitionMean g m (fun a => |rawProjection s row (transition g m) a| ^ 3) +
        |projectionMean g m row| ^ 3) := by
  let μ := projectionMean g m row
  let x := rawProjection s row (transition g m)
  calc
    _ ≤ transitionMean g m (fun a => 4 * (|x a| ^ 3 + |μ| ^ 3)) := by
      unfold transitionMean
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (transition_nonneg g m a)
      dsimp only
      rw [projectedInnovation_eq_raw]
      change |x a - μ| ^ 3 ≤ 4 * (|x a| ^ 3 + |μ| ^ 3)
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) _).trans (by
        nlinarith only [mul_nonneg (add_nonneg (abs_nonneg (x a)) (abs_nonneg μ))
          (sq_nonneg (|x a| - |μ|))])
    _ = _ := by
      simp only [transitionMean, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      have hc : (∑ a ∈ words g m, transition g m a * (4 * |μ| ^ 3)) = 4 * |μ| ^ 3 := by
        rw [← Finset.sum_mul, sum_words_one g hm, one_mul]
      rw [hc]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      ring

/-- One-contact version of the drift/covariance transfer. The center and
second raw moment refer to the full frozen product, with its two omitted
window contributions supplied explicitly. The actual tails are charged
using only the cardinal of its positive support and the exceptional mass. -/
theorem stationary_projection_moments (g : Gates F d) (hs : 0 < spacing s)
    {m : ℕ} (hm₀ : 0 < m) (hm : m ∈ stationaryUsed d) (row : Fin 2 → ℝ)
    (G : Finset IdleLaw.Word) {ε M v badMass : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hM : 0 ≤ M) (hv : 1 ≤ v)
    (hq : ∀ a ∈ G, 0 < frozenWordWeight g m a)
    (hrel : ∀ a ∈ G, |transition g m a - frozenWordWeight g m a| ≤ ε * frozenWordWeight g m a)
    (hcap : ∀ a ∈ G, |rawProjection s row (frozenWordWeight g m) a| ≤ M)
    (hbad : transitionMean g m (fun a => if a ∉ G then (1 : ℝ) else 0) ≤ badMass)
    (refMean refSecond refTail₁ refTail₂ : ℝ)
    (hRef₁ : |(∑ a ∈ G, frozenWordWeight g m a * rawProjection s row (frozenWordWeight g m) a) -
      refMean| ≤ refTail₁)
    (hRef₂ : |(∑ a ∈ G, frozenWordWeight g m a * rawProjection s row (frozenWordWeight g m) a ^ 2) -
      refSecond| ≤ refTail₂) :
    let Δ := 2 * ε * |row 1|
    let e₁ := ε * M + Δ + projectionTailBudget g m row 1 v badMass + refTail₁
    let e₂ := ε * M ^ 2 + Δ * (2 * M + Δ) + projectionTailBudget g m row 2 v badMass + refTail₂
    |projectionMean g m row - refMean| ≤ e₁ ∧
    |transitionMean g m (fun a => projectedInnovation g row m a ^ 2) - (refSecond - refMean ^ 2)| ≤
      e₂ + e₁ * (2 * |refMean| + e₁) ∧
    transitionMean g m (fun a => |projectedInnovation g row m a| ^ 3) ≤
      4 * ((M + Δ) ^ 3 + projectionTailBudget g m row 3 v badMass + (|refMean| + e₁) ^ 3) := by
  let Δ := 2 * ε * |row 1|
  let e₁ := ε * M + Δ + projectionTailBudget g m row 1 v badMass + refTail₁
  let e₂ := ε * M ^ 2 + Δ * (2 * M + Δ) + projectionTailBudget g m row 2 v badMass + refTail₂
  let x := rawProjection s row (transition g m)
  let μ := projectionMean g m row
  have hsub : G ⊆ words g m := fun a ha =>
    (mem_words g hm a).mpr (relativeWordLaw_surprisal (hq a ha) hε (hrel a ha)).1
  obtain ⟨h₁, h₂, h₃⟩ := goodWindow_projection_moments g hs hm₀ hm row G hε₀ hε hM hq hrel hcap
  have hm₁ : |μ - refMean| ≤ e₁ :=
    rawMoment_comparison g hs.le hm row hsub x (show 0 < 1 by decide)
      (fun a => (pow_one |x a|).symm) hv hbad _ _ h₁ hRef₁
  have hm₂ : |transitionMean g m (fun a => x a ^ 2) - refSecond| ≤ e₂ :=
    rawMoment_comparison g hs.le hm row hsub (fun a => x a ^ 2) (show 0 < 2 by decide)
      (fun a => by rw [abs_pow]) hv hbad _ _ h₂ hRef₂
  have hm₃ : transitionMean g m (fun a => |x a| ^ 3) ≤
      (M + Δ) ^ 3 + projectionTailBudget g m row 3 v badMass := by
    rw [transitionMean_partition g m hsub]
    exact add_le_add h₃ (rawProjection_bad_moment_le g hs.le hm row G (by decide : 0 < 3) hv hbad)
  have hμ : |μ| ≤ |refMean| + e₁ := calc
    _ = |(μ - refMean) + refMean| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (by linarith only [hm₁])
  have hμ₂ : |μ ^ 2 - refMean ^ 2| ≤ e₁ * (2 * |refMean| + e₁) := by
    rw [show μ ^ 2 - refMean ^ 2 = (μ - refMean) * (μ + refMean) by ring, abs_mul]
    exact mul_le_mul hm₁ ((abs_add_le _ _).trans (by linarith only [hμ])) (abs_nonneg _)
      ((abs_nonneg _).trans hm₁)
  refine ⟨hm₁, ?_, ?_⟩
  · rw [projectionVariance_eq g hm]
    change |(transitionMean g m (fun a => x a ^ 2) - μ ^ 2) - (refSecond - refMean ^ 2)| ≤ _
    rw [show (transitionMean g m (fun a => x a ^ 2) - μ ^ 2) - (refSecond - refMean ^ 2) =
      (transitionMean g m (fun a => x a ^ 2) - refSecond) - (μ ^ 2 - refMean ^ 2) by ring]
    exact (abs_sub _ _).trans (add_le_add hm₂ hμ₂)
  · exact (projectedInnovation_third_le g hm row).trans (mul_le_mul_of_nonneg_left
      (add_le_add hm₃ (pow_le_pow_left₀ (abs_nonneg _) hμ _)) (by norm_num))

/-- The two path-averaged stochastic charges and the deterministic charge
in the actual transport budget. They allow reached-level errors without
assuming the deterministic reference orbit equals the path. -/
def integratedThird (H : StationaryDomain d) (g : Gates F d) (row : ℕ → Fin 2 → ℝ) (n m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, expectation H g n m (fun w =>
    transitionMean g (sourceLevel m j w) (fun a => |projectedInnovation g (row j) (sourceLevel m j w) a| ^ 3))

def integratedVarianceError (H : StationaryDomain d) (g : Gates F d) (row : ℕ → Fin 2 → ℝ)
    (n m : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, expectation H g n m (fun w =>
    |transitionMean g (sourceLevel m j w) (fun a => projectedInnovation g (row j) (sourceLevel m j w) a ^ 2) -
      v j|)

theorem transportBudget_eq_integrated (H : StationaryDomain d) (g : Gates F d) (row : ℕ → Fin 2 → ℝ)
    (n m : ℕ) (hm : m ∈ stationaryUsed d) (v : ℕ → ℝ) :
    transportBudget H g row n m v =
      4 * integratedThird H g row n m + integratedVarianceError H g row n m v / 2 +
        ∑ j ∈ Finset.range n, (v j) ^ 2 := by
  unfold transportBudget integratedThird integratedVarianceError expectation
  simp only [smul_eq_mul, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hconstant : (∑ w ∈ paths H g n m, pathWeight g n m w * v j ^ 2) = v j ^ 2 := by
    rw [← Finset.sum_mul, sum_paths_one H g n m hm, one_mul]
  conv_rhs => rw [← hconstant]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  ring


private theorem integrated_mono (H : StationaryDomain d) (g : Gates F d) (n m : ℕ)
    (hm : m ∈ stationaryUsed d) {f k : ℕ → ℕ → ℝ}
    (hle : ∀ j < n, ∀ l ≤ m, l ∈ stationaryUsed d → f j l ≤ k j l) :
    (∑ j ∈ Finset.range n, expectation H g n m (fun w => f j (sourceLevel m j w))) ≤
      ∑ j ∈ Finset.range n, expectation H g n m (fun w => k j (sourceLevel m j w)) := by
  apply Finset.sum_le_sum
  intro j hj
  have hjn := Finset.mem_range.mp hj
  simp only [expectation, smul_eq_mul]
  apply Finset.sum_le_sum
  intro w hw
  have h := levelAt_stationary H g hm hjn.le ((mem_paths H g hm w).mp hw)
  rw [sourceLevel, dite_eq_left hjn]
  exact mul_le_mul_of_nonneg_left (hle j hjn _ h.2 h.1) (pathWeight_nonneg g n m w)

/-- Local conditional moment estimates transfer along the actual orbit.
The frozen covariance can vary with the source level, and its difference
from the deterministic transported variance is charged in expectation. -/
theorem integratedMoments_le (H : StationaryDomain d) (g : Gates F d) (row : ℕ → Fin 2 → ℝ)
    (n m : ℕ) (hm : m ∈ stationaryUsed d) (v : ℕ → ℝ) (third refVariance varError : ℕ → ℕ → ℝ)
    (h₃ : ∀ j < n, ∀ l ≤ m, l ∈ stationaryUsed d →
      transitionMean g l (fun a => |projectedInnovation g (row j) l a| ^ 3) ≤ third j l)
    (h₂ : ∀ j < n, ∀ l ≤ m, l ∈ stationaryUsed d →
      |transitionMean g l (fun a => projectedInnovation g (row j) l a ^ 2) - refVariance j l| ≤
        varError j l) :
    integratedThird H g row n m ≤
      ∑ j ∈ Finset.range n, expectation H g n m (fun w => third j (sourceLevel m j w)) ∧
    integratedVarianceError H g row n m v ≤
      ∑ j ∈ Finset.range n, expectation H g n m (fun w =>
        varError j (sourceLevel m j w) + |refVariance j (sourceLevel m j w) - v j|) := by
  exact ⟨integrated_mono H g n m hm h₃, integrated_mono H g n m hm fun j hj l hl hs =>
    (abs_sub_le _ (refVariance j l) _).trans (add_le_add_left (h₂ j hj l hl hs) _)⟩

private theorem transitionMean_mul (g : Gates F d) (m : ℕ) (c : ℝ) (f : IdleLaw.Word → ℝ) :
    transitionMean g m (fun a => c * f a) = c * transitionMean g m f := by
  simp only [transitionMean, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem expectation_mul (H : StationaryDomain d) (g : Gates F d) (n m : ℕ)
    (c : ℝ) (f : WordPath n → ℝ) :
    expectation H g n m (fun w => c * f w) = c * expectation H g n m f := by
  simp only [expectation, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

private theorem integratedThird_scale (H : StationaryDomain d) (g : Gates F d) (row : ℕ → Fin 2 → ℝ)
    (n m : ℕ) (t : ℝ) :
    integratedThird H g (fun j k => t * row j k) n m = |t| ^ 3 * integratedThird H g row n m := by
  simp only [integratedThird, projectedInnovation_scale, abs_mul, mul_pow, transitionMean_mul,
    expectation_mul, Finset.mul_sum]

private theorem integratedVarianceError_scale (H : StationaryDomain d) (g : Gates F d)
    (row : ℕ → Fin 2 → ℝ) (n m : ℕ) (v : ℕ → ℝ) (t : ℝ) :
    integratedVarianceError H g (fun j k => t * row j k) n m (fun j => t ^ 2 * v j) =
      t ^ 2 * integratedVarianceError H g row n m v := by
  simp only [integratedVarianceError, projectedInnovation_scale, mul_pow, transitionMean_mul, ← mul_sub,
    abs_mul, abs_of_nonneg (sq_nonneg t), expectation_mul, Finset.mul_sum]

/-- Scaling the row by a Fourier frequency multiplies the three charges
by its absolute cube, square and fourth power, respectively. -/
theorem transportBudget_scaled (H : StationaryDomain d) (g : Gates F d) (row : ℕ → Fin 2 → ℝ)
    (n m : ℕ) (hm : m ∈ stationaryUsed d) (v : ℕ → ℝ) (t : ℝ) :
    transportBudget H g (fun j k => t * row j k) n m (fun j => t ^ 2 * v j) =
      4 * (|t| ^ 3 * integratedThird H g row n m) +
      t ^ 2 * integratedVarianceError H g row n m v / 2 +
      t ^ 4 * ∑ j ∈ Finset.range n, (v j) ^ 2 := by
  rw [transportBudget_eq_integrated H g _ n m hm, integratedThird_scale, integratedVarianceError_scale]
  simp only [mul_pow, ← pow_mul, Finset.mul_sum]

/-- The Lévy comparison budget vanishes at every fixed Fourier frequency
once the three unscaled integrated charges vanish. -/
theorem transportBudget_tendsto_zero
    (setting : ℕ → IdleLaw.Setting) (mesh : ∀ i, Mesh (setting i))
    (H : ∀ i, StationaryDomain (mesh i)) (g : ∀ i, Gates F (mesh i)) (n m : ℕ → ℕ)
    (hm : ∀ i, m i ∈ stationaryUsed (mesh i))
    (row : ℕ → ℕ → Fin 2 → ℝ) (v : ℕ → ℕ → ℝ)
    (h₃ : Tendsto (fun i => integratedThird (H i) (g i) (row i) (n i) (m i)) atTop (𝓝 0))
    (h₂ : Tendsto (fun i => integratedVarianceError (H i) (g i) (row i) (n i) (m i) (v i)) atTop (𝓝 0))
    (h₄ : Tendsto (fun i => ∑ j ∈ Finset.range (n i), (v i j) ^ 2) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun i => transportBudget (H i) (g i) (fun j k => t * row i j k)
      (n i) (m i) (fun j => t ^ 2 * v i j)) atTop (𝓝 0) := by
  simp_rw [transportBudget_scaled (H _) (g _) (row _) (n _) (m _) (hm _)]
  have hh := (((h₃.const_mul (|t| ^ 3)).const_mul 4).add
      ((h₂.const_mul (t ^ 2)).div_const 2)).add (h₄.const_mul (t ^ 4))
  simpa only [mul_zero, zero_div, add_zero] using hh


private theorem expectation_plus_const (H : StationaryDomain d) (g : Gates F d) (n m : ℕ)
    (hm : m ∈ stationaryUsed d) (c : ℝ) (f : WordPath n → ℝ) :
    expectation H g n m (fun w => c + f w) = c + expectation H g n m f := by
  simp only [expectation, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, sum_paths_one H g n m hm, one_mul]

/-- The stationary walk rates give the three characteristic error orders
on an (L/R^2) contact mesh. The path-dependent difference between
local and integrated reference covariance stays charged along the
actual orbit. -/
theorem transportBudget_le_walkRates (H : StationaryDomain d) (g : Gates F d)
    (row : ℕ → Fin 2 → ℝ) (n m : ℕ) (hm : m ∈ stationaryUsed d) (v : ℕ → ℝ)
    {R L K C₃ C₂ Cᵥ : ℝ} (hR : 0 < R) (hL : 0 < L)
    (hC₃ : 0 ≤ C₃) (hC₂ : 0 ≤ C₂)
    (hcount : (n : ℝ) * L ≤ K * R ^ 2) (orbitError : ℕ → ℕ → ℝ)
    (h₃ : ∀ j < n, ∀ l ≤ m, l ∈ stationaryUsed d →
      transitionMean g l (fun a => |projectedInnovation g (row j) l a| ^ 3) ≤ C₃ * (L / R) ^ 3)
    (h₂ : ∀ j < n, ∀ l ≤ m, l ∈ stationaryUsed d →
      |transitionMean g l (fun a => projectedInnovation g (row j) l a ^ 2) - v j| ≤
        C₂ * L ^ 4 / R ^ 4 + orbitError j l)
    (hv : ∀ j < n, |v j| ≤ Cᵥ * L / R ^ 2) :
    transportBudget H g row n m v ≤
      4 * (K * C₃ * L ^ 2 / R) +
      (K * C₂ * L ^ 3 / R ^ 2 + ∑ j ∈ Finset.range n,
        expectation H g n m (fun w => orbitError j (sourceLevel m j w))) / 2 +
      K * Cᵥ ^ 2 * L / R ^ 2 := by
  obtain ⟨hThird, hVar⟩ := integratedMoments_le H g row n m hm v
    (fun _ _ => C₃ * (L / R) ^ 3) (fun j _ => v j)
    (fun j l => C₂ * L ^ 4 / R ^ 4 + orbitError j l) h₃ h₂
  simp only [sub_self, abs_zero, add_zero] at hVar
  rw [transportBudget_eq_integrated H g row n m hm]
  have hThird' : integratedThird H g row n m ≤ K * C₃ * L ^ 2 / R := calc
    _ ≤ (n : ℝ) * (C₃ * (L / R) ^ 3) := by
      simpa only [expectation_const H g n m hm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        using hThird
    _ = ((n : ℝ) * L) * (C₃ * L ^ 2 / R ^ 3) := by field_simp
    _ ≤ (K * R ^ 2) * (C₃ * L ^ 2 / R ^ 3) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by field_simp
  have hVar' : integratedVarianceError H g row n m v ≤
      K * C₂ * L ^ 3 / R ^ 2 + ∑ j ∈ Finset.range n,
        expectation H g n m (fun w => orbitError j (sourceLevel m j w)) := calc
    _ ≤ (n : ℝ) * (C₂ * L ^ 4 / R ^ 4) + ∑ j ∈ Finset.range n,
        expectation H g n m (fun w => orbitError j (sourceLevel m j w)) := by
      simpa only [expectation_plus_const H g n m hm, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul] using hVar
    _ ≤ _ := by
      apply add_le_add_left
      calc
        _ = ((n : ℝ) * L) * (C₂ * L ^ 3 / R ^ 4) := by ring
        _ ≤ (K * R ^ 2) * (C₂ * L ^ 3 / R ^ 4) :=
          mul_le_mul_of_nonneg_right hcount (by positivity)
        _ = _ := by field_simp
  have hDet : (∑ j ∈ Finset.range n, (v j) ^ 2) ≤ K * Cᵥ ^ 2 * L / R ^ 2 := calc
    _ ≤ ∑ j ∈ Finset.range n, (Cᵥ * L / R ^ 2) ^ 2 := Finset.sum_le_sum fun j hj => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hv j (Finset.mem_range.mp hj)) _
    _ = ((n : ℝ) * L) * (Cᵥ ^ 2 * L / R ^ 4) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    _ ≤ (K * R ^ 2) * (Cᵥ ^ 2 * L / R ^ 4) := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by field_simp
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hThird' (by norm_num))
    (div_le_div_of_nonneg_right hVar' (by norm_num))) hDet

end QG.Scalar.Evaporation.AutonomousMomentBudget
