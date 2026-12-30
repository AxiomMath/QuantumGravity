import QG.Scalar.BlackHoles.Microscopic.Residence.MainMassDriftUniform

/-! Clipping the literal main-list one-contact debit at the logarithmic scale. -/

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw
open scoped Classical BigOperators ENNReal

namespace QG.Scalar.Microscopic.MainMassTruncation

open MainMassDrift
open private cavityFrequency cavityFrequency_pos wordOn wordOnEquiv wordOn_apply countableModeIndex
  from QG.Scalar.BlackHoles.Microscopic.Residence.CavityThermalTrace
open private emitted_hasSum_one dimension_pos from QG.Scalar.BlackHoles.Microscopic.Residence.CavityTraceComparison
open private wordEnergy_eq cappedDebit_mul_transition cappedDebit_bounds
  from QG.Scalar.BlackHoles.Microscopic.Residence.MainMassDrift
open private transition_eq_zero_of_index_gt from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryLowDebit
open private pow_card_exp_le from QG.Scalar.BlackHoles.Microscopic.Residence.MainMassDriftUniform

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

/-- The weight of the strict clipping event. A word at the threshold loses zero debit. -/
def upperDebitIndicator (s : IdleLaw.Setting) (M cutoff : ℝ) (α : IdleLaw.Word) : ℝ≥0∞ :=
  if cutoff < scaledDebit s M α then 1 else 0

private theorem upperDebitIndicator_le_one (s : IdleLaw.Setting) (M cutoff : ℝ)
    (α : IdleLaw.Word) : upperDebitIndicator s M cutoff α ≤ 1 := by
  unfold upperDebitIndicator
  split_ifs <;> simp

/-- The unconditioned clipping-event mass in the actual rounded trace. -/
def upperDebitProbability (g : Gates F d) (m : ℕ) (M cutoff : ℝ) : ℝ≥0∞ :=
  ∑' α, upperDebitIndicator s M cutoff α * ENNReal.ofReal (transition g m α)

private theorem conditional_upperDebit_tail (g : Gates F d) (hs : 0 < spacing s) {m : ℕ}
    (hm : 0 < m) {M u t : ℝ} (hM : 0 < M) (hu : 0 < u) (ht : 0 ≤ t) (htu : t ≤ u / 2)
    (cutoff : ℝ) :
    (∑' α, upperDebitIndicator s M cutoff α * ENNReal.ofReal (conditional g m u α)) ≤
      ENNReal.ofReal (Real.exp (-t * (cutoff / M)) * (2 : ℝ) ^ (g.slots.I m).card) := by
  let I := g.slots.I m
  let ω := cavityFrequency g.slots m
  let p (a : I → ℕ) := thermalOccupationProduct ω u a
  let Q (a : I → ℕ) (α : IdleLaw.Word) := ENNReal.ofReal ‖emitted s F m (wordOn I a) α‖ ^ 2
  let w := upperDebitIndicator s M cutoff
  let W (a : I → ℕ) : ℝ≥0∞ := if cutoff / M < occupationEnergy ω a then 1 else 0
  have hE : 0 < IdleLaw.mass s m := mul_pos (Nat.cast_pos.mpr hm) hs
  have hw (i : I) := cavityFrequency_pos g.slots hs m i
  have hcond (α : IdleLaw.Word) :
      ENNReal.ofReal (conditional g m u α) = ∑' a, p a * Q a α :=
    (conditional_eq_thermal_thinning g hs hm hu α).symm
  have hsQ (a : I → ℕ) : (∑' α, Q a α) = 1 := by
    have hpart : part (wordOn I a) I := (wordOnEquiv I a).property
    have hs' := emitted_hasSum_one (F := F) m hpart (fun i hi => mul_pos hE (hw ⟨i, hi⟩))
    simp only [Q, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs'.summable,
      hs'.tsum_eq, ENNReal.ofReal_one]
  have hdom (a : I → ℕ) (α : IdleLaw.Word) : w α * (p a * Q a α) ≤ W a * (p a * Q a α) := by
    by_cases hα : cutoff < scaledDebit s M α
    · by_cases hle : α ≤ wordOn I a
      · have hindex : index α ≤ index (wordOn I a) :=
          Finsupp.sum_le_sum_index hle (fun i _ _ _ h => Nat.mul_le_mul_left i.2 h) (fun _ _ => Nat.mul_zero _)
        have hei : occupationEnergy ω a = IdleLaw.mass s (index (wordOn I a)) := by
          change occupationEnergy (fun i : I => IdleLaw.mass s i.val.2) a = _
          have hpart : part (wordOn I a) I := (wordOnEquiv I a).property
          simpa only [wordOn_apply] using wordEnergy_eq (s := s) _ hpart
        have hmass : IdleLaw.mass s (index α) ≤ occupationEnergy ω a := by
          rw [hei]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hindex) hs.le
        have ha : cutoff / M < occupationEnergy ω a :=
          (div_lt_iff₀ hM).mpr (by
            rw [mul_comm]
            exact hα.trans_le (mul_le_mul_of_nonneg_left hmass hM.le))
        simp [w, W, upperDebitIndicator, hα, ha]
      · simp [Q, IdleLaw.emitted, hle]
    · simp [w, upperDebitIndicator, hα]
  change (∑' α, w α * ENNReal.ofReal (conditional g m u α)) ≤ _
  simp_rw [hcond, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  calc
    _ ≤ ∑' a, ∑' α, W a * (p a * Q a α) :=
      ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum (hdom a)
    _ = ∑' a, if cutoff / M < occupationEnergy ω a then p a else 0 := by
      apply tsum_congr
      intro a
      simp_rw [← mul_assoc, ENNReal.tsum_mul_left, hsQ, mul_one]
      by_cases ha : cutoff / M < occupationEnergy ω a <;> simp [W, ha]
    _ ≤ _ := by
      simpa only [Fintype.card_coe] using thermalOccupationProduct_tail_le ω hw hu ht htu (cutoff / M)

private theorem gaussian_upperDebit_tail (g : Gates F d) (hs : 0 < spacing s) {m : ℕ}
    (hm : 0 < m) (M cutoff : ℝ) {z : ℝ} (hz : 0 ≤ z)
    (hwindow : ∀ u ∈ Ioo (d.rate * IdleLaw.mass s m) (3 * d.rate * IdleLaw.mass s m),
      (∑' α, upperDebitIndicator s M cutoff α * ENNReal.ofReal (conditional g m u α)) ≤ ENNReal.ofReal z) :
    (∑' α, upperDebitIndicator s M cutoff α * ENNReal.ofReal (gaussianWordMass g m α)) ≤
      ENNReal.ofReal (z + 2 * Real.exp (-(d.rate * IdleLaw.mass s m ^ 2 / 4))) := by
  let : Countable ModeIndex := countableModeIndex
  let E := IdleLaw.mass s m
  let μ := cavityGaussianLaw d.rate E
  let J := Ioo (d.rate * E) (3 * d.rate * E)
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (gaussianReal _ _))
  let q (α : IdleLaw.Word) (u : ℝ) := ENNReal.ofReal (conditional g m u α)
  let w := upperDebitIndicator s M cutoff
  let p (u : ℝ) := ∑' α, w α * q α u
  have hq (α : IdleLaw.Word) : Measurable (q α) := (conditional_measurable g m α).ennreal_ofReal
  have hp (u : ℝ) : p u ≤ 1 := calc
    _ ≤ ∑' α, q α u := ENNReal.tsum_le_tsum (fun α =>
      mul_le_of_le_one_left' (upperDebitIndicator_le_one s M cutoff α))
    _ = _ := conditional_ofReal_tsum_one g hs hm u
  have hμ (α : IdleLaw.Word) : (∫⁻ u, q α u ∂μ) = ENNReal.ofReal (gaussianWordMass g m α) := by
    have hle : (∫⁻ u, q α u ∂μ) ≤ 1 := calc
      _ ≤ ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun u =>
        (ENNReal.le_tsum (f := fun α => q α u) α).trans_eq (conditional_ofReal_tsum_one g hs hm u)
      _ = _ := by simp
    have hr : (∫⁻ u, q α u ∂μ).toReal = gaussianWordMass g m α := by
      rw [← integral_toReal (hq α).aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [q, ENNReal.toReal_ofReal (conditional_nonneg g hs hm _ _), gaussianWordMass, μ, E]
    rw [← hr, ENNReal.ofReal_toReal (hle.trans_lt ENNReal.one_lt_top).ne]
  have hJ : MeasurableSet J := measurableSet_Ioo
  have hin : (∫⁻ u in J, p u ∂μ) ≤ ENNReal.ofReal z := calc
    _ ≤ ∫⁻ _ in J, ENNReal.ofReal z ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := μ) hJ] with u hu
      exact hwindow u hu
    _ ≤ _ := by rw [setLIntegral_const]; exact mul_le_of_le_one_right' (prob_le_one (μ := μ))
  have hout : (∫⁻ u in Jᶜ, p u ∂μ) ≤ ENNReal.ofReal (2 * Real.exp (-(d.rate * E ^ 2 / 4))) := calc
    _ ≤ ∫⁻ _ in Jᶜ, (1 : ℝ≥0∞) ∂μ := lintegral_mono hp
    _ = μ Jᶜ := by rw [setLIntegral_const, one_mul]
    _ ≤ _ := by
      rw [← ofReal_measureReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal
        (cavityGaussianLaw_window_tail d.allowed.2.2.2.2.1.1 (mul_nonneg (Nat.cast_nonneg _) hs.le))
  have hsum : (∫⁻ u, p u ∂μ) = ∑' α, w α * ENNReal.ofReal (gaussianWordMass g m α) := by
    rw [show (fun u => p u) = fun u => ∑' α, w α * q α u from rfl,
      lintegral_tsum (f := fun α u => w α * q α u) (fun α => (measurable_const.mul (hq α)).aemeasurable)]
    exact tsum_congr fun α => by rw [lintegral_const_mul _ (hq α), hμ]
  change (∑' α, w α * ENNReal.ofReal (gaussianWordMass g m α)) ≤ _
  rw [← hsum, ← lintegral_add_compl p hJ, ENNReal.ofReal_add hz (by positivity)]
  exact add_le_add hin hout

/-- Literal upper-debit tail. The fixed tilt applies over the central Gaussian window. -/
theorem upperDebitProbability_le_of_trace (g : Gates F d) (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    {M t δ : ℝ} (hM : 0 < M) (ht : 0 ≤ t) (hlim : t ≤ d.rate * IdleLaw.mass s m / 2)
    (hδ : 0 ≤ δ) (htrace : traceLaw g m δ) (cutoff : ℝ) :
    upperDebitProbability g m M cutoff ≤ ENNReal.ofReal
      (Real.exp (-t * (cutoff / M)) * (2 : ℝ) ^ (g.slots.I m).card +
        2 * Real.exp (-(d.rate * IdleLaw.mass s m ^ 2 / 4)) + 2 * δ) := by
  let p := transition g m
  let q := gaussianWordMass g m
  let w := upperDebitIndicator s M cutoff
  have htrace' := htrace
  unfold traceLaw at htrace'
  simp_rw [← gaussianWordMass_eq_canonical] at htrace'
  have hpt (α : IdleLaw.Word) : w α * ENNReal.ofReal (p α) ≤
      w α * ENNReal.ofReal (q α) + ENNReal.ofReal |p α - q α| := calc
    _ ≤ w α * ENNReal.ofReal (q α + |p α - q α|) :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal (by linarith only [le_abs_self (p α - q α)])) _
    _ = w α * ENNReal.ofReal (q α) + w α * ENNReal.ofReal |p α - q α| := by
      have hq : 0 ≤ q α := integral_nonneg (fun u => conditional_nonneg g hs hm u α)
      rw [ENNReal.ofReal_add hq (abs_nonneg _), mul_add]
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left' (upperDebitIndicator_le_one s M cutoff α))
  have hE : 0 < IdleLaw.mass s m := mul_pos (Nat.cast_pos.mpr hm) hs
  have hrate := d.allowed.2.2.2.2.1.1
  have hg := gaussian_upperDebit_tail g hs hm M cutoff
    (z := Real.exp (-t * (cutoff / M)) * (2 : ℝ) ^ (g.slots.I m).card) (by positivity)
    (fun u hu => conditional_upperDebit_tail g hs hm hM ((mul_pos hrate hE).trans hu.1) ht
      (hlim.trans (div_le_div_of_nonneg_right hu.1.le (by norm_num))) cutoff)
  calc
    _ ≤ ∑' α, (w α * ENNReal.ofReal (q α) + ENNReal.ofReal |p α - q α|) :=
      ENNReal.tsum_le_tsum hpt
    _ = (∑' α, w α * ENNReal.ofReal (q α)) + ∑' α, ENNReal.ofReal |p α - q α| := ENNReal.tsum_add
    _ ≤ _ := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add hg htrace'


/-- The nonnegative size of the clipped debit. -/
def clippedDebit (s : IdleLaw.Setting) (M cutoff : ℝ) (α : IdleLaw.Word) : ℝ :=
  min cutoff (scaledDebit s M α)

/-- Mean size of the clipped debit under the literal rounded transition. -/
def clippedMean (g : Gates F d) (m : ℕ) (M cutoff : ℝ) : ℝ :=
  ∑' α, clippedDebit s M cutoff α * transition g m α

/-- The centered signed mass increment after clipping. -/
def centeredClippedDebit (g : Gates F d) (m : ℕ) (M cutoff : ℝ) (α : IdleLaw.Word) : ℝ :=
  clippedMean g m M cutoff - clippedDebit s M cutoff α

/-- The first debit moment lost at the clipping threshold. -/
def lostDebitMean (g : Gates F d) (m : ℕ) (M cutoff : ℝ) : ℝ :=
  ∑' α, max (scaledDebit s M α - cutoff) 0 * transition g m α

private theorem transition_nonneg (g : Gates F d) (m : ℕ) (α : IdleLaw.Word) :
    0 ≤ transition g m α := by unfold transition; positivity

private theorem scaledDebit_nonneg (hs : 0 ≤ spacing s) {M : ℝ} (hM : 0 ≤ M)
    (α : IdleLaw.Word) : 0 ≤ scaledDebit s M α :=
  mul_nonneg hM (mul_nonneg (Nat.cast_nonneg _) hs)

private theorem scaledDebit_mul_le (g : Gates F d) (hs : 0 ≤ spacing s) {M : ℝ}
    (hM : 0 ≤ M) (m : ℕ) (α : IdleLaw.Word) :
    scaledDebit s M α * transition g m α ≤ (M * IdleLaw.mass s m) * transition g m α := by
  rw [← cappedDebit_mul_transition g hs hM m α]
  exact mul_le_mul_of_nonneg_right (cappedDebit_bounds hs hM m α).2 (transition_nonneg g m α)

private theorem weightedDebit_summable (g : Gates F d) (hs : 0 ≤ spacing s) {M : ℝ} (hM : 0 ≤ M)
    (m : ℕ) {f : IdleLaw.Word → ℝ} (hf₀ : ∀ α, 0 ≤ f α) (hf : ∀ α, f α ≤ scaledDebit s M α) :
    Summable (fun α => f α * transition g m α) := by
  have hp := transition_hasSum_one g m (dimension_pos (d := d) m)
  exact Summable.of_nonneg_of_le (fun α => mul_nonneg (hf₀ α) (transition_nonneg g m α))
    (fun α => (mul_le_mul_of_nonneg_right (hf α) (transition_nonneg g m α)).trans
      (scaledDebit_mul_le g hs hM m α)) (hp.mul_left (M * IdleLaw.mass s m)).summable

private theorem clippedDebit_bounded (hs : 0 ≤ spacing s) {M cutoff : ℝ}
    (hM : 0 ≤ M) (hc : 0 ≤ cutoff) (α : IdleLaw.Word) :
    clippedDebit s M cutoff α ∈ Icc (0 : ℝ) cutoff :=
  ⟨le_min hc (scaledDebit_nonneg hs hM α), min_le_left _ _⟩

private theorem clipped_summable (g : Gates F d) (hs : 0 ≤ spacing s) {M cutoff : ℝ}
    (hM : 0 ≤ M) (hc : 0 ≤ cutoff) (m : ℕ) :
    Summable (fun α => clippedDebit s M cutoff α * transition g m α) :=
  weightedDebit_summable g hs hM m (fun α => (clippedDebit_bounded hs hM hc α).1) (fun _ => min_le_right _ _)

private theorem lost_summable (g : Gates F d) (hs : 0 ≤ spacing s) {M cutoff : ℝ}
    (hM : 0 ≤ M) (hc : 0 ≤ cutoff) (m : ℕ) :
    Summable (fun α => max (scaledDebit s M α - cutoff) 0 * transition g m α) :=
  weightedDebit_summable g hs hM m (fun _ => le_max_right _ _) (fun α =>
    max_le (sub_le_self _ hc) (scaledDebit_nonneg hs hM α))

/-- Exact mean correction from clipping under the same actual law. -/
theorem clippedMean_loss (g : Gates F d) (hs : 0 ≤ spacing s) {M cutoff : ℝ}
    (hM : 0 ≤ M) (hc : 0 ≤ cutoff) (m : ℕ) :
    actualMean g m M - clippedMean g m M cutoff = lostDebitMean g m M cutoff := by
  unfold actualMean clippedMean lostDebitMean
  rw [← (weightedDebit_summable g hs hM m (scaledDebit_nonneg hs hM) (fun _ => le_rfl)).tsum_sub
    (clipped_summable g hs hM hc m)]
  apply tsum_congr
  intro α
  rw [← sub_mul]
  change (scaledDebit s M α - min cutoff (scaledDebit s M α)) * transition g m α = _
  rcases le_total (scaledDebit s M α) cutoff with h | h
  · rw [min_eq_right h, sub_self, max_eq_right (sub_nonpos.mpr h)]
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]

/-- The clipped increment is centered under the actual transition. Its
absolute value is bounded by the cutoff, with the same constant as the raw clipping. -/
theorem centeredClippedDebit_control (g : Gates F d) (hs : 0 ≤ spacing s) {M cutoff : ℝ}
    (hM : 0 ≤ M) (hc : 0 ≤ cutoff) (m : ℕ) :
    (∀ α, |centeredClippedDebit g m M cutoff α| ≤ cutoff) ∧
      HasSum (fun α => centeredClippedDebit g m M cutoff α * transition g m α) 0 := by
  let p := transition g m
  have hp : HasSum p 1 := transition_hasSum_one g m (dimension_pos (d := d) m)
  have hclip := clipped_summable g hs hM hc m
  have hp₀ (α : IdleLaw.Word) : 0 ≤ p α := transition_nonneg g m α
  have hw (α : IdleLaw.Word) := clippedDebit_bounded hs hM hc α
  have hmean : clippedMean g m M cutoff ∈ Icc (0 : ℝ) cutoff := by
    refine ⟨tsum_nonneg (fun α => mul_nonneg (hw α).1 (hp₀ α)), ?_⟩
    exact (hclip.tsum_le_tsum (fun α => mul_le_mul_of_nonneg_right (hw α).2 (hp₀ α))
      (hp.mul_left cutoff).summable).trans_eq (by rw [(hp.mul_left cutoff).tsum_eq, mul_one])
  refine ⟨fun α => abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · unfold centeredClippedDebit
    linarith only [hmean.1, (hw α).2]
  · unfold centeredClippedDebit
    linarith only [hmean.2, (hw α).1]
  · simpa only [centeredClippedDebit, ← sub_mul, mul_one, clippedMean, sub_self, p] using
      (hp.mul_left (clippedMean g m M cutoff)).sub hclip.hasSum

/-- Finite-support form of the zero-mean identity for a contact. -/
theorem centeredClippedDebit_sum_eq_zero (g : Gates F d) (hs : 0 ≤ spacing s) {M cutoff : ℝ}
    (hM : 0 ≤ M) (hc : 0 ≤ cutoff) (m : ℕ) (W : Finset IdleLaw.Word)
    (hW : ∀ α ∉ W, transition g m α = 0) :
    (∑ α ∈ W, centeredClippedDebit g m M cutoff α * transition g m α) = 0 := by
  have h := (centeredClippedDebit_control g hs hM hc m).2.tsum_eq
  rw [tsum_eq_sum (s := W) (fun α ha => by rw [hW α ha, mul_zero])] at h
  exact h

/-- A trace tail controls the mean lost by clipping, using the exact charge ceiling. -/
theorem lostDebitMean_le_probability (g : Gates F d) (hs : 0 ≤ spacing s) {M cutoff : ℝ}
    (hM : 0 ≤ M) (hc : 0 ≤ cutoff) (m : ℕ) :
    0 ≤ lostDebitMean g m M cutoff ∧
      lostDebitMean g m M cutoff ≤ (M * IdleLaw.mass s m) * (upperDebitProbability g m M cutoff).toReal := by
  let p := transition g m
  let f (α : IdleLaw.Word) := max (scaledDebit s M α - cutoff) 0 * p α
  let w (α : IdleLaw.Word) := if cutoff < scaledDebit s M α then p α else 0
  let C := M * IdleLaw.mass s m
  have hC : 0 ≤ C := mul_nonneg hM (mul_nonneg (Nat.cast_nonneg _) hs)
  have hw (α : IdleLaw.Word) : 0 ≤ w α := by
    unfold w
    split_ifs
    · exact transition_nonneg g m α
    · exact le_rfl
  have hwp (α : IdleLaw.Word) : w α ≤ p α := by
    unfold w
    split_ifs
    · exact le_rfl
    · exact transition_nonneg g m α
  have hws : Summable w := Summable.of_nonneg_of_le hw hwp
    (transition_hasSum_one g m (dimension_pos (d := d) m)).summable
  have he : upperDebitProbability g m M cutoff = ENNReal.ofReal (∑' α, w α) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hw hws]
    apply tsum_congr
    intro α
    by_cases ha : cutoff < scaledDebit s M α <;> simp [upperDebitIndicator, w, ha, p]
  refine ⟨tsum_nonneg (fun α => mul_nonneg (le_max_right _ _) (transition_nonneg g m α)), ?_⟩
  rw [he, ENNReal.toReal_ofReal (tsum_nonneg hw)]
  change (∑' α, f α) ≤ C * ∑' α, w α
  rw [← tsum_mul_left]
  apply (lost_summable g hs hM hc m).tsum_le_tsum _ (hws.mul_left C)
  intro α
  by_cases ha : cutoff < scaledDebit s M α
  · unfold w
    rw [ite_eq_left ha, max_eq_left (sub_nonneg.mpr ha.le)]
    exact (mul_le_mul_of_nonneg_right (sub_le_self _ hc) (transition_nonneg g m α)).trans
      (scaledDebit_mul_le g hs hM m α)
  · unfold w
    rw [ite_eq_right ha, max_eq_right (sub_nonpos.mpr (le_of_not_gt ha)), zero_mul, mul_zero]

/-- Exact signed correction to the frozen comparison. -/
theorem clippedMean_productMean_discrepancy (g : Gates F d) (hs : 0 ≤ spacing s)
    {M cutoff : ℝ} (hM : 0 ≤ M) (hc : 0 ≤ cutoff) (m : ℕ) (u : ℝ) :
    -clippedMean g m M cutoff - (-productMean g m M u) =
      (-actualMean g m M - (-productMean g m M u)) + lostDebitMean g m M cutoff := by
  linarith only [clippedMean_loss g hs hM hc m]


/-- A fixed logarithmic clipping threshold on compact main design bands.
The actual event mass and the lost first moment have rapid bounds.
The centered signed increment has exact mean zero and the same cutoff
as a deterministic bound. -/
theorem main_clippedDebit_uniform (ρ a x₀ H K : ℝ)
    (hρ : 0 < ρ) (ha : 0 < a) (hx₀ : 0 < x₀) (hH : 0 ≤ H) (hK : 0 ≤ K) :
    ∃ B > (0 : ℝ), ∃ M₀ : ℝ, ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
      ρ ≤ d.rate → a ≤ d.low → x₀ ≤ d.x₀ → d.high ≤ H → (d.list.card : ℝ) ≤ K →
      ∀ {F : Barrier} (g : Gates F d) (m : ℕ), main d m →
      let M := s.2.1
      let L := length₂ s
      let cutoff := B * L
      upperDebitProbability g m M cutoff ≤ ENNReal.ofReal (11 * Real.exp (-4 * L)) ∧
        (∀ α, |centeredClippedDebit g m M cutoff α| ≤ cutoff) ∧
        HasSum (fun α => centeredClippedDebit g m M cutoff α * transition g m α) 0 ∧
        0 ≤ lostDebitMean g m M cutoff ∧
        lostDebitMean g m M cutoff ≤ 22 * Real.exp (-2 * L) ∧
        actualMean g m M - clippedMean g m M cutoff = lostDebitMean g m M cutoff := by
  let δ := x₀ * a
  let N := K * (H / (2 * Real.pi) + 1) + 2
  let Q := max (2 : ℝ) (1 - Real.exp (-(ρ * δ)))⁻¹
  let A := N * Real.log Q + 4
  let σ := ρ * x₀ ^ 2 / 20
  let B := 2 * (N * Real.log 2 + 4) / (ρ * x₀)
  have hδ : 0 < δ := mul_pos hx₀ ha
  have hN : 0 ≤ N := by unfold N; positivity
  have hQ₂ : (2 : ℝ) ≤ Q := le_max_left _ _
  have hQ₁ : 1 ≤ Q := (by norm_num : (1 : ℝ) ≤ 2).trans hQ₂
  have hlogQ := Real.log_nonneg hQ₁
  have hA : 0 < A := by unfold A; positivity
  have hσ : 0 < σ := by unfold σ; positivity
  have hB : 0 < B := by
    unfold B
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    positivity
  have hev := (Real.tendsto_log_atTop.eventually
    ((tendsto_atTop.1 (Real.tendsto_exp_div_pow_atTop 1) (A / σ)).and
      (eventually_ge_atTop (1 : ℝ)))).and (eventually_ge_atTop (1 : ℝ))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hev
  refine ⟨B, hB, M₀, fun {s} hs d hrate hlo hmass hhi hcard {F} g m hmain => ?_⟩
  let M := s.2.1
  let L := length₂ s
  let E := IdleLaw.mass s m
  let n := (g.slots.I m).card
  let t := ρ * x₀ * M / 2
  let e := Real.exp (-4 * L)
  obtain ⟨⟨hAM, hlog⟩, hM₁⟩ := hM₀ M hs
  have hM : 0 < M := zero_lt_one.trans_le hM₁
  have hx : 0 ≤ Real.log M := zero_le_one.trans hlog
  have hL : 1 ≤ L := by
    change 1 ≤ Real.log M ^ 2
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hlog 2
  have hs₀ : 0 < spacing s := div_pos (by positivity) (mul_pos hM (zero_lt_one.trans_le hL))
  have hxL : Real.log M ≤ L := by
    change Real.log M ≤ Real.log M ^ 2
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr hlog)]
  have hAL : A * L ≤ σ * M ^ 2 := by
    change A / σ ≤ Real.exp (Real.log M) / Real.log M ^ 1 at hAM
    rw [Real.exp_log hM, pow_one, le_div_iff₀ (zero_lt_one.trans_le hlog)] at hAM
    have hAM' : A * Real.log M ≤ σ * M := by
      have h := mul_le_mul_of_nonneg_left hAM hσ.le
      rwa [show σ * (A / σ * Real.log M) = A * Real.log M by field_simp] at h
    have hLogM : Real.log M ≤ M := (Real.log_le_sub_one_of_pos hM).trans (by linarith)
    change A * Real.log M ^ 2 ≤ σ * M ^ 2
    calc
      _ = (A * Real.log M) * Real.log M := by ring
      _ ≤ (σ * M) * M := mul_le_mul hAM' hLogM hx (mul_nonneg hσ.le hM.le)
      _ = _ := by ring
  have hE₁ : x₀ * M ≤ E := (mul_le_mul_of_nonneg_right hmass hM.le).trans hmain.1
  have hE : 0 < E := (mul_pos hx₀ hM).trans_le hE₁
  have hm : 0 < m := by
    by_contra! hz
    change 0 < IdleLaw.mass s m at hE
    rw [Nat.eq_zero_of_le_zero hz, IdleLaw.mass, Nat.cast_zero, zero_mul] at hE
    exact lt_irrefl _ hE
  have hmin (i : Bin) (hi : i ∈ g.slots.I m) : δ ≤ E * IdleLaw.mass s i.2 := by
    have hb := ((g.slots.bands m i).mp hi).2
    rw [ite_eq_left hmain] at hb
    have hω := cavityFrequency_pos g.slots hs₀ m ⟨i, hi⟩
    calc
      δ ≤ x₀ * (M * IdleLaw.mass s i.2) := mul_le_mul_of_nonneg_left (hlo.trans hb.2.1) hx₀.le
      _ = (x₀ * M) * IdleLaw.mass s i.2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hE₁ hω.le
  have htrace := stationaryCavity_traceLaw g hs₀ hm (Or.inl hmain) hρ hδ hmin
  have hfloor₀ : 0 < 1 - Real.exp (-(ρ * δ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hρ hδ)))
  have hb₀ : 0 ≤ cavityTraceBudget g m ρ δ := by unfold cavityTraceBudget; positivity
  have hn : (n : ℝ) ≤ N * L := stationaryList_card_le g.slots hM hL hcard hhi m
  have hr : 0 < d.rate := hρ.trans_le hrate
  have hscale : A * L ≤ d.rate * E ^ 2 / 20 := hAL.trans (by
    have hh := mul_le_mul hrate (pow_le_pow_left₀ (mul_nonneg hx₀.le hM.le) hE₁ 2) (sq_nonneg _) hr.le
    unfold σ
    ring_nf at hh ⊢
    linarith only [hh])
  have hnQ : (n : ℝ) * Real.log Q ≤ N * L * Real.log Q := mul_le_mul_of_nonneg_right hn hlogQ
  have hpow₂ := pow_card_exp_le (N := n) (D := 2) (by norm_num) hQ₂ hQ₁ hnQ
  have hpowQ := pow_card_exp_le (N := n) (inv_nonneg.mpr hfloor₀.le) (le_max_right _ _) hQ₁ hnQ
  have hquart : Real.exp (-(d.rate * E ^ 2 / 4)) ≤ e := by
    apply Real.exp_le_exp.mpr
    unfold A at hscale
    nlinarith only [hscale, mul_nonneg hr.le (sq_nonneg E),
      mul_nonneg (mul_nonneg hN hlogQ) (zero_le_one.trans hL)]
  have htwenty : Real.exp (-(d.rate * E ^ 2 / 20)) * (2 : ℝ) ^ n ≤ e := calc
    _ ≤ Real.exp (-(d.rate * E ^ 2 / 20)) * Real.exp (N * L * Real.log Q) :=
      mul_le_mul_of_nonneg_left hpow₂ (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      unfold A at hscale
      nlinarith only [hscale]
  have hfloor : Real.exp (-(d.rate - ρ / 10) * E ^ 2) * (1 - Real.exp (-(ρ * δ)))⁻¹ ^ n ≤ e := calc
    _ ≤ Real.exp (-(d.rate - ρ / 10) * E ^ 2) * Real.exp (N * L * Real.log Q) :=
      mul_le_mul_of_nonneg_left hpowQ (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      unfold A at hscale
      nlinarith only [hscale, mul_nonneg hr.le (sq_nonneg E),
        mul_le_mul_of_nonneg_right hrate (sq_nonneg E)]
  have htrace₄ : cavityTraceBudget g m ρ δ ≤ 4 * e := by
    unfold cavityTraceBudget
    linarith only [hquart, htwenty, hfloor]
  have ht : 0 ≤ t := by unfold t; positivity
  have htlim : t ≤ d.rate * E / 2 := by
    unfold t
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [mul_assoc]
    exact mul_le_mul hrate hE₁ (mul_nonneg hx₀.le hM.le) hr.le
  have hthermal : Real.exp (-t * (B * L / M)) * (2 : ℝ) ^ n ≤ e := by
    have hlog₂ := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have hp := pow_card_exp_le (N := n) (D := 2) (by norm_num) le_rfl
      (by norm_num) (mul_le_mul_of_nonneg_right hn hlog₂)
    have htB : -t * (B * L / M) = -(N * Real.log 2 + 4) * L := by
      unfold t B
      field_simp
    calc
      _ ≤ Real.exp (-t * (B * L / M)) * Real.exp (N * L * Real.log 2) :=
        mul_le_mul_of_nonneg_left hp (Real.exp_nonneg _)
      _ = _ := by rw [htB, ← Real.exp_add]; congr 1; ring
  have hprob : upperDebitProbability g m M (B * L) ≤ ENNReal.ofReal (11 * e) :=
    (upperDebitProbability_le_of_trace g hs₀ hm hM ht htlim hb₀ htrace (B * L)).trans
      (ENNReal.ofReal_le_ofReal (by linarith only [hthermal, hquart, htrace₄]))
  have hcut : 0 ≤ B * L := mul_nonneg hB.le (zero_le_one.trans hL)
  obtain ⟨hcenter, hzero⟩ := centeredClippedDebit_control g hs₀.le hM.le hcut m
  obtain ⟨hloss₀, hloss⟩ := lostDebitMean_le_probability g hs₀.le hM.le hcut m
  have hpreal : (upperDebitProbability g m M (B * L)).toReal ≤ 11 * e :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob).trans_eq (ENNReal.toReal_ofReal (by unfold e; positivity))
  have hME : M * E ≤ 2 * M ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left hmain.2 hM.le]
  have hquad : M ^ 2 * e ≤ Real.exp (-2 * L) := by
    rw [← Real.exp_log hM, ← Real.exp_nat_mul]
    change Real.exp (2 * Real.log M) * Real.exp (-4 * L) ≤ _
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hxL])
  have hsum : lostDebitMean g m M (B * L) ≤ 22 * Real.exp (-2 * L) := calc
    _ ≤ (M * E) * (upperDebitProbability g m M (B * L)).toReal := hloss
    _ ≤ (2 * M ^ 2) * (11 * e) := mul_le_mul hME hpreal ENNReal.toReal_nonneg (by positivity)
    _ = 22 * (M ^ 2 * e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hquad (by norm_num)
  exact ⟨hprob, hcenter, hzero, hloss₀, hsum, clippedMean_loss g hs₀.le hM.le hcut m⟩

/-- The mass drift at the nominal thinned product law, after clipping the
literal increment and accounting for its rapid bias. -/
theorem main_clippedMean_productMean_uniform (ρ a x₀ H K : ℝ)
    (hρ : 0 < ρ) (ha : 0 < a) (hx₀ : 0 < x₀) (hH : 0 ≤ H) (hK : 0 ≤ K) :
    ∃ B > (0 : ℝ), ∃ C > (0 : ℝ), ∃ M₀ : ℝ, ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 →
      ∀ (d : Mesh s), ρ ≤ d.rate → a ≤ d.low → x₀ ≤ d.x₀ → d.high ≤ H → (d.list.card : ℝ) ≤ K →
      ∀ {F : Barrier} (g : Gates F d) (m : ℕ), main d m →
      let M := s.2.1
      let L := length₂ s
      let cutoff := B * L
      let u₀ := 2 * d.rate * IdleLaw.mass s m
      |(-clippedMean g m M cutoff) - (-productMean g m M u₀)| ≤
        C * L / M ^ 2 + 22 * Real.exp (-2 * L) := by
  obtain ⟨B, hB, Mclip, hclip⟩ := main_clippedDebit_uniform ρ a x₀ H K hρ ha hx₀ hH hK
  obtain ⟨C, hC, Mdrift, hdrift⟩ := main_actualMean_productMean_uniform ρ a x₀ H K hρ ha hx₀ hH hK
  refine ⟨B, hB, C, hC, max Mclip Mdrift,
    fun {s} hs d hrate hlo hmass hhi hcard {F} g m hmain => ?_⟩
  obtain ⟨_, _, _, hloss₀, hloss, hexact⟩ :=
    hclip ((le_max_left _ _).trans hs) d hrate hlo hmass hhi hcard g m hmain
  have h := hdrift ((le_max_right _ _).trans hs) d hrate hlo hmass hhi hcard g m hmain
  dsimp only
  rw [show -clippedMean g m s.2.1 (B * length₂ s) - (-productMean g m s.2.1 (2 * d.rate * IdleLaw.mass s m)) =
    -(actualMean g m s.2.1 - productMean g m s.2.1 (2 * d.rate * IdleLaw.mass s m)) +
      lostDebitMean g m s.2.1 (B * length₂ s) by linarith only [hexact]]
  exact (abs_add_le _ _).trans (by rw [abs_neg, abs_of_nonneg hloss₀]; exact add_le_add h hloss)

end QG.Scalar.Microscopic.MainMassTruncation
