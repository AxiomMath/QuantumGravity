import QG.Scalar.BlackHoles.Binding.Vacancies.BindingShiftGraphBounds

/-! Volume V, `sp:V:graphs`. A localized placement preserves the specified graph order when
the input and output enclosures have the corresponding uniform weight ratio. The
infinite-sum estimate uses bounded overlap, without a summability loss in the graph
exponent. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set QG.ScalarModel QG.Spectral
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Microscopic

open QG.Scalar.Binding.BindingShiftGraphBounds
open private power_on_band cut_norm_le from QG.Scalar.BlackHoles.Binding.Vacancies.BindingShiftGraphBounds
open private graph_sum from QG.Scalar.BlackHoles.Binding.Vacancies.Shift

variable {H : Hilbert} {ι : Type}

/-- Finite membership multiplicity of a measurable family of spectral
enclosures. -/
def BandMultiplicity (B : ι → Set ℝ) (M : ℝ) : Prop :=
  ∀ (s : Finset ι) e, ∑ i ∈ s, (B i).indicator (fun _ => (1 : ℝ)) e ≤ M

theorem bandAnalysis (A : Spectrum H) (B : ι → Set ℝ) (hB : ∀ i, MeasurableSet (B i))
    {M : ℝ} (hM : BandMultiplicity B M) (s : Finset ι) (v : H.E) :
    ∑ i ∈ s, ‖A.P (B i) v‖ ^ 2 ≤ M * ‖v‖ ^ 2 := by
  let μ := A.law v
  let : IsFiniteMeasure μ := A.finite v
  let f (i : ι) := (B i).indicator (fun _ => (1 : ℝ))
  have hf (i : ι) : Integrable (f i) μ := (integrable_const _).indicator (hB i)
  have hmass (i : ι) : ∫ e, f i e ∂μ = ‖A.P (B i) v‖ ^ 2 := by
    change (∫ e, (B i).indicator (fun _ => (1 : ℝ)) e ∂μ) = _
    rw [integral_indicator (hB i), integral_const, smul_eq_mul, mul_one]
    rw [Measure.real, Measure.restrict_apply_univ]
    exact A.mass v _ (hB i)
  calc
    _ = ∑ i ∈ s, ∫ e, f i e ∂μ := Finset.sum_congr rfl fun i _ => (hmass i).symm
    _ = ∫ e, ∑ i ∈ s, f i e ∂μ := (integral_finsetSum s fun i _ => hf i).symm
    _ ≤ ∫ _ : ℝ, M ∂μ :=
      integral_mono (integrable_finsetSum _ fun i _ => hf i) (integrable_const _) (hM s)
    _ = _ := by rw [integral_const, smul_eq_mul, show μ.real univ = ‖v‖ ^ 2 from
        QG.Recognition.lawMass A v, mul_comm]

/-- Bounded multiplicity also controls recombination of output vectors in
the indicated cut ranges. -/
theorem bandSynthesis (A : Spectrum H) (B : ι → Set ℝ) (hB : ∀ i, MeasurableSet (B i))
    {M : ℝ} (hM : BandMultiplicity B M) (s : Finset ι) (z : ι → H.E)
    (hz : ∀ i, A.P (B i) (z i) = z i) :
    ‖∑ i ∈ s, z i‖ ^ 2 ≤ M * ∑ i ∈ s, ‖z i‖ ^ 2 := by
  let w := ∑ i ∈ s, z i
  have hM₀ : 0 ≤ M := by simpa using hM ∅ (0 : ℝ)
  change ‖w‖ ^ 2 ≤ _
  by_cases hw : w = 0
  · rw [hw, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact mul_nonneg hM₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have he : ⟪w, w⟫_ℂ = ∑ i ∈ s, ⟪A.P (B i) w, z i⟫_ℂ := by
    calc
      _ = ∑ i ∈ s, ⟪w, z i⟫_ℂ := inner_sum _ _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← (A.P (B i)).adjoint_inner_right, (A.symm _ (hB i)).adjoint_eq, hz]
  have hn : ‖w‖ ^ 2 ≤ ∑ i ∈ s, ‖A.P (B i) w‖ * ‖z i‖ := by
    calc
      _ = ‖⟪w, w⟫_ℂ‖ := by rw [← inner_self_re_eq_norm, inner_self_eq_norm_sq]
      _ ≤ ∑ i ∈ s, ‖⟪A.P (B i) w, z i⟫_ℂ‖ := by rw [he]; exact norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun i _ => norm_inner_le_norm _ _
  have hsq := calc
    (‖w‖ ^ 2) ^ 2 ≤ (∑ i ∈ s, ‖A.P (B i) w‖ * ‖z i‖) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hn 2
    _ ≤ (∑ i ∈ s, ‖A.P (B i) w‖ ^ 2) * ∑ i ∈ s, ‖z i‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq s _ _
    _ ≤ (M * ‖w‖ ^ 2) * ∑ i ∈ s, ‖z i‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (bandAnalysis A B hB hM s w)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hpos : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw) 2
  refine le_of_mul_le_mul_left ?_ hpos
  calc
    _ = (‖w‖ ^ 2) ^ 2 := by ring
    _ ≤ _ := hsq.trans_eq (by ring)

/-- The piecewise restriction of an ambient map minus the identity. The
source estimate is on the spectral cuts of the entire input. The output
estimate is on all vectors in the respective full cut ranges. -/
structure PlacementBands (A : Spectrum H) (U : Unitary H H) (ι : Type) where
  term : ι → Op H
  inputLow : ι → ℝ
  inputHigh : ι → ℝ
  outputLow : ι → ℝ
  outputHigh : ι → ℝ
  inputNonnegative : ∀ i, 0 ≤ inputLow i
  outputNonnegative : ∀ i, 0 ≤ outputLow i
  outputOrdered : ∀ i, outputLow i ≤ outputHigh i
  input : ∀ i v, term i (A.P (Icc (inputLow i) (inputHigh i)) v) = term i v
  output : ∀ i v, A.P (Icc (outputLow i) (outputHigh i)) (term i v) = term i v
  strongSum : ∀ v, HasSum (fun i => term i v) (U v - v)
  normBound : ℝ
  normBound_nonnegative : 0 ≤ normBound
  localNorm : ∀ i v, ‖term i v‖ ≤ normBound * ‖v‖
  inputBound : ℝ
  inputBound_nonnegative : 0 ≤ inputBound
  inputSquares : ∀ (s : Finset ι) v,
    ∑ i ∈ s, ‖A.P (Icc (inputLow i) (inputHigh i)) v‖ ^ 2 ≤ inputBound * ‖v‖ ^ 2
  outputBound : ℝ
  outputBound_nonnegative : 0 ≤ outputBound
  outputSquares : ∀ (s : Finset ι) (z : ι → H.E),
    (∀ i, A.P (Icc (outputLow i) (outputHigh i)) (z i) = z i) →
      ‖∑ i ∈ s, z i‖ ^ 2 ≤ outputBound * ∑ i ∈ s, ‖z i‖ ^ 2

namespace PlacementBands

variable {A : Spectrum H} {U : Unitary H H} (D : PlacementBands A U ι)

private theorem term_graph {p q M : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hM : ∀ i, bandWeight (D.inputLow i) (D.outputHigh i) p q ≤ M)
    {v w : H.E} (hw : Graph (A.power q) v w) (i : ι) :
    ∃ z, Graph (A.power p) (D.term i v) z ∧
      A.P (Icc (D.outputLow i) (D.outputHigh i)) z = z ∧
      ‖z‖ ≤ (M * D.normBound) * ‖A.P (Icc (D.inputLow i) (D.inputHigh i)) w‖ := by
  let P := A.P (Icc (D.inputLow i) (D.inputHigh i))
  have hPP : P * P = P := by
    rw [← A.inter _ _ measurableSet_Icc measurableSet_Icc, inter_self]
  have hg : Graph (A.power q) (P v) (P w) := projectionGraph measurableSet_Icc (powerMeas q) hw
  have hv := cut_norm_le A (u := D.inputHigh i) hq (D.inputNonnegative i) hg
  change ‖P (P v)‖ ≤ _ at hv
  rw [show P (P v) = P v from DFunLike.congr_fun hPP v] at hv
  obtain ⟨z, hz, hzn⟩ := power_on_band A hp (D.outputNonnegative i) (D.outputOrdered i)
    (D.output i v)
  have hz' : Graph (A.power p) (D.term i v) (A.P (Icc (D.outputLow i) (D.outputHigh i)) z) := by
    have h : Graph (A.power p) (A.P (Icc (D.outputLow i) (D.outputHigh i)) (D.term i v))
        (A.P (Icc (D.outputLow i) (D.outputHigh i)) z) :=
      projectionGraph measurableSet_Icc (powerMeas p) hz
    rwa [D.output] at h
  have hO : 0 ≤ (1 + D.outputHigh i) ^ p := by
    apply Real.rpow_nonneg
    linarith [D.outputNonnegative i, D.outputOrdered i]
  refine ⟨z, hz, graphUnique hz' hz, hzn.trans ?_⟩
  calc
    _ = (1 + D.outputHigh i)^p * ‖D.term i (P v)‖ := by rw [D.input]
    _ ≤ (1 + D.outputHigh i)^p * (D.normBound * ‖P v‖) :=
      mul_le_mul_of_nonneg_left (D.localNorm i (P v)) hO
    _ ≤ (1 + D.outputHigh i)^p * (D.normBound * ((1 + D.inputLow i)^(-q) * ‖P w‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv D.normBound_nonnegative) hO
    _ = (bandWeight (D.inputLow i) (D.outputHigh i) p q * D.normBound) * ‖P w‖ := by
      unfold bandWeight
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hM i) D.normBound_nonnegative) (norm_nonneg _)

private theorem summable_graph_images {z : ι → H.E}
    (hz : ∀ i, A.P (Icc (D.outputLow i) (D.outputHigh i)) (z i) = z i)
    (hs : Summable fun i => ‖z i‖ ^ 2) : Summable z := by
  apply summable_iff_vanishing_norm.mpr
  intro ε hε
  have hD : 0 < D.outputBound + 1 := by linarith [D.outputBound_nonnegative]
  obtain ⟨s, hs'⟩ := summable_iff_vanishing_norm.mp hs (ε^2 / (D.outputBound + 1))
    (div_pos (pow_pos hε _) hD)
  refine ⟨s, fun t ht => (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_⟩
  have h := hs' t ht
  have hn : 0 ≤ ∑ i ∈ t, ‖z i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_of_nonneg hn] at h
  have hh := (lt_div_iff₀ hD).mp h
  exact (D.outputSquares t z hz).trans_lt (by linarith [hh, hn])

/-- Uniform graph control at the stated orders, including the full
unchanged complement. The constant does not depend on the input vector or
on a number of dyads. -/
theorem graphBound (hA : A.nonnegative) {p q M : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q)
    (hM : ∀ i, bandWeight (D.inputLow i) (D.outputHigh i) p q ≤ M)
    {v w : H.E} (hw : Graph (A.power q) v w) :
    A.graphBound p (U v)
      ((1 + Real.sqrt (D.outputBound * ((M * D.normBound) ^ 2 * D.inputBound))) * ‖w‖) := by
  choose z hz hsupport hnorm using D.term_graph hp (hp.trans hpq) hM hw
  let K := (M * D.normBound) ^ 2 * D.inputBound
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) D.inputBound_nonnegative
  have hterm (s : Finset ι) : ∑ i ∈ s, ‖z i‖ ^ 2 ≤ K * ‖w‖ ^ 2 := by
    calc
      _ ≤ ∑ i ∈ s, ((M * D.normBound) * ‖A.P (Icc (D.inputLow i) (D.inputHigh i)) w‖) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hnorm i) 2
      _ = (M * D.normBound) ^ 2 *
          ∑ i ∈ s, ‖A.P (Icc (D.inputLow i) (D.inputHigh i)) w‖ ^ 2 := by
        simp only [mul_pow, Finset.mul_sum]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (D.inputSquares s w) (sq_nonneg (M * D.normBound))
        simpa only [K, mul_assoc] using h
  have hs : Summable fun i => ‖z i‖ ^ 2 := summable_of_sum_le (fun _ => sq_nonneg _) hterm
  have hsum := (D.summable_graph_images hsupport hs).hasSum
  have hclosed : IsClosed {y : H.E × H.E | Graph (A.power p) y.1 y.2} := by
    rw [show {y : H.E × H.E | Graph (A.power p) y.1 y.2} = (A.power p).graph by
      ext y
      exact QG.Recognition.graphMem]
    exact powerClosed A p
  have hcorr : Graph (A.power p) (U v - v) (∑' i, z i) :=
    graph_sum hclosed (D.strongSum v) hsum hz
  have hzn : ‖∑' i, z i‖ ^ 2 ≤ (D.outputBound * K) * ‖w‖ ^ 2 := by
    apply le_of_tendsto_of_tendsto' (hsum.norm.pow 2) tendsto_const_nhds
    intro s
    have h := mul_le_mul_of_nonneg_left (hterm s) D.outputBound_nonnegative
    exact (D.outputSquares s z hsupport).trans (by simpa only [mul_assoc] using h)
  have hzle : ‖∑' i, z i‖ ≤ Real.sqrt (D.outputBound * K) * ‖w‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (mul_nonneg D.outputBound_nonnegative hK)]
    exact hzn
  obtain ⟨w₀, hw₀, h₀⟩ := powerMono hA hpq hw
  have hfin := QG.Recognition.graphMem.mpr
    ((A.power p).graph.add_mem (QG.Recognition.graphMem.mp hcorr) (QG.Recognition.graphMem.mp hw₀))
  change Graph (A.power p) (U v - v + v) ((∑' i, z i) + w₀) at hfin
  rw [sub_add_cancel] at hfin
  refine ⟨_, hfin, (norm_add_le _ _).trans ?_⟩
  calc
    _ ≤ Real.sqrt (D.outputBound * K) * ‖w‖ + ‖w‖ := add_le_add hzle h₀
    _ = _ := by unfold K; ring

/-- A single uniform polynomial comparison of the upper output weight and
the lower input weight gives the exact corresponding power loss. -/
theorem graphControl (hA : A.nonnegative) {M k : ℝ} (hM : 0 < M) (hk : 1 ≤ k)
    (hband : ∀ i, 1 + D.outputHigh i ≤ M * (1 + D.inputLow i) ^ k) :
    GraphControl A U := by
  intro p hp
  have hpq : p ≤ k * p := by nlinarith
  have hratio (i : ι) : bandWeight (D.inputLow i) (D.outputHigh i) p (k * p) ≤ M ^ p := by
    have hl : 0 < 1 + D.inputLow i := by linarith [D.inputNonnegative i]
    have hu : 0 ≤ 1 + D.outputHigh i := by linarith [D.outputNonnegative i, D.outputOrdered i]
    calc
      _ ≤ (M * (1 + D.inputLow i) ^ k) ^ p * (1 + D.inputLow i) ^ (-(k * p)) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu (hband i) hp) (Real.rpow_nonneg hl.le _)
      _ = _ := by
        rw [Real.mul_rpow hM.le (Real.rpow_nonneg hl.le _), ← Real.rpow_mul hl.le,
          mul_assoc, ← Real.rpow_add hl, add_neg_cancel, Real.rpow_zero, mul_one]
  let C := 1 + Real.sqrt (D.outputBound * ((M ^ p * D.normBound) ^ 2 * D.inputBound))
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)
  refine ⟨k * p, C, hp.trans hpq, hC, fun v => ?_⟩
  exact D.graphBound hA hp hpq hratio ⟨v.property, rfl⟩

end PlacementBands

end QG.Scalar.Microscopic
