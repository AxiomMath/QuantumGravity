import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxEnvelopeTranslationGraph
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Strong continuity of the phase and spatial translation orbit in the original
priced graph follows from unit phase bounds and dominated convergence. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

private def envelopeTranslationPhase (x : ℝ × Space3) (l : ℤ) (k : Space3) : ℂ :=
  cis ((l : ℝ) * x.1 + ⟪k,x.2⟫_ℝ)

private theorem continuous_envelopeTranslationPhase (l : ℤ) (k : Space3) :
    Continuous (fun x => envelopeTranslationPhase x l k) := by
  unfold envelopeTranslationPhase cis
  fun_prop

private theorem measurable_envelopeTranslationPhase (x : ℝ × Space3) (l : ℤ) :
    Measurable (envelopeTranslationPhase x l) := by
  apply Continuous.measurable
  unfold envelopeTranslationPhase cis
  fun_prop

private theorem enorm_envelopeTranslationPhase (x : ℝ × Space3) (l : ℤ) (k : Space3) :
    ‖envelopeTranslationPhase x l k‖ₑ = 1 := by
  rw [← ofReal_norm]
  unfold envelopeTranslationPhase cis
  rw [Complex.norm_exp_I_mul_ofReal, ENNReal.ofReal_one]

private theorem enorm_complex_two : ‖(2 : ℂ)‖ₑ = 2 := by
  rw [← ofReal_norm, Complex.norm_ofNat]
  norm_num

private theorem eLpNorm_translationDifference (x₀ x : ℝ × Space3) (l : ℤ)
    {f : Space3 → ℂ} (hf : AEStronglyMeasurable f volume) (p : ℝ≥0∞) :
    eLpNorm (fun k => (envelopeTranslationPhase x l k - envelopeTranslationPhase x₀ l k) * f k) p volume ≤
      2 * eLpNorm f p volume := by
  calc
    _ ≤ eLpNorm (fun k => (2 : ℂ) * f k) p volume := by
      apply eLpNorm_mono
      · exact ((measurable_envelopeTranslationPhase x l).sub (measurable_envelopeTranslationPhase x₀ l)
          ).aestronglyMeasurable.mul hf
      · intro k
        simp only [norm_mul, Complex.norm_ofNat]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        calc
          ‖envelopeTranslationPhase x l k - envelopeTranslationPhase x₀ l k‖ ≤
              ‖envelopeTranslationPhase x l k‖ + ‖envelopeTranslationPhase x₀ l k‖ := norm_sub_le _ _
          _ = 2 := by unfold envelopeTranslationPhase cis; rw [Complex.norm_exp_I_mul_ofReal, Complex.norm_exp_I_mul_ofReal]; norm_num
    _ = _ := by
      change eLpNorm ((2 : ℂ) • f) p volume = _
      rw [eLpNorm_const_smul, enorm_complex_two]

private theorem tendsto_eLpNorm_translationDifference (x₀ : ℝ × Space3) (l : ℤ)
    {f : Space3 → ℂ} {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) (hf : MemLp f p volume) :
    Tendsto (fun x => eLpNorm (fun k => (envelopeTranslationPhase x l k - envelopeTranslationPhase x₀ l k) * f k)
      p volume) (𝓝 x₀) (𝓝 0) := by
  let g (x : ℝ × Space3) (k : Space3) := (envelopeTranslationPhase x l k - envelopeTranslationPhase x₀ l k) * f k
  have hm (x : ℝ × Space3) : AEStronglyMeasurable (g x) volume :=
    ((measurable_envelopeTranslationPhase x l).sub (measurable_envelopeTranslationPhase x₀ l)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  have hpow : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have h₂ : MemLp (fun k => (2 : ℂ) * f k) p volume := by
    change MemLp ((2 : ℂ) • f) p volume
    exact hf.const_smul (2 : ℂ)
  have hdom : (∫⁻ k : Space3, ‖(2 : ℂ) * f k‖ₑ ^ p.toReal) ≠ ∞ := by
    intro he
    have hn := h₂.eLpNorm_lt_top.ne
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp' h₂.aestronglyMeasurable, he,
      ENNReal.top_rpow_of_pos (one_div_pos.mpr hpow)] at hn
    exact hn rfl
  have hdc : Tendsto (fun x => ∫⁻ k : Space3, ‖g x k‖ₑ ^ p.toReal) (𝓝 x₀) (𝓝 0) := by
    have h := tendsto_lintegral_filter_of_dominated_convergence'
      (l := 𝓝 x₀) (μ := (volume : Measure Space3)) (f := fun _ => 0)
      (F := fun x k => ‖g x k‖ₑ ^ p.toReal) (fun k => ‖(2 : ℂ) * f k‖ₑ ^ p.toReal)
      (.of_forall fun x => (hm x).enorm.pow_const _) ?_ hdom ?_
    · simpa only [lintegral_zero] using h
    · exact .of_forall fun x => .of_forall fun k => by
        apply ENNReal.rpow_le_rpow _ hpow.le
        simp only [g, enorm_mul, enorm_complex_two]
        apply mul_le_mul_left
        exact enorm_sub_le.trans_eq (by rw [enorm_envelopeTranslationPhase, enorm_envelopeTranslationPhase]; norm_num)
    · exact .of_forall fun k => by
        have hg : ContinuousAt (fun x => g x k) x₀ :=
          ((continuous_envelopeTranslationPhase l k).continuousAt.sub continuousAt_const).mul continuousAt_const
        have he : g x₀ k = 0 := by simp [g]
        have hcont : Continuous (fun a : ℝ≥0∞ => a ^ p.toReal) := ENNReal.continuous_rpow_const
        simpa only [he, enorm_zero, ENNReal.zero_rpow_of_pos hpow, Function.comp_def] using
          (hcont.tendsto ‖g x₀ k‖ₑ).comp
            ((continuous_enorm.tendsto (g x₀ k)).comp hg)
  have he (x : ℝ × Space3) := eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp' (hm x)
  change Tendsto (fun x => eLpNorm (g x) p volume) (𝓝 x₀) (𝓝 0)
  simp_rw [he]
  have hcont : Continuous (fun a : ℝ≥0∞ => a ^ (1 / p.toReal)) := ENNReal.continuous_rpow_const
  simpa only [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpow), Function.comp_def] using
    (hcont.tendsto 0).comp hdc

private theorem tendsto_auxModeCost_translationDifference {s : ℕ} (Q : ℝ) (x₀ : ℝ × Space3)
    {b : ModeDensity} (hcost : auxModeCost s Q b < ∞) :
    Tendsto (fun x => auxModeCost s Q (envelopeTranslateModes x b - envelopeTranslateModes x₀ b))
      (𝓝 x₀) (𝓝 0) := by
  let f := weightedMode s b
  let df := graphDerivative Q s b
  let g (x : ℝ × Space3) (l : ℤ) (k : Space3) :=
    (envelopeTranslationPhase x l k - envelopeTranslationPhase x₀ l k)
  let C (l : ℤ) := eLpNorm (f l) 1 volume + ∑ i : Axis,
    (eLpNorm (df i l) 1 volume + eLpNorm (df i l) 2 volume)
  let K (x : ℝ × Space3) (l : ℤ) := eLpNorm (fun k => g x l k * f l k) 1 volume +
    ∑ i : Axis, (eLpNorm (fun k => g x l k * df i l k) 1 volume +
      eLpNorm (fun k => g x l k * df i l k) 2 volume)
  have hK (x : ℝ × Space3) :
      auxModeCost s Q (envelopeTranslateModes x b - envelopeTranslateModes x₀ b) = ∑' l, K x l := by
    have h₀ (l : ℤ) : weightedMode s (envelopeTranslateModes x b - envelopeTranslateModes x₀ b) l =
        fun k => g x l k * f l k := by
      funext k
      simp only [g, f, envelopeTranslationPhase, weightedMode, Pi.sub_apply, envelopeTranslateModes]
      ring
    have h₁ (i : Axis) (l : ℤ) :
        graphDerivative Q s (envelopeTranslateModes x b - envelopeTranslateModes x₀ b) i l =
          fun k => g x l k * df i l k := by
      funext k
      simp only [graphDerivative, h₀, df]
      ring
    let m := envelopeTranslateModes x b - envelopeTranslateModes x₀ b
    change (∑' (l : ℤ), (eLpNorm (weightedMode s m l) 1 volume + ∑ i : Axis,
      (eLpNorm (graphDerivative Q s m i l) 1 volume +
        eLpNorm (graphDerivative Q s m i l) 2 volume))) = _
    dsimp only [m]
    simp only [K, h₀, h₁]
  have hCm (l : ℤ) : C l < ∞ :=
    (ENNReal.le_tsum l).trans_lt hcost
  have hfm (l : ℤ) : MemLp (f l) 1 volume := by
    have hm : eLpNorm (f l) 1 volume ≤ C l := le_add_of_nonneg_right bot_le
    exact hm.trans_lt (hCm l)
  have hdf (i : Axis) (l : ℤ) {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2) : MemLp (df i l) p volume := by
    let B (j : Axis) := eLpNorm (df j l) 1 volume + eLpNorm (df j l) 2 volume
    have hle : eLpNorm (df i l) p volume ≤ B i := by
      rcases hp with rfl | rfl
      · exact le_add_of_nonneg_right bot_le
      · exact le_add_of_nonneg_left bot_le
    exact (hle.trans ((Finset.single_le_sum (f := B) (fun _ _ => bot_le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left bot_le))).trans_lt (hCm l)
  have hBound (x : ℝ × Space3) (l : ℤ) : K x l ≤ 2 * C l := by
    unfold K C
    simp only [mul_add, g, Finset.mul_sum]
    exact add_le_add (eLpNorm_translationDifference x₀ x l (hfm l).aestronglyMeasurable 1)
      (Finset.sum_le_sum fun i _ => add_le_add
        (eLpNorm_translationDifference x₀ x l (hdf i l (Or.inl rfl)).aestronglyMeasurable 1)
        (eLpNorm_translationDifference x₀ x l (hdf i l (Or.inr rfl)).aestronglyMeasurable 2))
  have hLim (l : ℤ) : Tendsto (fun x => K x l) (𝓝 x₀) (𝓝 0) := by
    have hf₀ := tendsto_eLpNorm_translationDifference x₀ l (by norm_num) (by norm_num) (hfm l)
    have hd₀ (i : Axis) := tendsto_eLpNorm_translationDifference x₀ l (by norm_num)
      (by norm_num) (hdf i l (Or.inl rfl))
    have hd₁ (i : Axis) := tendsto_eLpNorm_translationDifference x₀ l (by norm_num)
      (by norm_num) (hdf i l (Or.inr rfl))
    simpa only [K, g, add_zero, Finset.sum_const_zero] using
      hf₀.add (tendsto_finsetSum Finset.univ fun i _ => (hd₀ i).add (hd₁ i))
  have hfin : (∫⁻ l : ℤ, 2 * C l ∂Measure.count) ≠ ∞ := by
    rw [lintegral_count, ENNReal.tsum_mul_left]
    exact (ENNReal.mul_lt_top (by norm_num) hcost).ne
  have hDC := tendsto_lintegral_filter_of_dominated_convergence'
    (μ := (Measure.count : Measure ℤ)) (f := fun _ => 0)
    (F := K) (fun l => 2 * C l) (.of_forall fun x => (Measurable.of_discrete : Measurable (K x)).aemeasurable)
    (.of_forall fun x => .of_forall (hBound x)) hfin (.of_forall hLim)
  simp_rw [hK]
  simpa only [lintegral_count, tsum_zero] using hDC

/-- The translated fixed graph varies continuously without any additional
weighted derivatives. -/
theorem continuous_envelopeTranslateModeGraph {Q : ℝ} (s : ℕ) (z : ModeGraph Q) :
    Continuous (fun x => envelopeTranslateModeGraph s x z) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, tendsto_iff_enorm_sub_tendsto_zero]
  have h₀ := (auxModeCost_graphDensity_le s z).trans_lt (ENNReal.mul_lt_top (by norm_num) enorm_lt_top)
  have hlim := tendsto_auxModeCost_translationDifference Q x₀ h₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) (fun x => ?_)
  refine (enorm_le_auxModeCost_graphDensity s _).trans_eq (auxModeCost_congr_ae fun l => ?_)
  filter_upwards [graphDensity_sub s (envelopeTranslateModeGraph s x z) (envelopeTranslateModeGraph s x₀ z) l,
    graphDensity_envelopeTranslateModeGraph s x z l, graphDensity_envelopeTranslateModeGraph s x₀ z l]
    with k h h₁ h₂
  refine h.trans ?_
  rw [h₁, h₂]
  rfl

end QG.Scalar.Geometry.AuxiliaryPrice
