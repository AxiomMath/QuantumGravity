import QG.Recognition.Weak

/-! Bounded energy readings and the exact comparison with the ENNReal tails. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {ι : Type} {l : Filter ι} {μ : Measure ℝ} {b e : ℝ}

def clip (b e : ℝ) := max 0 (min e b)

def cost (b e : ℝ) : ℂ := clip b e

def clippedRoot (b e : ℝ) : ℂ := Real.sqrt (clip b e)

theorem clipNonneg (b e : ℝ) : 0 ≤ clip b e := le_max_left _ _

theorem clipLe (hb : 0 ≤ b) (e : ℝ) : clip b e ≤ b := max_le hb (min_le_right _ _)

theorem clipLtId (he : 0 ≤ e) (b : ℝ) : clip b e ≤ e := max_le he (min_le_left _ _)

theorem clipEq (he : 0 ≤ e) (hb : e ≤ b) : clip b e = e := by
  rw [clip, min_eq_left hb, max_eq_right he]

theorem costCont (b : ℝ) : Continuous (cost b) := by unfold cost clip; fun_prop

theorem costBound (hb : 0 ≤ b) (x : ℝ) : ‖cost b x‖ ≤ b := by
  rw [cost, Complex.norm_real, Real.norm_of_nonneg (clipNonneg _ _)]
  exact clipLe hb _

theorem costBB (hb : 0 ≤ b) : IsBoundedBorel (cost b) :=
  ⟨(costCont b).measurable, b, costBound hb⟩

theorem clippedContinuous (b : ℝ) : Continuous (clippedRoot b) := by
  unfold clippedRoot clip
  fun_prop

theorem clippedBB (hb : 0 ≤ b) : IsBoundedBorel (clippedRoot b) := by
  refine ⟨(clippedContinuous b).measurable, Real.sqrt b, fun x => ?_⟩
  rw [clippedRoot, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (clipLe hb x)

theorem clipInt (μ : Measure ℝ) [IsFiniteMeasure μ] (hb : 0 ≤ b) :
    Integrable (clip b) μ := by
  apply Integrable.of_bound (C := b)
  · unfold clip; fun_prop
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (clipNonneg _ _)]
    exact clipLe hb _

theorem clipReading {ν : ι → Measure ℝ} (hw : WeakReadings l ν μ) (hb : 0 ≤ b) :
    Tendsto (fun i => ∫ e, clip b e ∂ν i) l (𝓝 (∫ e, clip b e ∂μ)) := by
  have he := hw _ (costCont b) (costBB hb)
  simp only [cost, integral_complex_ofReal] at he
  simpa only [Function.comp_def, Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp he

theorem clipTendsto (hp : ∀ᵐ x ∂μ, 0 ≤ x) (hi : Integrable (fun x => x) μ) :
    Tendsto (fun b => ∫ x, clip b x ∂μ) atTop (𝓝 (∫ x, x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => x) _ _ hi
  · filter_upwards [hp] with x hx
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop x).mono fun _ h => (clipEq hx h).symm)
  · exact Eventually.of_forall fun b => by unfold clip; fun_prop
  · refine Eventually.of_forall fun b => ?_
    filter_upwards [hp] with x hx
    rw [Real.norm_of_nonneg (clipNonneg _ _)]
    exact clipLtId hx b

def tailEnergy (μ : Measure ℝ) (M : ℝ) := ∫ e in Set.Ioi M, e ∂μ

theorem tailReading (hi : Integrable (fun x => x) μ) (hb : 0 ≤ b) :
    (∫⁻ x in Set.Ioi b, ENNReal.ofReal x ∂μ) = ENNReal.ofReal (tailEnergy μ b) := by
  apply (ofReal_integral_eq_lintegral_ofReal hi.integrableOn _).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using
    hb.trans (show b < x from hx).le

theorem tailControl {ν : ι → Measure ℝ} (hi : ∀ i, Integrable (fun x => x) (ν i)) :
    QG.Targets.FirstMomentTail l ν ↔
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in l, tailEnergy (ν i) M < ε := by
  constructor
  · intro h ε hε
    obtain ⟨M, hm, he⟩ := h _ (ENNReal.ofReal_pos.mpr hε)
    refine ⟨M, hm, ?_⟩
    filter_upwards [he] with i hh
    rwa [tailReading (hi i) hm, ENNReal.ofReal_lt_ofReal_iff hε] at hh
  · intro h ε hε
    obtain ⟨r, _, hr, hr'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    obtain ⟨M, hm, he⟩ := h r (ENNReal.ofReal_pos.mp hr)
    refine ⟨M, hm, ?_⟩
    filter_upwards [he] with i hh
    rw [tailReading (hi i) hm]
    exact (ENNReal.ofReal_le_ofReal hh.le).trans_lt hr'

variable [IsFiniteMeasure μ] (hp : ∀ᵐ x ∂μ, 0 ≤ x) (hi : Integrable (fun x => x) μ)
include hp hi

theorem tailBelow (hb : 0 ≤ b) :
    tailEnergy μ (2*b) ≤ 2 * ((∫ x, x ∂μ) - ∫ x, clip b x ∂μ) := by
  have hc := clipInt μ hb
  rw [tailEnergy, ← integral_indicator measurableSet_Ioi, ← integral_sub hi hc, ← integral_const_mul]
  apply integral_mono_ae (hi.indicator measurableSet_Ioi) ((hi.sub hc).const_mul _)
  filter_upwards [hp] with x hx
  by_cases h : x ∈ Set.Ioi (2*b)
  · rw [Set.indicator_of_mem h]
    change 2*b < x at h
    change x ≤ 2 * (x - clip b x)
    linarith [clipLe hb x]
  rw [Set.indicator_of_notMem h]
  exact mul_nonneg zero_le_two (sub_nonneg.mpr (clipLtId hx _))

theorem tailAbove {a : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x, x ∂μ) - (∫ x, clip b x ∂μ) ≤ tailEnergy μ a := by
  have hc := clipInt μ (ha.trans hab)
  rw [tailEnergy, ← integral_indicator measurableSet_Ioi, ← integral_sub hi hc]
  apply integral_mono_ae (hi.sub hc) (hi.indicator measurableSet_Ioi)
  filter_upwards [hp] with x hx
  by_cases h : x ∈ Set.Ioi a
  · rw [Set.indicator_of_mem h]
    exact sub_le_self _ (clipNonneg _ _)
  rw [Set.indicator_of_notMem h]
  have he : x ≤ a := le_of_not_gt h
  exact sub_nonpos.mpr (clipEq hx (he.trans hab)).ge

end QG.Recognition
