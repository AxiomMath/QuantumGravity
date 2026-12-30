import QG.Scalar.Fields.SplitStress.LabSplitBumps
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! Space-time averages of continuous split-row integrands. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff Convolution

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Canonical.AppliedStress

set_option autoImplicit false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Average a split-row integrand in time and space against the prescribed profiles. -/
def labSplitIntegral (R : Smoothing) (ρ : ℝ) (F : Mat3 → ℝ → Space3 → E)
    (h : Mat3) (r : Space3) : E :=
  ∫ p : ℝ × Space3, (timeBump R ρ p.1 * centerBump R ρ r p.2) • F h p.1 p.2

variable {R : Smoothing} {ρ : ℝ} {F : Mat3 → ℝ → Space3 → E}

private theorem labSplitTime_compact (hρ : 0 < ρ) :
    HasCompactSupport (timeBump R ρ) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    ((labSplit_timeShape R hρ).2.1.trans Ioo_subset_Icc_self)

private theorem labSplitCenter_compact (hρ : 0 < ρ) (r : Space3) :
    HasCompactSupport (centerBump R ρ r) := by
  rw [← funext (labSplit_centerFormula R hρ r)]
  exact (labSplit_centerShape R hρ r).2.1

private theorem labSplitCenter_smooth (hρ : 0 < ρ) (r : Space3) :
    ContDiff ℝ ∞ (centerBump R ρ r) := by
  rw [← funext (labSplit_centerFormula R hρ r)]
  exact (labSplitSpace R ρ hρ r).smooth ⊤

omit [NormedSpace ℝ E] in
private theorem labSplitField_continuous
    (hF : ContinuousOn (fun p : Mat3 × ℝ × Space3 => F p.1 p.2.1 p.2.2) {p | p.1.PosDef})
    {h : Mat3} (hh : h.PosDef) :
    Continuous (fun p : ℝ × Space3 => F h p.1 p.2) :=
  hF.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => hh)

private theorem labSplitIntegrand_zero (h : Mat3) (r : Space3) (p : ℝ × Space3)
    (hp : p ∉ tsupport (timeBump R ρ) ×ˢ tsupport (centerBump R ρ r)) :
    (timeBump R ρ p.1 * centerBump R ρ r p.2) • F h p.1 p.2 = 0 := by
  by_cases ht : p.1 ∈ tsupport (timeBump R ρ)
  · have hs : p.2 ∉ tsupport (centerBump R ρ r) := fun hs => hp ⟨ht, hs⟩
    rw [image_eq_zero_of_notMem_tsupport hs, mul_zero, zero_smul]
  · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul, zero_smul]

/-- Each fixed positive frame and spatial centre gives an integrable split row. -/
theorem labSplitIntegrable (hρ : 0 < ρ)
    (hF : ContinuousOn (fun p : Mat3 × ℝ × Space3 => F p.1 p.2.1 p.2.2) {p | p.1.PosDef})
    {h : Mat3} (hh : h.PosDef) (r : Space3) :
    Integrable (fun p : ℝ × Space3 =>
      (timeBump R ρ p.1 * centerBump R ρ r p.2) • F h p.1 p.2) := by
  apply Continuous.integrable_of_hasCompactSupport
  · have ht := ((labSplit_timeShape R hρ).1 0).continuous
    have hs := (labSplitCenter_smooth (R := R) hρ r).continuous
    exact ((ht.comp continuous_fst).mul (hs.comp continuous_snd)).smul
      (labSplitField_continuous hF hh)
  · exact exists_compact_iff_hasCompactSupport.mp
      ⟨_, (labSplitTime_compact (R := R) hρ).prod (labSplitCenter_compact (R := R) hρ r),
        labSplitIntegrand_zero h r⟩

/-- With the spatial centre fixed, the average varies continuously on positive frames. -/
theorem labSplitIntegral_continuousOn (hρ : 0 < ρ)
    (hF : ContinuousOn (fun p : Mat3 × ℝ × Space3 => F p.1 p.2.1 p.2.2) {p | p.1.PosDef})
    (r : Space3) :
    ContinuousOn (fun h : Mat3 => labSplitIntegral R ρ F h r) {h | h.PosDef} := by
  apply continuousOn_integral_of_compact_support
    ((labSplitTime_compact (R := R) hρ).prod (labSplitCenter_compact (R := R) hρ r))
  · have ht := ((labSplit_timeShape R hρ).1 0).continuous
    have hs := (labSplitCenter_smooth (R := R) hρ r).continuous
    exact (((ht.comp (continuous_fst.comp continuous_snd)).mul
      (hs.comp (continuous_snd.comp continuous_snd))).continuousOn).smul
      (hF.mono (fun p hp => hp.1))
  · exact fun h p _ hp => labSplitIntegrand_zero h r p hp

/-- At a positive frame, the average is smooth in the spatial centre. -/
theorem labSplitIntegral_smooth (hρ : 0 < ρ)
    (hF : ContinuousOn (fun p : Mat3 × ℝ × Space3 => F p.1 p.2.1 p.2.2) {p | p.1.PosDef})
    {h : Mat3} (hh : h.PosDef) :
    ContDiff ℝ ∞ (labSplitIntegral R ρ F h) := by
  let G (a : Space3) : E := ∫ s : ℝ, timeBump R ρ s • F h s a
  let K (a : Space3) : ℝ := centerBump R ρ 0 (-a)
  have hG : Continuous G := by
    rw [← continuousOn_univ]
    apply continuousOn_integral_of_compact_support (labSplitTime_compact (R := R) hρ)
    · have ht := ((labSplit_timeShape R hρ).1 0).continuous
      have hfield := (labSplitField_continuous hF hh).comp
        (continuous_snd.prodMk continuous_fst : Continuous (fun p : Space3 × ℝ => (p.2, p.1)))
      exact ((ht.comp continuous_snd).smul hfield).continuousOn
    · intro a s _ hs
      rw [image_eq_zero_of_notMem_tsupport hs, zero_smul]
  have hK : ContDiff ℝ ∞ K :=
    (labSplitCenter_smooth (R := R) hρ 0).comp contDiff_neg
  have hKcompact : HasCompactSupport K := by
    apply exists_compact_iff_hasCompactSupport.mp
    refine ⟨Metric.closedBall 0 ρ, isCompact_closedBall _ _, fun a ha => ?_⟩
    rw [show K a = labSplitSpace R ρ hρ 0 (-a) from
      (labSplit_centerFormula R hρ 0 (-a)).symm]
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    apply ha
    have hb := (labSplit_centerShape R hρ 0).2.2.1 hs
    rw [Metric.mem_ball, dist_zero_right, norm_neg] at hb
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hb.le
  have hconv : labSplitIntegral R ρ F h =
      G ⋆[(ContinuousLinearMap.lsmul ℝ ℝ (E := E)).flip] K := by
    funext r
    unfold labSplitIntegral MeasureTheory.convolution
    rw [Measure.volume_eq_prod, integral_prod_symm _ (labSplitIntegrable hρ hF hh r)]
    apply integral_congr_ae (ae_of_all _ fun a => ?_)
    change (∫ s : ℝ, (timeBump R ρ s * centerBump R ρ r a) • F h s a) = K (r - a) • G a
    have htranslate : K (r - a) = centerBump R ρ r a := by
      simp only [K, centerBump, sub_zero, neg_sub]
    rw [htranslate]
    dsimp only [G]
    rw [← integral_smul]
    apply integral_congr_ae (ae_of_all _ fun s => ?_)
    rw [smul_smul, mul_comm]
  rw [hconv]
  exact hKcompact.contDiff_convolution_right _ hG.locallyIntegrable hK

end QG.Scalar.Fields
