import QG.Scalar.Fields.Slices.CompactCoefficientLoad

/-! Joint time and translation smoothness of bounded loads of compact
spatial coefficients. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology BoundedContinuousFunction Pointwise

namespace QG.Scalar.Fields
open ScalarModel

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private abbrev SpatialValue := Space3 →ᵇ ℝ

private def translatedWeight (w : ScalarModel.Four → ℝ) (p : ScalarModel.Four) (r : Space3) : ℝ :=
  w (p.1,r - p.2)

private theorem translatedWeight_contDiff {w : ScalarModel.Four → ℝ} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun q : ScalarModel.Four × Space3 => translatedWeight w q.1 q.2) :=
  hw.comp ((contDiff_fst.comp contDiff_fst).prodMk
    (contDiff_snd.sub (contDiff_snd.comp contDiff_fst)))

theorem translatedCompactWeight_integrable {w : ScalarModel.Four → ℝ} (hw : ContDiff ℝ ∞ w)
    {K : Set Space3} (hK : IsCompact K) (hz : ∀ t r, r ∉ K → w (t,r) = 0) (p : ScalarModel.Four) :
    Integrable (fun r : Space3 => w (p.1,r - p.2)) := by
  have hcont : Continuous (fun r : Space3 => w (p.1,r - p.2)) :=
    hw.continuous.comp (continuous_const.prodMk (continuous_id.sub continuous_const))
  apply hcont.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (hK.add (isCompact_singleton (x := p.2)))
  intro r hr
  apply hz
  intro h
  exact hr ⟨r - p.2, h, p.2, mem_singleton _, sub_add_cancel _ _⟩

/-- The coefficient family translated in space, acting by the exact
whole-space integral on bounded continuous functions. -/
def translatedCompactLoad {w : ScalarModel.Four → ℝ} (hw : ContDiff ℝ ∞ w)
    {K : Set Space3} (hK : IsCompact K) (p : ScalarModel.Four) :
    SpatialValue →L[ℝ] ℝ :=
  let hC := hK.add (isCompact_singleton (x := p.2))
  letI := isCompact_iff_compactSpace.mp hC
  compactCoefficientLoad hC
    (compactSection (fun q : ScalarModel.Four × Space3 => translatedWeight w q.1 q.2)
      (translatedWeight_contDiff hw).continuous p)

theorem translatedCompactLoad_apply {w : ScalarModel.Four → ℝ} (hw : ContDiff ℝ ∞ w)
    {K : Set Space3} (hK : IsCompact K) (hz : ∀ t r, r ∉ K → w (t,r) = 0)
    (p : ScalarModel.Four) (f : SpatialValue) :
    translatedCompactLoad hw hK p f = ∫ r, w (p.1,r - p.2) * f r := by
  let := isCompact_iff_compactSpace.mp (hK.add (isCompact_singleton (x := p.2)))
  unfold translatedCompactLoad
  apply compactCoefficientLoad_eq_integral
  intro r hr
  apply hz
  intro hm
  exact hr ⟨r-p.2,hm,p.2,mem_singleton _,sub_add_cancel _ _⟩

theorem translatedCompactLoad_contDiff {w : ScalarModel.Four → ℝ} (hw : ContDiff ℝ ∞ w)
    {K : Set Space3} (hK : IsCompact K) (hz : ∀ t r, r ∉ K → w (t,r) = 0) :
    ContDiff ℝ ∞ (translatedCompactLoad hw hK) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  let C := K + Metric.closedBall p.2 1
  have hC : IsCompact C := hK.add (isCompact_closedBall _ _)
  let := isCompact_iff_compactSpace.mp hC
  let f (q : ScalarModel.Four × Space3) := translatedWeight w q.1 q.2
  have hf : ContDiff ℝ ∞ f := translatedWeight_contDiff hw
  have hg := contDiff_compactCoefficientLoad hC hf
  apply hg.contDiffAt.congr_of_eventuallyEq
  have hN : ∀ᶠ q : ScalarModel.Four in 𝓝 p, q.2 ∈ Metric.closedBall p.2 1 :=
    continuous_snd.continuousAt.eventually (Metric.closedBall_mem_nhds _ zero_lt_one)
  filter_upwards [hN] with q hq
  ext F
  rw [compactCoefficientLoad_eq_integral hC hf.continuous q
    (fun r hr => hz _ _ (fun hm => hr ⟨r-q.2,hm,q.2,hq,sub_add_cancel _ _⟩))]
  exact translatedCompactLoad_apply hw hK hz q F

end QG.Scalar.Fields
