import QG.Scalar.Scattering.Radial.OccupationLogMass
import QG.Scalar.Scattering.PhaseSpace.Conservation

/-! Compact rest shapes and the physical shell measure in total and rest-shape
coordinates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

private def restShapes (n : ℕ) : Set (Shell (2+n)) := {q | total q = (1, 0)}

abbrev RestShapes (n : ℕ) := ↥(restShapes n)

private theorem continuous_occupationTotal (n : ℕ) : Continuous (total (n := n)) := by
  unfold total nullVec
  fun_prop

private theorem isClosed_restShapes (n : ℕ) : IsClosed (restShapes n) :=
  isClosed_singleton.preimage (continuous_occupationTotal (2+n))

instance (n : ℕ) : CompactSpace (RestShapes n) := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : Shell (2+n)) 1).of_isClosed_subset (isClosed_restShapes n) ?_
  intro q hq
  have hq' : (∑ i, ‖q i‖) = 1 := by
    change total q = (1, 0) at hq
    simpa only [total, Prod.fst_sum, nullVec] using congrArg Prod.fst hq
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one, ← hq']
  exact fun i => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

theorem restShapes_total {n : ℕ} (q : RestShapes n) : total q.val = (1, 0) := q.property

private theorem restShapes_embedding (n : ℕ) : MeasurableEmbedding (Subtype.val : RestShapes n → Shell (2+n)) :=
  MeasurableEmbedding.subtype_coe (isClosed_restShapes n).measurableSet

def restShapeVolume (n : ℕ) : Measure (RestShapes n) :=
  Measure.comap Subtype.val (occupationRestMeasure n)

theorem map_restShapeVolume (n : ℕ) :
    (restShapeVolume n).map Subtype.val = occupationRestMeasure n := by
  rw [restShapeVolume, (restShapes_embedding n).map_comap, Subtype.range_coe]
  exact Measure.restrict_eq_self_of_ae_mem (ae_occupationRestMeasure_total n)

instance (n : ℕ) : IsFiniteMeasure (restShapeVolume n) := by
  refine ⟨?_⟩
  have he := congrArg (fun μ : Measure (Shell (2+n)) => μ univ) (map_restShapeVolume n)
  rw [Measure.map_apply (restShapes_embedding n).measurable MeasurableSet.univ, preimage_univ] at he
  rw [he]
  exact measure_lt_top _ _

theorem ae_restShapeVolume_massShell (n : ℕ) :
    ∀ᵐ q ∂restShapeVolume n, massShell (q.val : Shell (2+n)) := by
  have h := ae_occupationRestMeasure_massShell n
  rw [← map_restShapeVolume n] at h
  exact (ae_map_iff (restShapes_embedding n).measurable.aemeasurable
    isOpen_massShell.measurableSet).mp h

/-- Reconstruct an active shell from its physical total and the unit rest shape. -/
def restShellAt {n : ℕ} (z : Four × RestShapes n) : Shell (2+n) :=
  shellAt z.2.val (invariantMass z.1) z.1

theorem measurable_restShellAt (n : ℕ) : Measurable (restShellAt (n := n)) := by
  refine Measurable.of_eval fun i => ?_
  have hq : Measurable (fun z : Four × RestShapes n => z.2.val i) :=
    (measurable_pi_apply i).comp ((restShapes_embedding n).measurable.comp measurable_snd)
  unfold restShellAt shellAt boostTo invariantMass minkowski nullVec
  fun_prop

theorem continuousAt_restShellAt {n : ℕ} {z : Four × RestShapes n}
    (hz : z.1 ∈ futureCone) : ContinuousAt (restShellAt (n := n)) z := by
  have hm : 0 < invariantMass z.1 := invariantMass_pos_of_future z.1 hz
  have hE : 0 < z.1.1 := (norm_nonneg _).trans_lt hz
  have hcM : Continuous (fun y : Four × RestShapes n => invariantMass y.1) := by
    unfold invariantMass minkowski
    fun_prop
  rw [continuousAt_pi]
  intro i
  have hq : Continuous (fun y : Four × RestShapes n => invariantMass y.1 • nullVec (y.2.val i)) := by
    have hcoord : Continuous (fun y : Four × RestShapes n => y.2.val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    unfold nullVec
    fun_prop
  have hcoef : ContinuousAt (fun y : Four × RestShapes n =>
      (((invariantMass y.1 • nullVec (y.2.val i)).1) +
        ⟪y.1.2, (invariantMass y.1 • nullVec (y.2.val i)).2⟫_ℝ /
          (y.1.1 + invariantMass y.1)) / invariantMass y.1) z := by
    refine (hq.fst.continuousAt.add ?_).div hcM.continuousAt hm.ne'
    exact ((continuous_fst.snd.inner hq.snd).continuousAt.div
      (continuous_fst.fst.add hcM).continuousAt (add_pos hE hm).ne')
  exact hq.snd.continuousAt.add (hcoef.smul continuous_fst.snd.continuousAt)

theorem total_restShellAt {n : ℕ} {z : Four × RestShapes n} (hz : z.1 ∈ futureCone) :
    total (restShellAt z) = z.1 :=
  total_shellAt _ (restShapes_total z.2) z.1 hz

theorem massShell_restShellAt {n : ℕ} {z : Four × RestShapes n} (hz : z.1 ∈ futureCone)
    (hshape : massShell z.2.val) : massShell (restShellAt z) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · have hrestore := congrFun (restShape_shellAt z.2.val (restShapes_total z.2) z.1 hz) i
    change restShape (restShellAt z) i = z.2.val i at hrestore
    apply hshape.1 i
    rw [← hrestore]
    have hzero : nullVec (0 : Space3) = 0 := by simp [nullVec]
    simp only [restShape, hi, hzero, rest, boostTo, Prod.fst_zero, Prod.snd_zero,
      inner_zero_right, zero_div, add_zero, zero_smul, smul_zero]
  · rw [total_restShellAt hz]
    exact invariantMass_pos_of_future _ hz

def restFibreWeight (n : ℕ) (P : Four) : ℝ≥0∞ := ENNReal.ofReal (invariantMass P ^ (2*n))

theorem measurable_restFibreWeight (n : ℕ) : Measurable (restFibreWeight n) := by
  unfold restFibreWeight invariantMass minkowski
  fun_prop

theorem restFibreWeight_ne_top (n : ℕ) (P : Four) : restFibreWeight n P ≠ ⊤ :=
  ENNReal.ofReal_ne_top

def restTotalMeasure (n : ℕ) : Measure Four :=
  (volume.restrict futureCone).withDensity (restFibreWeight n)

instance (n : ℕ) : SigmaFinite (restTotalMeasure n) := by
  unfold restTotalMeasure
  exact SigmaFinite.withDensity_of_ne_top' (restFibreWeight_ne_top n)

theorem lintegral_restShapeVolume (n : ℕ) {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q : RestShapes n, F q.val ∂restShapeVolume n) = ∫⁻ q, F q ∂occupationRestMeasure n := by
  rw [← map_restShapeVolume n]
  exact (lintegral_map hF (restShapes_embedding n).measurable).symm

theorem lintegral_occupationFibreMeasure_restShape (n : ℕ) {P : Four} (hP : P ∈ futureCone)
    {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂occupationFibreMeasure n P) =
      restFibreWeight n P * ∫⁻ q : RestShapes n, F (restShellAt (P, q)) ∂restShapeVolume n := by
  let G : Shell (2+n) → ℝ≥0∞ := fun q => F (shellAt q (invariantMass P) P)
  have hG : Measurable G := hF.comp (measurable_shellAt_fixed _ _)
  rw [lintegral_occupationFibreMeasure n P hF, occupationFibreIntegral_shellAt n P hP hF,
    ← lintegral_occupationRestMeasure n hG, ← lintegral_restShapeVolume n hG]
  rfl

theorem occupationSpectralMeasure_eq_map_rest (n : ℕ) :
    occupationSpectralMeasure n =
      Measure.map restShellAt ((restTotalMeasure n).prod (restShapeVolume n)) := by
  apply Measure.ext_of_lintegral
  intro F hF
  have hG : Measurable (fun z : Four × RestShapes n => F (restShellAt z)) :=
    hF.comp (measurable_restShellAt n)
  rw [lintegral_occupationSpectralMeasure n hF, lintegral_map hF (measurable_restShellAt n),
    lintegral_prod _ hG.aemeasurable, restTotalMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_restFibreWeight n)
      hG.lintegral_prod_right',
    ← lintegral_indicator isOpen_futureCone.measurableSet]
  apply lintegral_congr
  intro P
  by_cases hP : P ∈ futureCone
  · rw [indicator_of_mem hP]
    exact (lintegral_occupationFibreMeasure n P hF).symm.trans
      (lintegral_occupationFibreMeasure_restShape n hP hF)
  · rw [indicator_of_notMem hP]
    exact occupationFibreIntegral_eq_zero_outside n hP F

end QG.Scalar.Scattering
