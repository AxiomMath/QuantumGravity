import QG.Scalar.Measurements.Area.VacuumArea
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Smooth radial division on a segment through the common affine vertex. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

private def unitSegment : Set ℝ := Icc 0 1

private abbrev segmentMeasure := (volume : Measure ℝ).restrict unitSegment

local instance : IsFiniteMeasure segmentMeasure := ⟨by
  rw [segmentMeasure, Measure.restrict_apply_univ]
  exact isCompact_Icc.measure_lt_top⟩

universe u

private theorem compactUnitIntegral_section {E V : Type u}
    [TopologicalSpace E] [TopologicalSpace V] {F : E × ℝ → V} {p : E}
    (hF : ∀ s ∈ unitSegment, ContinuousAt F (p,s)) :
    ContinuousOn (fun s => F (p,s)) unitSegment := by
  intro s hs
  have hMap : ContinuousAt (fun r : ℝ => (p,r)) s := continuousAt_const.prodMk continuousAt_id
  exact ((hF s hs).comp (f := fun r : ℝ => (p,r)) hMap).continuousWithinAt

private theorem compactUnitIntegral_contDiffOn {E V : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {O : Set E} (hO : IsOpen O) (k : ℕ) {F : E × ℝ → V}
    (hF : ∀ p ∈ O ×ˢ unitSegment, ContDiffAt ℝ k F p) :
    ContDiffOn ℝ k (fun p => ∫ s, F (p,s) ∂segmentMeasure) O := by
  induction k generalizing V with
  | zero =>
    have hSec (p : E) (hp : p ∈ O) : ContinuousOn (fun s => F (p,s)) unitSegment :=
      compactUnitIntegral_section fun s hs => (hF (p,s) ⟨hp,hs⟩).continuousAt
    rw [Nat.cast_zero, contDiffOn_zero]
    intro p hp
    obtain ⟨r,hr,hrO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hp)
    have hr2 : 0 < r/2 := by linarith
    let K := Metric.closedBall p (r/2) ×ˢ unitSegment
    have hKO : K ⊆ O ×ˢ unitSegment := fun q hq =>
      ⟨hrO ((Metric.closedBall_subset_ball (by linarith)) hq.1),hq.2⟩
    have hC : ContinuousOn F K := fun q hq => (hF q (hKO hq)).continuousAt.continuousWithinAt
    obtain ⟨B,hB⟩ := ((isCompact_closedBall p (r/2)).prod isCompact_Icc).exists_bound_of_continuousOn hC
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_of_dominated (μ := segmentMeasure) (bound := fun _ => B)
    · filter_upwards [hO.mem_nhds hp] with q hq
      exact (hSec q hq).aestronglyMeasurable isClosed_Icc.measurableSet
    · filter_upwards [Metric.ball_mem_nhds p hr2] with q hq
      filter_upwards [ae_restrict_mem (μ := volume) isClosed_Icc.measurableSet] with s hs
      exact hB (q,s) ⟨Metric.ball_subset_closedBall hq,hs⟩
    · exact integrable_const B
    · filter_upwards [ae_restrict_mem (μ := volume) isClosed_Icc.measurableSet] with s hs
      have hMap : ContinuousAt (fun q : E => (q,s)) p := continuousAt_id.prodMk continuousAt_const
      exact (hF (p,s) ⟨hp,hs⟩).continuousAt.comp (f := fun q : E => (q,s)) hMap
  | succ k ih =>
    have hSec (p : E) (hp : p ∈ O) : ContinuousOn (fun s => F (p,s)) unitSegment :=
      compactUnitIntegral_section fun s hs => (hF (p,s) ⟨hp,hs⟩).continuousAt
    let D (p : E × ℝ) : E →L[ℝ] V :=
      (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E ℝ)
    have hD (p : E × ℝ) (hp : p ∈ O ×ˢ unitSegment) : ContDiffAt ℝ k D p := by
      let T := (ContinuousLinearMap.compL ℝ E (E × ℝ) V).flip (ContinuousLinearMap.inl ℝ E ℝ)
      have hf : ContDiffAt ℝ k (fderiv ℝ F) p :=
        (hF p hp).fderiv_right (by exact_mod_cast (le_rfl : k+1 ≤ k+1))
      exact T.contDiff.contDiffAt.comp p hf
    have hDer (p : E) (hp : p ∈ O) : HasFDerivAt
        (fun q => ∫ s, F (q,s) ∂segmentMeasure) (∫ s, D (p,s) ∂segmentMeasure) p := by
      obtain ⟨r,hr,hrO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hp)
      have hr2 : 0 < r/2 := by linarith
      let K := Metric.closedBall p (r/2) ×ˢ unitSegment
      have hKO : K ⊆ O ×ˢ unitSegment := fun q hq =>
        ⟨hrO ((Metric.closedBall_subset_ball (by linarith)) hq.1),hq.2⟩
      have hC : ContinuousOn D K := fun q hq => (hD q (hKO hq)).continuousAt.continuousWithinAt
      obtain ⟨B,hB⟩ := ((isCompact_closedBall p (r/2)).prod isCompact_Icc).exists_bound_of_continuousOn hC
      have hDSec : ContinuousOn (fun s => D (p,s)) unitSegment := by
        intro s hs
        have hMap : ContinuousAt (fun r : ℝ => (p,r)) s := continuousAt_const.prodMk continuousAt_id
        exact ((hD (p,s) ⟨hp,hs⟩).continuousAt.comp (f := fun r : ℝ => (p,r)) hMap).continuousWithinAt
      apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := segmentMeasure)
        (s := Metric.ball p (r/2)) (bound := fun _ => B) (Metric.ball_mem_nhds p hr2)
      · filter_upwards [hO.mem_nhds hp] with q hq
        exact (hSec q hq).aestronglyMeasurable isClosed_Icc.measurableSet
      · exact (hSec p hp).integrableOn_compact isCompact_Icc
      · exact hDSec.aestronglyMeasurable isClosed_Icc.measurableSet
      · filter_upwards [ae_restrict_mem (μ := volume) isClosed_Icc.measurableSet] with s hs q hq
        exact hB (q,s) ⟨Metric.ball_subset_closedBall hq,hs⟩
      · exact integrable_const B
      · filter_upwards [ae_restrict_mem (μ := volume) isClosed_Icc.measurableSet] with s hs q hq
        have hqO : q ∈ O := (hKO (show (q,s) ∈ K from ⟨Metric.ball_subset_closedBall hq,hs⟩)).1
        exact ((hF (q,s) ⟨hqO,hs⟩).differentiableAt (by exact_mod_cast Nat.succ_ne_zero k))
          |>.hasFDerivAt.comp q (hasFDerivAt_prodMk_left q s)
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hO]
    refine ⟨fun p hp => (hDer p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (ih hD).congr fun p hp => (hDer p hp).fderiv

/-- The parameters for which every point between the vertex and the given
affine coordinate belongs to the common open smoothness domain. -/
def radialSegmentDomain {X : Type*} (O : Set (X × ℝ)) : Set (X × ℝ) :=
  {p | ∀ s : ℝ, s ∈ Icc 0 1 → (p.1,s*p.2) ∈ O}

theorem radialSegmentDomain_isOpen {X : Type*} [TopologicalSpace X]
    {O : Set (X × ℝ)} (hO : IsOpen O) : IsOpen (radialSegmentDomain O) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  apply (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).eventually_forall_of_forall_eventually
  intro s hs
  have hMap : Continuous (fun q : (X × ℝ) × ℝ => (q.1.1,q.2*q.1.2)) :=
    continuous_fst.fst.prodMk (continuous_snd.mul continuous_fst.snd)
  exact hMap.continuousAt.preimage_mem_nhds (hO.mem_nhds (hp s hs))

/-- Hadamard's radial quotient with base point on the same parameter line.
The integral gives its value at zero as well as at positive radius. -/
def radialDivision {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (F : X × ℝ → V) (p : X × ℝ) : V :=
  ∫ s, fderiv ℝ F (p.1,s*p.2) (0,1) ∂segmentMeasure

theorem radialDivision_contDiffOn {X V : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {O : Set (X × ℝ)} (hO : IsOpen O) (k : ℕ) {F : X × ℝ → V}
    (hF : ContDiffOn ℝ (k+1 : ℕ) F O) :
    ContDiffOn ℝ k (radialDivision F) (radialSegmentDomain O) := by
  change ContDiffOn ℝ k (fun p => ∫ s, fderiv ℝ F (p.1,s*p.2) (0,1) ∂segmentMeasure)
    (radialSegmentDomain O)
  apply compactUnitIntegral_contDiffOn (radialSegmentDomain_isOpen hO) k
    (F := fun q => fderiv ℝ F (q.1.1,q.2*q.1.2) (0,1))
  intro p hp
  let T (q : (X × ℝ) × ℝ) : X × ℝ := (q.1.1,q.2*q.1.2)
  have hT : ContDiff ℝ k T := contDiff_fst.fst.prodMk (contDiff_snd.mul contDiff_fst.snd)
  have hFp : ContDiffAt ℝ k (fderiv ℝ F) (T p) :=
    (hF.contDiffAt (hO.mem_nhds (hp.1 p.2 hp.2))).fderiv_right
      (by exact_mod_cast (le_rfl : k+1 ≤ k+1))
  exact (hFp.comp p hT.contDiffAt).clm_apply contDiffAt_const

theorem radialDivision_factor {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {O : Set (X × ℝ)} (hO : IsOpen O) {F : X × ℝ → V}
    (hF : ContDiffOn ℝ 1 F O) {p : X × ℝ} (hp : p ∈ radialSegmentDomain O) :
    p.2 • radialDivision F p = F p - F (p.1,0) := by
  let W (s : ℝ) := fderiv ℝ F (p.1,s*p.2) (0,1)
  have hW : ContinuousOn W (Icc 0 1) := by
    intro s hs
    have hFd := (hF.contDiffAt (hO.mem_nhds (hp s hs))).continuousAt_fderiv one_ne_zero
    have hMap : ContinuousAt (fun r : ℝ => (p.1,r*p.2)) s :=
      continuousAt_const.prodMk (continuousAt_id.mul continuousAt_const)
    exact ((hFd.comp (f := fun r : ℝ => (p.1,r*p.2)) hMap).clm_apply
      continuousAt_const).continuousWithinAt
  have hDer (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun r => F (p.1,r*p.2)) (p.2 • W s) s := by
    rw [uIcc_of_le zero_le_one] at hs
    have hInner : HasDerivAt (fun r : ℝ => (p.1,r*p.2)) (0,p.2) s := by
      simpa only [one_mul] using (hasDerivAt_const s p.1).prodMk ((hasDerivAt_id' s).mul_const p.2)
    have hOuter := (hF.contDiffAt (hO.mem_nhds (hp s hs))).differentiableAt one_ne_zero
    apply (hOuter.hasFDerivAt.comp_hasDerivAt s hInner).congr_deriv
    change fderiv ℝ F (p.1,s*p.2) (0,p.2) = p.2 • W s
    rw [← map_smul]
    simp
  have hInt : (∫ s in (0 : ℝ)..1, p.2 • W s) = F p - F (p.1,0) := by
    simpa only [one_mul,zero_mul] using intervalIntegral.integral_eq_sub_of_hasDerivAt hDer
      ((hW.const_smul p.2).intervalIntegrable_of_Icc zero_le_one)
  rw [show radialDivision F p = ∫ s in (0 : ℝ)..1, W s by
    rw [intervalIntegral.integral_of_le zero_le_one]
    change (∫ s in unitSegment, W s) = _
    rw [unitSegment, integral_Icc_eq_integral_Ioc]]
  simpa only [intervalIntegral.integral_smul] using hInt

end QG.Scalar.Laboratory
