import QG.Scalar.Fields.Flight.Ward.FlightFrameWardHarmonic
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardDecay

/-! Uniform angular coefficients for a compact family of ambient slices. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Geometry QG.Scalar.Laboratory Barriers

set_option autoImplicit false

private theorem ward_partial_joint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × Space3 → ℝ} {p : E × Space3} (hf : ContDiffAt ℝ ∞ f p) (i : Axis) :
    ContDiffAt ℝ ∞ (fun q : E × Space3 => partialD (fun y => f (q.1,y)) i q.2) p := by
  have hJoint : ContDiffAt ℝ ∞ (fun q : E × Space3 => fderiv ℝ f q (0, axis i)) p :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  apply hJoint.congr_of_eventuallyEq
  have hOne : ContDiffAt ℝ 1 f p := (contDiffAt_infty.mp hf) 1
  filter_upwards [hOne.eventually (by simp)] with q hq
  have hSlice : HasFDerivAt (fun y : Space3 => (q.1, y))
      ((0 : Space3 →L[ℝ] E).prod (ContinuousLinearMap.id ℝ Space3)) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  have hDeriv := (hq.differentiableAt one_ne_zero).hasFDerivAt.comp q.2 hSlice
  change fderiv ℝ (f ∘ fun y : Space3 => (q.1, y)) q.2 (axis i) = _
  rw [hDeriv.fderiv, ContinuousLinearMap.comp_apply]
  simp

private theorem ward_laplace_joint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × Space3 → ℝ} {p : E × Space3} (hf : ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ ∞ (fun q : E × Space3 => angularLaplace (fun y => f (q.1,y)) q.2) p := by
  have hCoord (i : Axis) : ContDiffAt ℝ ∞ (fun q : E × Space3 => q.2 i) p :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd).contDiffAt
  have hFirst (i : Axis) := ward_partial_joint hf i
  have hSecond (i j : Axis) := ward_partial_joint (hFirst i) j
  unfold angularLaplace grad2
  exact ((ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      ((hCoord i).mul (hCoord j)).mul (hSecond i j)).sub
    (ContDiffAt.sum fun i _ => hSecond i i)).add
    (contDiffAt_const.mul (ContDiffAt.sum fun i _ => (hCoord i).mul (hFirst i)))

theorem flight_frame_ward_angular_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) {f : E × Space3 → ℝ}
    (hf : ∀ x ∈ K, ∀ n : Space3, ContDiffAt ℝ ∞ f (x,n)) (m : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ x ∈ K, ∀ (j : ModeIndex) (d : Option (Axis × Option Axis)),
      (1+(j.degree:ℝ))^m *
        |∫ n : Angle, f (x,n.val) * flightFrameWardHarmonic j d n.val ∂solid| ≤ C := by
  let F (k : ℕ) (p : E × Space3) := (angularLaplace^[k]) (fun y => f (p.1,y)) p.2
  have hIter (k : ℕ) (p : E × Space3) (hp : p.1 ∈ K) : ContDiffAt ℝ ∞ (F k) p := by
    induction k with
    | zero => simpa only [F, Function.iterate_zero_apply] using hf p.1 hp p.2
    | succ k ih =>
      simpa only [F, Function.iterate_succ_apply'] using ward_laplace_joint ih
  have hSlice (x : E) (hx : x ∈ K) : ContDiff ℝ ∞ (fun y => f (x,y)) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    exact (hf x hx y).comp y (contDiffAt_const.prodMk contDiffAt_id)
  let S := K ×ˢ Metric.sphere (0 : Space3) 1
  have hS : IsCompact S := hK.prod (isCompact_sphere (0 : Space3) 1)
  have hCont : ContinuousOn (fun p : E × Space3 => max |f p| |F (m+4) p|) S := by
    intro p hp
    have hpCont : ContinuousAt (fun q : E × Space3 => max |f q| |F (m+4) q|) p :=
      (hf p.1 hp.1 p.2).continuousAt.abs.max (hIter (m+4) p hp.1).continuousAt.abs
    exact hpCont.continuousWithinAt
  obtain ⟨B, hB⟩ := (hS.image_of_continuousOn hCont).bddAbove
  let M := max 0 B
  have hM : 0 ≤ M := le_max_left _ _
  obtain ⟨C, hC, hDecay⟩ := flight_frame_ward_decay m
  refine ⟨C*M, mul_nonneg hC hM, ?_⟩
  intro x hx j d
  obtain ⟨hY, hNorm, l, hDegree, hEigen⟩ := flight_frame_ward_harmonic j d
  apply hDecay hY hNorm hDegree hEigen (hSlice x hx) hM
  intro n
  have hPoint : max |f (x,n.val)| |F (m+4) (x,n.val)| ≤ M :=
    (hB ⟨(x,n.val), ⟨hx,n.property⟩, rfl⟩).trans (le_max_right _ _)
  exact ⟨(le_max_left _ _).trans hPoint, (le_max_right _ _).trans hPoint⟩

end QG.Scalar.Fields
