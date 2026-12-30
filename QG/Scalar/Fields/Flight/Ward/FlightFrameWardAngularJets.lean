import QG.Scalar.Fields.Flight.Ward.FlightFrameWardIntegral
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardAngularFamily

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace QG.Scalar.Fields
open ScalarModel ScalarModel.Null


set_option autoImplicit false

private local instance : IsFiniteMeasure solid := by unfold solid; infer_instance
private local instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

private def wardJetDirection {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (f : E → ℝ) (p : E) : ℝ := fderiv ℝ f p v

private theorem wardJetDirection_iterate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {p : E} (v : E) (n k : ℕ)
    (hf : ContDiffAt ℝ (↑(n + k) : ℕ∞ω) f p) :
    ContDiffAt ℝ (k : ℕ∞ω) ((wardJetDirection v)^[n] f) p := by
  induction n generalizing k with
  | zero => simpa only [Nat.zero_add, Function.iterate_zero_apply] using hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h := ih (k + 1) (by rwa [← Nat.succ_add_eq_add_succ])
    exact (h.fderiv_right (by norm_cast)).clm_apply contDiffAt_const

private theorem wardJets_sphere_nhds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × Space3 → ℝ} {p : E} {k : ℕ}
    (hf : ∀ n : Angle, ContDiffAt ℝ k f (p, n.val)) :
    ∀ᶠ q in 𝓝 p, ∀ n : Angle, ContDiffAt ℝ k f (q, n.val) :=
  ((isCompact_sphere (0 : Space3) 1).eventually_forall_of_forall_eventually
    (P := fun q y => ContDiffAt ℝ k f (q, y))
    (fun y hy => (hf ⟨y, hy⟩).eventually (by simp))).mono fun _ h n => h n.val n.property

private theorem wardJets_integral_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × Space3 → ℝ} {line : ℝ → E} {w : E} {s : ℝ}
    (hLine : ∀ t, HasDerivAt line w t) (hf : ∀ n : Angle, ContDiffAt ℝ 1 f (line s, n.val))
    {Y : Function3} (hY : Continuous Y) :
    HasDerivAt (fun t => ∫ n : Angle, f (line t, n.val) * Y n.val ∂solid)
      (∫ n : Angle, wardJetDirection (w, 0) f (line s, n.val) * Y n.val ∂solid) s := by
  have hN : ∀ᶠ t in 𝓝 s, ∀ n : Angle, ContDiffAt ℝ 1 f (line t, n.val) :=
    (hLine s).continuousAt.tendsto.eventually (wardJets_sphere_nhds (k := 1) hf)
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hN
  let K := Metric.closedBall s (ε / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hNear : K ∈ 𝓝 s := Metric.closedBall_mem_nhds _ (by positivity)
  have hAt (t : ℝ) (ht : t ∈ K) (n : Angle) : ContDiffAt ℝ 1 f (line t, n.val) :=
    hBall (Metric.closedBall_subset_ball (by linarith : ε / 2 < ε) ht) n
  let f' := wardJetDirection (w, 0) f
  let P (p : ℝ × Angle) : E × Space3 := (line p.1, p.2.val)
  have hP : Continuous P := (continuous_iff_continuousAt.mpr fun t =>
    (hLine t).continuousAt).comp continuous_fst |>.prodMk
      (continuous_subtype_val.comp continuous_snd)
  let G (p : ℝ × Angle) := f' (P p) * Y p.2.val
  have hG (t : ℝ) (ht : t ∈ K) (n : Angle) : ContinuousAt G (t, n) := by
    have h' : ContinuousAt f' (line t, n.val) :=
      (((hAt t ht n).fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt
    have hYn : Continuous (fun p : ℝ × Angle => Y p.2.val) :=
      hY.comp (continuous_subtype_val.comp continuous_snd)
    exact (h'.comp (x := (t, n)) hP.continuousAt).mul hYn.continuousAt
  have hFrame (t : ℝ) (ht : t ∈ K) : Continuous (fun n : Angle => f (line t, n.val) * Y n.val) :=
    continuous_iff_continuousAt.mpr fun n =>
      ((hAt t ht n).continuousAt.comp (x := n)
        (continuous_const.prodMk continuous_subtype_val).continuousAt).mul
        (hY.comp continuous_subtype_val).continuousAt
  have hGSection : Continuous (fun n : Angle => G (s, n)) :=
    continuous_iff_continuousAt.mpr fun n =>
      (hG s (mem_of_mem_nhds hNear) n).comp (x := n)
        (continuous_const.prodMk continuous_id).continuousAt
  obtain ⟨B, hB⟩ :=
    (hK.prod (isCompact_univ : IsCompact (univ : Set Angle))).exists_bound_of_continuousOn
      (f := G) (fun p hp => (hG p.1 hp.1 p.2).continuousWithinAt)
  have hDiff (n : Angle) (t : ℝ) (ht : t ∈ K) :
      HasDerivAt (fun t => f (line t, n.val) * Y n.val) (G (t, n)) t := by
    exact (((hAt t ht n).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      ((hLine t).prodMk (hasDerivAt_const t n.val))).mul_const (Y n.val)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := K) (bound := fun _ => B)
    hNear (mem_of_superset hNear fun t ht => (hFrame t ht).aestronglyMeasurable)
    ((hFrame s (mem_of_mem_nhds hNear)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hGSection.aestronglyMeasurable
    (ae_of_all _ fun n t ht => hB (t, n) ⟨ht, mem_univ _⟩)
    (integrable_const B) (ae_of_all _ hDiff)).2

private theorem wardJets_integral_iterate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × Space3 → ℝ} {line : ℝ → E} {w : E} (hLine : ∀ t, HasDerivAt line w t)
    {Y : Function3} (hY : Continuous Y) (k : ℕ) {s : ℝ}
    (hf : ∀ n : Angle, ContDiffAt ℝ k f (line s, n.val)) :
    iteratedDeriv k (fun t => ∫ n : Angle, f (line t, n.val) * Y n.val ∂solid) s =
      ∫ n : Angle, ((wardJetDirection (w, 0))^[k] f) (line s, n.val) * Y n.val ∂solid := by
  induction k generalizing s with
  | zero => simp only [iteratedDeriv_zero, Function.iterate_zero_apply]
  | succ k ih =>
    let g := (wardJetDirection (w, 0))^[k] f
    have hNear := (hLine s).continuousAt.tendsto.eventually (wardJets_sphere_nhds hf)
    have hEq : iteratedDeriv k (fun t => ∫ n : Angle, f (line t, n.val) * Y n.val ∂solid) =ᶠ[𝓝 s]
        (fun t => ∫ n : Angle, g (line t, n.val) * Y n.val ∂solid) :=
      hNear.mono fun _ ht => ih (fun n => (ht n).of_le (by norm_cast; omega))
    have hOne (n : Angle) : ContDiffAt ℝ 1 g (line s, n.val) :=
      wardJetDirection_iterate (w, 0) k 1 (hf n)
    rw [iteratedDeriv_succ, hEq.deriv_eq]
    simpa only [Function.iterate_succ_apply'] using (wardJets_integral_deriv hLine hOne hY).deriv

theorem flight_frame_ward_angular_jets {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) {U : Set QuotientPoint} (hU : IsCompact U)
    {f : E × QuotientPoint × Space3 → ℝ}
    (hf : ∀ x ∈ K, ∀ q ∈ U, ∀ n : Space3, ContDiffAt ℝ ∞ f (x,q,n))
    (n k m : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ x ∈ K, ∀ (j : ModeIndex) (d : Option (Axis × Option Axis)),
      ∀ q ∈ U,
      (1+(j.degree:ℝ))^m *
        |iteratedDeriv n (fun r => iteratedDeriv k (fun t =>
          ∫ v : Angle, f (x,(t,r),v.val) * flightFrameWardHarmonic j d v.val ∂solid)
          q.1) q.2| ≤ C := by
  let u : E × QuotientPoint := (0, (1, 0))
  let v : E × QuotientPoint := (0, (0, 1))
  let rebracket (p : (E × QuotientPoint) × Space3) : E × QuotientPoint × Space3 :=
    (p.1.1, p.1.2, p.2)
  let fJoint := f ∘ rebracket
  let g := (wardJetDirection (u, (0 : Space3)))^[k] fJoint
  let G := (wardJetDirection (v, (0 : Space3)))^[n] g
  have hRebracket : ContDiff ℝ ∞ rebracket :=
    contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)
  have hJoint (x : E) (hx : x ∈ K) (q : QuotientPoint) (hq : q ∈ U) (y : Space3) :
      ContDiffAt ℝ ∞ fJoint ((x, q), y) :=
    (hf x hx q hq y).comp ((x, q), y) hRebracket.contDiffAt
  have hGSmooth (x : E) (hx : x ∈ K) (q : QuotientPoint) (hq : q ∈ U) (y : Space3) :
      ContDiffAt ℝ ∞ G ((x, q), y) := by
    apply contDiffAt_infty.mpr
    intro l
    exact wardJetDirection_iterate (v, 0) n l
      (wardJetDirection_iterate (u, 0) k (n + l) (contDiffAt_infty.mp (hJoint x hx q hq y) _))
  obtain ⟨C, hC, hBound⟩ := flight_frame_ward_angular_family (hK.prod hU)
    (f := G) (fun p hp y => hGSmooth p.1 hp.1 p.2 hp.2 y) m
  refine ⟨C, hC, ?_⟩
  intro x hx j d q hq
  let Y := flightFrameWardHarmonic j d
  have hY : Continuous Y := (flight_frame_ward_harmonic j d).1.continuous
  let radial (r : ℝ) : E × QuotientPoint := (x, (q.1, r))
  have hRadial (r : ℝ) : HasDerivAt radial v r :=
    (hasDerivAt_const r x).prodMk ((hasDerivAt_const r q.1).prodMk (hasDerivAt_id' r))
  have hTime (r t : ℝ) : HasDerivAt (fun τ : ℝ => (x, (τ, r))) u t :=
    (hasDerivAt_const t x).prodMk ((hasDerivAt_id' t).prodMk (hasDerivAt_const t r))
  have hNear := (hRadial q.2).continuousAt.tendsto.eventually
    (wardJets_sphere_nhds (f := fJoint) (p := (x, q)) (k := k)
      (fun a => contDiffAt_infty.mp (hJoint x hx q hq a.val) k))
  have hEq : (fun r => iteratedDeriv k (fun t =>
      ∫ a : Angle, f (x, (t, r), a.val) * Y a.val ∂solid) q.1) =ᶠ[𝓝 q.2]
      (fun r => ∫ a : Angle, g (radial r, a.val) * Y a.val ∂solid) :=
    hNear.mono fun r hr => wardJets_integral_iterate (f := fJoint) (hTime r) hY k hr
  have hG (a : Angle) : ContDiffAt ℝ n g (radial q.2, a.val) :=
    wardJetDirection_iterate (u, 0) k n (contDiffAt_infty.mp (hJoint x hx q hq a.val) _)
  change (1 + (j.degree : ℝ)) ^ m * |iteratedDeriv n (fun r => iteratedDeriv k (fun t =>
    ∫ a : Angle, f (x, (t, r), a.val) * Y a.val ∂solid) q.1) q.2| ≤ C
  rw [hEq.iteratedDeriv_eq n, wardJets_integral_iterate hRadial hY n hG]
  exact hBound (x, q) ⟨hx, hq⟩ j d

end QG.Scalar.Fields
