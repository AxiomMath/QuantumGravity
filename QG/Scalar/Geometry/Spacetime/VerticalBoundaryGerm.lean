import QG.Scalar.Geometry.Spacetime.VerticalBoundaryExtension
import QG.Scalar.Geometry.Spacetime.VerticalBoundaryLimit

/-! Continuous extension and uniqueness of a boundary state's limiting values. -/

noncomputable section
open Filter Set Matrix
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment Gauge

set_option maxHeartbeats 600000 in
/-- At a paired limit with a convergent Jacobian subsequence, the isometry
and its Jacobian admit a common continuous extension around the boundary
point. Thus the limits agree along every sequence approaching that point. -/
theorem Identification.exists_continuous_boundary_state {c : Constants} {A B : Wait}
    {O O' : Set Space3} {σ : SliceIdentification O O'} (F : Identification A B σ)
    (hA : SolvedWait c A) (hB : SolvedWait c B)
    (hIA : OrdConnected A.times)
    (hVert : ∀ q : Four, q.1 ∈ A.times → metricPair (A.metric q) (1,0) (1,0) < 0)
    (hBs : ∀ q : Four, q.1 ∈ B.times → (B.metric q)ᵀ = B.metric q)
    {p : ℕ → Four} {u v : Four} {J : Tensor} (hp : ∀ n, p n ∈ F.source)
    (hu : Tendsto p atTop (𝓝 u)) (hv : Tendsto (F.toFun ∘ p) atTop (𝓝 v))
    (hJ : Tendsto (jacobian F.toFun ∘ p) atTop (𝓝 J))
    (huD : u ∈ A.domain O) (huOut : u ∉ F.source) (hvT : v.1 ∈ B.times) :
    ∃ U : Set Four, ∃ G : Four → VerticalState,
      IsOpen U ∧ u ∈ U ∧ ContinuousOn G U ∧ G u = (u,v,J) ∧
      EqOn G (OpenComparison.ofIdentification F).verticalState (U ∩ F.source) ∧
      ∀ (q : ℕ → Four) (w : Four), w ∈ U →
        (∀ n, q n ∈ F.source) → Tendsto q atTop (𝓝 w) →
        Tendsto (fun n => (OpenComparison.ofIdentification F).verticalState (q n)) atTop (𝓝 (G w)) := by
  let z : VerticalState := (u,v,J)
  let P := OpenComparison.ofIdentification F
  have huT : u.1 ∈ A.times := (interior_subset huD).1
  have hz : Tendsto (P.verticalState ∘ p) atTop (𝓝 z) :=
    hu.prodMk_nhds (hv.prodMk_nhds hJ)
  obtain ⟨ρ,hρ,τ,hτ,Φ,hΦ,hΦC⟩ := verticalTransportField_localFlow hA hB (z := z) huT hvT
  obtain ⟨a,U,hU,huU,hanchor,hW,hEq,hval⟩ :=
    Identification.vertical_boundary_extension_of_flow F hA hB hIA hVert hBs hp hu hz huD huOut hρ hτ hΦ hΦC
  let W := fun q : Four => (P.verticalState (a,q.2),q.1-a)
  have hC : ContinuousOn (Φ ∘ W) U := by
    apply hΦC.comp _ hW
    intro q hq
    have hS : ContinuousAt P.verticalState (a,q.2) := by
      have hq' : (a,q.2) ∈ P.source := hanchor q hq
      have hF := (P.smooth 1).1.continuousOn.continuousAt (P.source_open.mem_nhds hq')
      exact continuous_id.continuousAt.prodMk (hF.prodMk (P.jacobian_continuousAt hq'))
    have hA : ContinuousAt (fun w : Four => (a,w.2)) q :=
      (continuous_const.prodMk continuous_snd).continuousAt
    exact ((hS.comp_of_eq hA rfl).prodMk
      (continuous_fst.sub continuous_const).continuousAt).continuousWithinAt
  refine ⟨U,Φ ∘ W,hU,huU,hC,hval,hEq,?_⟩
  intro q w hw hq hwlim
  have hG := ((hC.continuousAt (hU.mem_nhds hw)).tendsto.comp hwlim)
  apply hG.congr'
  filter_upwards [hwlim.eventually (hU.mem_nhds hw)] with n hn
  exact hEq ⟨hn,hq n⟩

/-- An exterior point near a paired limit has a paired exterior image in
the target domain, provided the extended image lies in that domain. -/
theorem Identification.boundary_points_pair_under_extension {A B : Wait}
    {O O' : Set Space3} {σ : SliceIdentification O O'} (F : Identification A B σ)
    {U : Set Four} (hU : IsOpen U) {G : Four → VerticalState}
    (hC : ContinuousOn G U)
    (hEq : EqOn G (OpenComparison.ofIdentification F).verticalState (U ∩ F.source))
    {q : Four} (hq : q ∈ U ∩ closure F.source) (hqOut : q ∉ F.source)
    (hImage : (G q).2.1 ∈ B.domain O') :
    (G q).2.1 ∈ B.domain O' ∧ (G q).2.1 ∉ F.target ∧
      ∃ p : ℕ → Four, (∀ n, p n ∈ F.source) ∧ Tendsto p atTop (𝓝 q) ∧
        Tendsto (F.toFun ∘ p) atTop (𝓝 (G q).2.1) := by
  obtain ⟨p,hp,hlim⟩ := mem_closure_iff_seq_limit.mp hq.2
  have hG := ((hC.continuousAt (hU.mem_nhds hq.1)).tendsto.comp hlim).snd_nhds.fst_nhds
  have hImg : Tendsto (F.toFun ∘ p) atTop (𝓝 (G q).2.1) := hG.congr' <| by
    filter_upwards [hlim.eventually (hU.mem_nhds hq.1)] with n hn
    exact congrArg (fun state : VerticalState => state.2.1) (hEq ⟨hn,hp n⟩)
  refine ⟨hImage,fun h => hqOut (pairedLimit_of_mem_target F hp hlim hImg h).1,
    p,hp,hlim,hImg⟩

end QG.Scalar.Geometry
