import QG.Scalar.Geometry.Spacetime.NormalChartFromFlow
import QG.Scalar.Geometry.Spacetime.SmoothLocalFlow
import QG.Scalar.Geometry.Spacetime.VerticalBoundarySmooth

/-! Smooth normal charts and isometry transport on the actual open wait
strips. -/

noncomputable section
open Filter Set Metric Matrix
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment QG.Scalar.Fields Gauge

/-- Every interior point of a solved wait has uniform smooth normal charts. -/
theorem SolvedWait.exists_localNormalCharts {c : Constants} {A : Wait}
    (hA : SolvedWait c A) {p : Four} (hp : p.1 ∈ A.times) :
    Nonempty (LocalNormalCharts A p) := by
  let U := A.times ×ˢ (univ : Set Space3)
  have hU : IsOpen U := hA.times_open.prod isOpen_univ
  have hpU : p ∈ U := ⟨hp,mem_univ _⟩
  have hDet (q : Four) (hq : q ∈ U) : (A.metric q).det ≠ 0 := (hA.margins q hq.1).2.2.ne
  have hGₙ (n : ℕ) (i j : Index) : ContDiffOn ℝ n (fun q => A.metric q i j) U :=
    (hA.metric_smooth i j).of_le (by simp)
  have hSpray : ContDiffOn ℝ ∞ (geodesicSpray A.metric) (U ×ˢ univ) := by
    exact contDiffOn_infty.mpr (fun n => geodesicSpray_contDiffOn hU (hGₙ (n+1)) hDet)
  obtain ⟨ρ,hρ,Φ,hΦ,hInit,hFlow⟩ := exists_smooth_local_flow (hU.prod isOpen_univ) hSpray
    (show (p,(0 : Four)) ∈ U ×ˢ univ from ⟨hpU,mem_univ _⟩)
  exact localNormalCharts_of_smooth_spray_flow hU hpU (hGₙ 2) hDet
    isOpen_ball (mem_ball_self hρ) isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (half_pos hρ) (fun t ht => ⟨(neg_lt_zero.mpr hρ).trans_le ht.1,ht.2.trans_lt (half_lt_self hρ)⟩)
    Φ hΦ (fun z hz t ht => (hFlow z hz t ht).1.1.1) hInit
    (fun z hz t ht => (hFlow z hz t ht).2)

/-- Solved waits supply the restart profile at an exterior extremum. -/
theorem exists_actual_restart_profile_at_exterior_extremum {c : Constants} {A : Wait}
    (hA : MarkedCausalControl (c := c) A)
    (hADM : ∀ p : Four, p.1 ∈ A.times → ∃ (h : Mat3) (N : ℝ) (V : Space3),
      h.PosDef ∧ A.metric p = assemble h N (fun j => V j))
    {O : Set Space3} {U : Set Four} (hU : IsSubdevelopment A O U)
    {p : Four} (hpDom : p ∈ A.domain O) (hpOut : p ∉ U)
    (hExt : ∀ q ∉ U, (q,p) ∈ closure (towardsMarkedSliceGraph A) → q = p)
    {N : Set Four} (hN : N ∈ nhds p) :
    ∃ (W : Set Four) (tip : Four) (τ : Four → ℝ),
      IsOpen W ∧ p ∈ W ∧ W ⊆ N ∧ W ⊆ A.domain O ∧ tip ∈ A.domain O ∧
      (∀ q ∉ U, (q,tip) ∈ closure (towardsMarkedSliceGraph A) → q ∈ W) ∧
      RestartTimeSeparation A W tip τ ∧ 0 < τ p := by
  obtain ⟨G⟩ := hA.solved.exists_localNormalCharts (interior_subset hpDom).1
  exact exists_restart_profile_at_exterior_extremum hA hADM hU hpDom hpOut hExt G hN

/-- The vertical isometry transport has a smooth local flow at every
state with both base points inside their wait strips. -/
theorem verticalTransportField_smoothLocalFlow {c : Constants} {A B : Wait}
    (hA : SolvedWait c A) (hB : SolvedWait c B)
    {z : VerticalState} (hzA : z.1.1 ∈ A.times) (hzB : z.2.1.1 ∈ B.times) :
    ∃ ρ > (0 : ℝ), ∃ Φ : VerticalState × ℝ → VerticalState,
      VerticalFlowOn A B (ball z ρ) (Ioo (-ρ) ρ) Φ ∧
      ContDiffOn ℝ ∞ Φ (ball z ρ ×ˢ Ioo (-ρ) ρ) := by
  let U : Set VerticalState := {z | z.1.1 ∈ A.times ∧ z.2.1.1 ∈ B.times}
  have hU : IsOpen U := (hA.times_open.preimage continuous_fst.fst).inter
    (hB.times_open.preimage continuous_snd.fst.fst)
  have hSmooth : ContDiffOn ℝ ∞ (verticalTransportField A B) U :=
    contDiffOn_infty.mpr fun n z hz =>
      (verticalTransportField_contDiffAt hA hB n hz.1 hz.2).contDiffWithinAt
  obtain ⟨ρ,hρ,Φ,hΦ,hInit,hFlow⟩ := exists_smooth_local_flow hU hSmooth
    (show z ∈ U from ⟨hzA,hzB⟩)
  exact ⟨ρ,hρ,Φ,fun w hw => ⟨hInit w hw,fun t ht => (hFlow w hw t ht).2⟩,hΦ⟩

/-- The smooth boundary image follows from a paired limit and a cluster
Jacobian, using the solved wait metrics as the transport coefficients. -/
theorem Identification.exists_smooth_boundary_image {c : Constants} {A B : Wait}
    {O O' : Set Space3} {σ : SliceIdentification O O'} (F : Identification A B σ)
    (hA : SolvedWait c A) (hB : SolvedWait c B) (hIA : OrdConnected A.times)
    (hVert : ∀ q : Four, q.1 ∈ A.times → metricPair (A.metric q) (1,0) (1,0) < 0)
    (hBs : ∀ q : Four, q.1 ∈ B.times → (B.metric q)ᵀ = B.metric q)
    {p : ℕ → Four} {u v : Four} {J : Tensor} (hp : ∀ n, p n ∈ F.source)
    (hu : Tendsto p atTop (𝓝 u)) (hv : Tendsto (F.toFun ∘ p) atTop (𝓝 v))
    (hJ : Tendsto (jacobian F.toFun ∘ p) atTop (𝓝 J))
    (huD : u ∈ A.domain O) (huOut : u ∉ F.source) (hvT : v.1 ∈ B.times) :
    ∃ U : Set Four, ∃ H : Four → Four, IsOpen U ∧ u ∈ U ∧ ContDiffOn ℝ ∞ H U ∧
      H u = v ∧ EqOn H F.toFun (U ∩ F.source) ∧ jacobian H u = J := by
  obtain ⟨ρ,hρ,Φ,hFlow,hC⟩ := verticalTransportField_smoothLocalFlow hA hB
    (z := (u,v,J)) (interior_subset huD).1 hvT
  exact Identification.exists_smooth_boundary_image_of_flow F hA hB hIA hVert hBs hp hu hv hJ
    huD huOut hρ hρ hFlow hC

end QG.Scalar.Geometry
