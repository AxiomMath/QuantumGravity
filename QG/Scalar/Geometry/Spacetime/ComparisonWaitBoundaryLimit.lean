import QG.Scalar.Geometry.Spacetime.VerticalBoundaryBound
import QG.Scalar.Geometry.Spacetime.VerticalBoundaryLimit
import QG.Scalar.Geometry.Flow.EinsteinVerticalTrace
import QG.Scalar.Geometry.Spacetime.VerticalBoundaryGerm

/-! Invertible limits of the Jacobian on the actual Einstein comparison waits. -/

noncomputable section
open Filter Set Matrix
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical QG.Canonical.CommonDevelopment Gauge

/-- Every point of the solved comparison wait has its positive ADM decomposition. -/
theorem comparisonWait_boundary_ADM {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) {y : Amp} {δ t : ℝ} (hy : SmoothEnergy y)
    (hsize : xNorm 6 y ≤ δ) (hδ : δ ∈ Ioc 0 e.small) (ht : t ∈ comparisonTimes e δ)
    (p : Four) (hp : p.1 ∈ comparisonTimes e δ) :
    ∃ (h : Mat3) (N : ℝ) (V : Space3), h.PosDef ∧ 0 < N ∧
      (comparisonWait e y δ t ht).metric p = assemble h N (fun i => V i) := by
  obtain ⟨hsol,_,_⟩ := e.evolution y δ hy hsize hδ
  obtain ⟨hb,hs,_⟩ := hsol.2 p.1 (Ioo_subset_Icc_self hp)
  obtain ⟨hh,hN,_,_⟩ := (e.constrained _ hb hs).1.margins p.2
  let a := e.lift (e.flow y p.1)
  exact ⟨spatialMetric c (e.flow y p.1) a p.2, 1 + a.2.1 p.2,
    WithLp.toLp 2 (fun j : Axis => a.2.2 j p.2), hh,hN,rfl⟩

/-- One smaller entrance size supplies the vertical transport conditions
for paired limits in the original comparison waits. -/
theorem EinsteinFlow.comparisonWait_jacobian_limit {c : Constants} (E : EinsteinFlow c) :
    ∃ d > 0, d ≤ E.size ∧
      ∀ {x : Realized c} (e : QG.Canonical.Background x),
        e.flow = E.flow → e.lift = E.base.lift → e.time ≤ E.time →
        ∀ {y z : Amp} {δ ε t s : ℝ}, SmoothEnergy y → SmoothEnergy z →
          xNorm 6 y ≤ δ → xNorm 6 z ≤ ε → δ ∈ Ioc 0 e.small → ε ∈ Ioc 0 e.small →
          δ ≤ d → ε ≤ d → ∀ (ht : t ∈ comparisonTimes e δ) (hs : s ∈ comparisonTimes e ε)
            {O O' : Set Space3} {σ : SliceIdentification O O'},
            let A := comparisonWait e y δ t ht
            let B := comparisonWait e z ε s hs
            ∀ (F : Identification A B σ) {p : ℕ → Four} {u v : Four},
              (∀ n, p n ∈ F.source) → Tendsto p atTop (𝓝 u) →
              Tendsto (F.toFun ∘ p) atTop (𝓝 v) → u ∈ A.domain O → v.1 ∈ B.times →
              ∃ J : Tensor, ∃ φ : ℕ → ℕ, StrictMono φ ∧
                Tendsto (fun n => jacobian F.toFun (p (φ n))) atTop (𝓝 J) ∧
                Jᵀ * B.metric v * J = A.metric u ∧ IsUnit J.det := by
  obtain ⟨d₁,hd₁,hE₁,C,hC,hSpeed⟩ := E.causal_coordinate_speed
  obtain ⟨d₂,hd₂,_,hVert⟩ := E.vertical_timelike
  refine ⟨min d₁ d₂,lt_min hd₁ hd₂,(min_le_left _ _).trans hE₁,?_⟩
  intro x e hf hl htime y z δ ε t s hy hz hySize hzSize hδ hε hδd hεd ht hs O O' σ A B F p u v hp hu hv huD hvT
  have hSmall {ρ a : ℝ} (hρ : 0 < ρ) (ha : a ∈ comparisonTimes e ρ) :
      |a| < 4 * E.time / ρ :=
    ((abs_lt.mpr ha).trans_le (div_le_div_of_nonneg_right htime hρ.le)).trans (E.public_time hρ)
  have hA_vert (q : Four) (hq : q.1 ∈ A.times) :
      metricPair (A.metric q) (1,0) (1,0) < 0 := by
    change metricPair (metricPath c e.lift (e.flow y) q) (1,0) (1,0) < 0
    rw [hf,hl]
    exact hVert hy hySize ⟨hδ.1,hδd.trans (min_le_right _ _)⟩ q (hSmall hδ.1 hq)
  have hB_speed : CausalSpeedBound B C := by
    intro q hq w hwt hw
    change metricPair (metricPath c e.lift (e.flow z) q) w w ≤ 0 at hw
    rw [hf,hl] at hw
    exact hSpeed hz hzSize ⟨hε.1,hεd.trans (min_le_left _ _)⟩ q (hSmall hε.1 hq) w hwt hw
  have hA := comparisonWait_solved e hy hySize hδ ht
  have hB := comparisonWait_solved e hz hzSize hε hs
  have hBs (q : Four) (hq : q.1 ∈ B.times) : (B.metric q)ᵀ = B.metric q := by
    obtain ⟨h,N,V,hh,_,he⟩ := comparisonWait_boundary_ADM e hz hzSize hε hs q hq
    change (comparisonWait e z ε s hs).metric q = _ at he
    change ((comparisonWait e z ε s hs).metric q)ᵀ = (comparisonWait e z ε s hs).metric q
    rw [he]
    exact ADM.assemble_symm h N _ (Matrix.isHermitian_iff_isSymm.mp hh.1)
  obtain ⟨R,hR⟩ := Identification.eventually_jacobian_bound F hA hB ordConnected_Ioo ordConnected_Ioo
    hA_vert (comparisonWait_boundary_ADM e hy hySize hδ ht) hBs hC hB_speed hp hu hv huD hvT
  exact Identification.exists_jacobian_limit_of_bound F hA hB hp hu hv
    (interior_subset huD).1 hvT hR

/-- At an exterior source point of the actual comparison waits, a paired
sequence supplies a continuous boundary state whose Jacobian is invertible
and preserves the limiting metrics. -/
theorem EinsteinFlow.comparisonWait_continuous_boundary_state {c : Constants} (E : EinsteinFlow c) :
    ∃ d > 0, d ≤ E.size ∧
      ∀ {x : Realized c} (e : QG.Canonical.Background x),
        e.flow = E.flow → e.lift = E.base.lift → e.time ≤ E.time →
        ∀ {y z : Amp} {δ ε t s : ℝ}, SmoothEnergy y → SmoothEnergy z →
          xNorm 6 y ≤ δ → xNorm 6 z ≤ ε → δ ∈ Ioc 0 e.small → ε ∈ Ioc 0 e.small →
          δ ≤ d → ε ≤ d → ∀ (ht : t ∈ comparisonTimes e δ) (hs : s ∈ comparisonTimes e ε)
            {O O' : Set Space3} {σ : SliceIdentification O O'},
            let A := comparisonWait e y δ t ht
            let B := comparisonWait e z ε s hs
            ∀ (F : Identification A B σ) {p : ℕ → Four} {u v : Four},
              (∀ n, p n ∈ F.source) → Tendsto p atTop (𝓝 u) →
              Tendsto (F.toFun ∘ p) atTop (𝓝 v) → u ∈ A.domain O → u ∉ F.source → v.1 ∈ B.times →
              ∃ (J : Tensor) (U : Set Four) (G : Four → VerticalState),
                Jᵀ * B.metric v * J = A.metric u ∧ IsUnit J.det ∧
                IsOpen U ∧ u ∈ U ∧ ContinuousOn G U ∧ G u = (u,v,J) ∧
                EqOn G (OpenComparison.ofIdentification F).verticalState (U ∩ F.source) ∧
                ∀ (q : ℕ → Four) (w : Four), w ∈ U →
                  (∀ n, q n ∈ F.source) → Tendsto q atTop (𝓝 w) →
                  Tendsto (fun n => (OpenComparison.ofIdentification F).verticalState (q n)) atTop (𝓝 (G w)) := by
  obtain ⟨d₁,hd₁,hE₁,hLim⟩ := E.comparisonWait_jacobian_limit
  obtain ⟨d₂,hd₂,_,hVert⟩ := E.vertical_timelike
  refine ⟨min d₁ d₂,lt_min hd₁ hd₂,(min_le_left _ _).trans hE₁,?_⟩
  intro x e hf hl htime y z δ ε t s hy hz hySize hzSize hδ hε hδd hεd ht hs O O' σ A B F p u v hp hu hv huD huOut hvT
  have hSmall {ρ a : ℝ} (hρ : 0 < ρ) (ha : a ∈ comparisonTimes e ρ) :
      |a| < 4 * E.time / ρ :=
    ((abs_lt.mpr ha).trans_le (div_le_div_of_nonneg_right htime hρ.le)).trans (E.public_time hρ)
  have hA_vert (q : Four) (hq : q.1 ∈ A.times) :
      metricPair (A.metric q) (1,0) (1,0) < 0 := by
    change metricPair (metricPath c e.lift (e.flow y) q) (1,0) (1,0) < 0
    rw [hf,hl]
    exact hVert hy hySize ⟨hδ.1,hδd.trans (min_le_right _ _)⟩ q (hSmall hδ.1 hq)
  have hA := comparisonWait_solved e hy hySize hδ ht
  have hB := comparisonWait_solved e hz hzSize hε hs
  have hBs (q : Four) (hq : q.1 ∈ B.times) : (B.metric q)ᵀ = B.metric q := by
    obtain ⟨h,N,V,hh,_,he⟩ := comparisonWait_boundary_ADM e hz hzSize hε hs q hq
    change ((comparisonWait e z ε s hs).metric q)ᵀ = (comparisonWait e z ε s hs).metric q
    rw [he]
    exact ADM.assemble_symm h N _ (Matrix.isHermitian_iff_isSymm.mp hh.1)
  obtain ⟨J,φ,hφ,hJ,hLaw,hunit⟩ := hLim e hf hl htime hy hz hySize hzSize hδ hε
    (hδd.trans (min_le_left _ _)) (hεd.trans (min_le_left _ _)) ht hs F hp hu hv huD hvT
  obtain ⟨U,G,hU,huU,hG,hGu,hEq,hAll⟩ :=
    Identification.exists_continuous_boundary_state F hA hB ordConnected_Ioo hA_vert hBs
      (p := p ∘ φ) (fun n => hp (φ n)) (hu.comp hφ.tendsto_atTop) (hv.comp hφ.tendsto_atTop) hJ
      huD huOut hvT
  exact ⟨J,U,G,hLaw,hunit,hU,huU,hG,hGu,hEq,hAll⟩

end QG.Scalar.Geometry
