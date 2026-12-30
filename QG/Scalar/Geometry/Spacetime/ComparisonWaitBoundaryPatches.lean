import QG.Scalar.Geometry.Spacetime.BoundaryPatchesFromRestart
import QG.Scalar.Geometry.Spacetime.ComparisonWaitExteriorExtrema
import QG.Scalar.Geometry.Spacetime.VerticalBoundarySmooth

/-! Boundary continuation for both actual Einstein waits on one smaller
entrance radius, with the compatible spacelike restart as explicit input. -/

noncomputable section
open Filter Set Matrix Metric
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical QG.Canonical.CommonDevelopment Gauge

private theorem boundaryOrbitAt_of_cluster {c : Constants} {A B : Wait}
    {O O' : Set Space3} {σ : SliceIdentification O O'} (F : Identification A B σ)
    (hA : MarkedCausalControl (c := c) A) (hB : SolvedWait c B)
    (hADM_B : ∀ q : Four, q.1 ∈ B.times → ∃ (h : Mat3) (N : ℝ) (V : Space3),
      h.PosDef ∧ 0 < N ∧ B.metric q = assemble h N (fun j => V j))
    {p : ℕ → Four} {u v : Four} {J : Tensor} (hp : ∀ n, p n ∈ F.source)
    (hu : Tendsto p atTop (𝓝 u)) (hv : Tendsto (F.toFun ∘ p) atTop (𝓝 v))
    (hJ : Tendsto (jacobian F.toFun ∘ p) atTop (𝓝 J)) (hJdet : IsUnit J.det)
    (huD : u ∈ A.domain O) (huOut : u ∉ F.source) (hvD : v ∈ B.domain O') :
    Nonempty (BoundaryOrbitAt F u v) := by
  have hBs (q : Four) (hq : q.1 ∈ B.times) : (B.metric q)ᵀ = B.metric q := by
    obtain ⟨h,N,V,hh,_,he⟩ := hADM_B q hq
    rw [he]
    exact ADM.assemble_symm h N _ (Matrix.isHermitian_iff_isSymm.mp hh.1)
  obtain ⟨ρ,hρ,Φ,hΦ,hΦC⟩ := verticalTransportField_smoothLocalFlow hA.solved hB
    (z := (u,v,J)) (interior_subset huD).1 (interior_subset hvD).1
  obtain ⟨U,H,V,hU,huU,hH,hHv,hEq,hHJ,hVC,hVI,hVeq,hVD⟩ :=
    Identification.exists_smooth_boundary_orbit_of_flow F hA.solved hB hA.connected hA.vertical hBs
      hp hu hv hJ huD huOut hρ hρ hΦ hΦC
  exact ⟨⟨U,H,V,hU,huU,hH,hHv,hEq,hHJ.symm ▸ hJdet,hVC,hVI,hVeq,hVD⟩⟩

/-- A compatible restart on the selected graph supplies all canonical
boundary patches at one smaller entrance radius. -/
theorem EinsteinFlow.comparisonWait_boundaryPatches_of_compatible_restart {c : Constants}
    (E : EinsteinFlow c) (hRestart : CompatibleRestartAtSection c) :
    ∃ d > 0, d ≤ E.size ∧
      ∀ {x : Realized c} (e : QG.Canonical.Background x),
        e.flow = E.flow → e.lift = E.base.lift → e.time ≤ E.time →
        ∀ {y z : Amp} {δ ε t s : ℝ}, SmoothEnergy y → SmoothEnergy z →
          xNorm 6 y ≤ δ → xNorm 6 z ≤ ε → δ ∈ Ioc 0 e.small → ε ∈ Ioc 0 e.small →
          δ ≤ d → ε ≤ d → ∀ (ht : t ∈ comparisonTimes e δ) (hs : s ∈ comparisonTimes e ε)
            {O O' : Set Space3} {σ : SliceIdentification O O'},
            let A := comparisonWait e y δ t ht
            let B := comparisonWait e z ε s hs
            ∀ (F : Identification A B σ), F.IsFull → BoundaryPatches F := by
  obtain ⟨dC,hdC,hdCE,hControl⟩ := E.comparisonWait_marked_causal_control
  obtain ⟨dJ,hdJ,_,hCluster⟩ := E.comparisonWait_jacobian_limit
  refine ⟨min dC dJ,lt_min hdC hdJ,(min_le_left _ _).trans hdCE,?_⟩
  intro x e hf hl he y z δ ε t s hy hz hySize hzSize hδ hε hδd hεd ht hs O O' σ A B F hFull
  obtain ⟨hA⟩ := hControl e hf hl he hy hySize hδ (hδd.trans (min_le_left _ _)) ht
  obtain ⟨hB⟩ := hControl e hf hl he hz hzSize hε (hεd.trans (min_le_left _ _)) hs
  have hδJ := hδd.trans (min_le_right _ _)
  have hεJ := hεd.trans (min_le_right _ _)
  have hADMA := comparisonWait_boundary_ADM e hy hySize hδ ht
  have hADMB := comparisonWait_boundary_ADM e hz hzSize hε hs
  let P := OpenComparison.ofIdentification F
  refine boundaryPatches_of_compatible_restart hRestart F hFull hA hB hADMA hADMB
    (comparisonWait_closed_future e hy hySize hδ ht P
      (fun q hq => (interior_subset (F.source_domain.inside hq)).1))
    (comparisonWait_closed_future e hz hzSize hε hs P.symm
      (fun q hq => (interior_subset (F.target_domain.inside hq)).1)) ?_
  intro u v hPair huD hvD
  obtain ⟨huOut,hvOut,p,hp,hu,hv⟩ := (mem_pairedExterior_iff (F := F)).mp hPair
  obtain ⟨J,φ,hφ,hJ,_,hJdet⟩ :=
    hCluster e hf hl he hy hz hySize hzSize hδ hε hδJ hεJ ht hs F hp hu hv huD (interior_subset hvD).1
  obtain ⟨_,_,q,hq,hv',hu'⟩ :=
    (mem_pairedExterior_iff (F := reverseIdentification F)).mp (mem_pairedExterior_reverse F hPair)
  obtain ⟨K,ψ,hψ,hK,_,hKdet⟩ :=
    hCluster e hf hl he hz hy hzSize hySize hε hδ hεJ hδJ hs ht (reverseIdentification F)
      hq hv' hu' hvD (interior_subset huD).1
  exact ⟨boundaryOrbitAt_of_cluster F hA hB.solved hADMB (fun n => hp (φ n))
      (hu.comp hφ.tendsto_atTop) (hv.comp hφ.tendsto_atTop) hJ hJdet huD huOut hvD,
    boundaryOrbitAt_of_cluster (reverseIdentification F) hB hA.solved hADMA (fun n => hq (ψ n))
      (hv'.comp hψ.tendsto_atTop) (hu'.comp hψ.tendsto_atTop) hK hKdet hvD hvOut huD⟩

end QG.Scalar.Geometry
