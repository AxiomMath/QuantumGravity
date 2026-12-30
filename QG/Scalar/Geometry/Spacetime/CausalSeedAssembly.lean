import QG.Scalar.Geometry.Spacetime.CausalSeedOverlap
import QG.Scalar.Geometry.Spacetime.ComparisonWaitUniqueness

/-! A local marked isometry at each point supplies initial patches on
the two original causal developments. -/

noncomputable section
open Set Matrix

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical QG.Canonical.CommonDevelopment

/-- Open isometry neighborhoods within both solved strips, identifying
the marked slice in both directions. -/
def LocalMarkedComparisons (A B : Wait) {O O' : Set Space3}
    (σ : SliceIdentification O O') : Prop :=
  ∀ r ∈ O, ∃ P : OpenComparison A B,
    (A.time,r) ∈ P.source ∧
    (∀ p ∈ P.source, p.1 ∈ A.times) ∧ (∀ p ∈ P.target, p.1 ∈ B.times) ∧
    (∀ w ∈ O, (A.time,w) ∈ P.source → P.toFun (A.time,w) = (B.time,σ.toFun w)) ∧
    (∀ w ∈ O', (B.time,w) ∈ P.target → P.invFun (B.time,w) = (A.time,σ.invFun w))

/-- Local marked isometries on two strips with causal speed and vertical
causality bounds yield compatible, two-sided attached initial patches. -/
theorem initialPatches_of_local_marked_comparisons {c : Constants} {A B : Wait}
    {O O' : Set Space3} (hO : IsOpen O) (hO' : IsOpen O')
    (σ : SliceIdentification O O') (hLocal : LocalMarkedComparisons A B σ)
    (hSA : SolvedWait c A) (hSB : SolvedWait c B)
    (hAT : OrdConnected A.times) (hBT : OrdConnected B.times)
    (hVA : VerticalCausality A) (hVB : VerticalCausality B)
    {CA CB : ℝ} (hCA : CausalSpeedBound A CA) (hCB : CausalSpeedBound B CB)
    (hADMA : ∀ p : Four, p.1 ∈ A.times → ∃ (h : Mat3) (N : ℝ) (V : Space3),
      h.PosDef ∧ 0 < N ∧ A.metric p = assemble h N (fun i => V i))
    (hADMB : ∀ p : Four, p.1 ∈ B.times → ∃ (h : Mat3) (N : ℝ) (V : Space3),
      h.PosDef ∧ 0 < N ∧ B.metric p = assemble h N (fun i => V i)) :
    InitialPatches (A := A) (B := B) σ := by
  have hExists (r : O) : ∃ Q : OpenComparison A B, (A.time,r.1) ∈ Q.source ∧
      CausallyAttached A O ∅ Q.source ∧ CausallyAttached B O' ∅ Q.target ∧
      (∀ w ∈ O, (A.time,w) ∈ Q.source → Q.toFun (A.time,w) = (B.time,σ.toFun w)) ∧
      (∀ w ∈ O', (B.time,w) ∈ Q.target → Q.invFun (B.time,w) = (A.time,σ.invFun w)) := by
    obtain ⟨P,hr,hAP,hBP,hPa,hPb⟩ := hLocal r.1 r.2
    refine P.exists_attached_restriction hO hO' σ r.2 hr hSA.times_open hSB.times_open hAT hBT
      hVA hVB hCA hCB (fun p hp => ⟨hAP p hp,?_⟩) (fun p hp => ⟨hBP p hp,?_⟩) hPa hPb
    · obtain ⟨h,N,V,hh,hN,hg⟩ := hADMA p (hAP p hp)
      exact ⟨h,N,V,Matrix.isHermitian_iff_isSymm.mp hh.1,hN,hg⟩
    · obtain ⟨h,N,V,hh,hN,hg⟩ := hADMB p (hBP p hp)
      exact ⟨h,N,V,Matrix.isHermitian_iff_isSymm.mp hh.1,hN,hg⟩
  choose P hp hPa hPb hMa hMb using hExists
  refine ⟨P,hp,?_,hPa,hPb,hMa⟩
  intro i j
  exact ⟨(P i).eqOn_of_attached σ (P j) hSA hSB hAT hVA hADMA hADMB
      (hPa i) (hPb i) (hPa j) (hPb j) (hMa i) (hMb i) (hMa j) (hMb j),
    (P i).symm.eqOn_of_attached (reverseSlice σ) (P j).symm hSB hSA hBT hVB hADMB hADMA
      (hPb i) (hPa i) (hPb j) (hPa j) (hMb i) (hMa i) (hMb j) (hMa j)⟩

private theorem comparisonWait_slice_ADM_metric {c : Constants} {x : Realized c}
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

/-- The actual Einstein comparison waits supply both speed bounds and
vertical traces on one smaller ball. A local marked comparison germ at each
slice point therefore gives the required causal seed patches. -/
theorem EinsteinFlow.comparisonWait_initialPatches_of_speed {c : Constants} (F : EinsteinFlow c) :
    ∃ d > 0, d ≤ F.size ∧
      ∀ {x : Realized c} (e : QG.Canonical.Background x), e.flow = F.flow → e.lift = F.base.lift →
        e.time ≤ F.time → ∀ {y z : Amp} {δ ε t s : ℝ}, SmoothEnergy y → SmoothEnergy z →
          xNorm 6 y ≤ δ → xNorm 6 z ≤ ε → δ ∈ Ioc 0 e.small → ε ∈ Ioc 0 e.small →
          δ ≤ d → ε ≤ d → ∀ (ht : t ∈ comparisonTimes e δ) (hs : s ∈ comparisonTimes e ε)
            {O O' : Set Space3}, IsOpen O → IsOpen O' → ∀ σ : SliceIdentification O O',
            (∀ C, CausalSpeedBound (comparisonWait e y δ t ht) C →
              LocalMarkedComparisons (comparisonWait e y δ t ht) (comparisonWait e z ε s hs) σ) →
            InitialPatches (A := comparisonWait e y δ t ht) (B := comparisonWait e z ε s hs) σ := by
  obtain ⟨d₁,hd₁,hF₁,C,_,hSpeed⟩ := F.causal_coordinate_speed
  obtain ⟨d₂,hd₂,_,hVert⟩ := F.vertical_timelike
  refine ⟨min d₁ d₂,lt_min hd₁ hd₂,(min_le_left _ _).trans hF₁,?_⟩
  intro x e hf hl htime y z δ ε t s hy hz hySize hzSize hδ hε hδd hεd ht hs O O' hO hO' σ hLocal
  have hSmall {ρ a : ℝ} (hρ : 0 < ρ) (ha : a ∈ comparisonTimes e ρ) :
      |a| < 4 * F.time / ρ :=
    ((abs_lt.mpr ha).trans_le (div_le_div_of_nonneg_right htime hρ.le)).trans (F.public_time hρ)
  have hA_vert : VerticalCausality (comparisonWait e y δ t ht) := by
    intro p hp
    change metricPair (metricPath c e.lift (e.flow y) p) (1,0) (1,0) ≤ 0
    rw [hf,hl]
    exact (hVert hy hySize ⟨hδ.1,hδd.trans (min_le_right _ _)⟩ p (hSmall hδ.1 hp)).le
  have hB_vert : VerticalCausality (comparisonWait e z ε s hs) := by
    intro p hp
    change metricPair (metricPath c e.lift (e.flow z) p) (1,0) (1,0) ≤ 0
    rw [hf,hl]
    exact (hVert hz hzSize ⟨hε.1,hεd.trans (min_le_right _ _)⟩ p (hSmall hε.1 hp)).le
  have hA_speed : CausalSpeedBound (comparisonWait e y δ t ht) C := by
    intro p hp v hvt hv
    change metricPair (metricPath c e.lift (e.flow y) p) v v ≤ 0 at hv
    rw [hf,hl] at hv
    exact hSpeed hy hySize ⟨hδ.1,hδd.trans (min_le_left _ _)⟩ p (hSmall hδ.1 hp) v hvt hv
  have hB_speed : CausalSpeedBound (comparisonWait e z ε s hs) C := by
    intro p hp v hvt hv
    change metricPair (metricPath c e.lift (e.flow z) p) v v ≤ 0 at hv
    rw [hf,hl] at hv
    exact hSpeed hz hzSize ⟨hε.1,hεd.trans (min_le_left _ _)⟩ p (hSmall hε.1 hp) v hvt hv
  exact initialPatches_of_local_marked_comparisons hO hO' σ (hLocal C hA_speed)
    (comparisonWait_solved e hy hySize hδ ht) (comparisonWait_solved e hz hzSize hε hs)
    ordConnected_Ioo ordConnected_Ioo hA_vert hB_vert hA_speed hB_speed
    (comparisonWait_slice_ADM_metric e hy hySize hδ ht) (comparisonWait_slice_ADM_metric e hz hzSize hε hs)

/-- The actual Einstein comparison waits supply both speed bounds and
vertical traces on one smaller ball. A local marked comparison germ at each
slice point therefore gives the required causal seed patches. -/
theorem EinsteinFlow.comparisonWait_initialPatches {c : Constants} (F : EinsteinFlow c) :
    ∃ d > 0, d ≤ F.size ∧
      ∀ {x : Realized c} (e : QG.Canonical.Background x), e.flow = F.flow → e.lift = F.base.lift →
        e.time ≤ F.time → ∀ {y z : Amp} {δ ε t s : ℝ}, SmoothEnergy y → SmoothEnergy z →
          xNorm 6 y ≤ δ → xNorm 6 z ≤ ε → δ ∈ Ioc 0 e.small → ε ∈ Ioc 0 e.small →
          δ ≤ d → ε ≤ d → ∀ (ht : t ∈ comparisonTimes e δ) (hs : s ∈ comparisonTimes e ε)
            {O O' : Set Space3}, IsOpen O → IsOpen O' → ∀ σ : SliceIdentification O O',
            LocalMarkedComparisons (comparisonWait e y δ t ht) (comparisonWait e z ε s hs) σ →
            InitialPatches (A := comparisonWait e y δ t ht) (B := comparisonWait e z ε s hs) σ := by
  obtain ⟨d,hd,hF,hP⟩ := F.comparisonWait_initialPatches_of_speed
  refine ⟨d,hd,hF,?_⟩
  intro x e hf hl htime y z δ ε t s hy hz hySize hzSize hδ hε hδd hεd ht hs O O' hO hO' σ hLocal
  exact hP e hf hl htime hy hz hySize hzSize hδ hε hδd hεd ht hs hO hO' σ (fun _ _ => hLocal)

end QG.Scalar.Geometry
