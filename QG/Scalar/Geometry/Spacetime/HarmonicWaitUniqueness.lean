import QG.Scalar.Geometry.Spacetime.HarmonicWaitCoordinates
import QG.Scalar.Geometry.Spacetime.HarmonicLocalUniqueness
import QG.Scalar.Geometry.Spacetime.ChartComparison
import QG.Scalar.Geometry.Spacetime.CausalSeedAssembly

/-! Local geometric uniqueness on the actual signed Einstein waits. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open ScalarModel Canonical Canonical.CommonDevelopment Gauge

private theorem inverseChart_time_component {Y : Four → Four} {T : Set Space3}
    (hT : IsOpen T) {r : Space3} (hr : r ∈ T) {t : ℝ}
    (hY : DifferentiableAt ℝ Y (0,r)) (hSlice : ∀ w ∈ T, (Y (0,w)).1 = t)
    (v : Four) : (fderiv ℝ Y (0,r) v).1 = (fderiv ℝ Y (0,r) (1,0)).1 * v.1 := by
  let D := fderiv ℝ Y (0,r)
  let J : Space3 →L[ℝ] Four := ContinuousLinearMap.inr ℝ ℝ Space3
  have hJ : HasFDerivAt (fun w : Space3 => (0,w)) J r :=
    (hasFDerivAt_const (0 : ℝ) r).prodMk (hasFDerivAt_id r)
  have hSliceEq : (fun w => (Y (0,w)).1) =ᶠ[𝓝 r] fun _ => t :=
    (show ∀ᶠ w in 𝓝 r, w ∈ T from hT.mem_nhds hr).mono hSlice
  have hcomp := (hY.hasFDerivAt.comp r hJ).fst.fderiv
  have hsp (w : Space3) : (D (0,w)).1 = 0 := by
    change ((ContinuousLinearMap.fst ℝ ℝ Space3).comp (D.comp J)) w = 0
    rw [← hcomp]
    change fderiv ℝ (fun x : Space3 => (Y (0,x)).1) r w = 0
    rw [hSliceEq.fderiv_eq]
    simp
  have hv : v = v.1 • (1,0) + (0,v.2) := by ext <;> simp
  calc
    _ = (D (v.1 • (1,0) + (0,v.2))).1 := congrArg (fun z => (D z).1) hv
    _ = _ := by rw [map_add,map_smul]; simp [hsp, D, smul_eq_mul, mul_comm]

private theorem commonChart_time_component (C D : OpenPartialHomeomorph Four Four)
    (hC : ContDiffOn ℝ 1 C C.source) (hCs : ContDiffOn ℝ 1 C.symm C.target)
    (hDs : ContDiffOn ℝ 1 D.symm D.target) {T : Set Space3}
    (hT : IsOpen T) {r : Space3} (hr : r ∈ T) {t s : ℝ}
    (hSlice : ∀ w ∈ T, (0,w) ∈ C.target ∩ D.target ∧
      C.symm (0,w) = (t,w) ∧ (D.symm (0,w)).1 = s)
    (hCpos : 0 < (fderiv ℝ C.symm (0,r) (1,0)).1)
    (hDpos : 0 < (fderiv ℝ D.symm (0,r) (1,0)).1) :
    ∃ k > 0, ∀ v : Four, (fderiv ℝ ((D.symm : Four → Four) ∘ C) (t,r) v).1 = k * v.1 := by
  obtain ⟨⟨hCr,hDr⟩,hL,_⟩ := hSlice r hr
  have hsrc : (t,r) ∈ C.source := hL ▸ C.map_target hCr
  have hC0 : C (t,r) = (0,r) := by rw [← hL,C.right_inv hCr]
  have hCa := (hC.contDiffAt (C.open_source.mem_nhds hsrc)).differentiableAt one_ne_zero
  have hCsa := (hCs.contDiffAt (C.open_target.mem_nhds hCr)).differentiableAt one_ne_zero
  have hDsa := (hDs.contDiffAt (D.open_target.mem_nhds hDr)).differentiableAt one_ne_zero
  let a := (fderiv ℝ C.symm (0,r) (1,0)).1
  let b := (fderiv ℝ D.symm (0,r) (1,0)).1
  refine ⟨b/a,div_pos hDpos hCpos,fun v => ?_⟩
  have ha := inverseChart_time_component hT hr hCsa
    (fun w hw => by rw [(hSlice w hw).2.1]) (fderiv ℝ C (t,r) v)
  have hb := inverseChart_time_component hT hr hDsa (fun w hw => (hSlice w hw).2.2)
    (fderiv ℝ C (t,r) v)
  have hi := congrArg (fun v : Four => v.1) (jacobian_inverse_apply C hC hCs hsrc v)
  rw [hC0] at hi
  have hh : (fderiv ℝ C (t,r) v).1 = v.1/a :=
    (eq_div_iff hCpos.ne').mpr (by simpa [a,mul_comm] using ha.symm.trans hi)
  have hd : DifferentiableAt ℝ D.symm (C (t,r)) := hC0.symm ▸ hDsa
  rw [(hd.hasFDerivAt.comp (t,r) hCa.hasFDerivAt).fderiv]
  change (fderiv ℝ D.symm (C (t,r)) (fderiv ℝ C (t,r) v)).1 = _
  rw [hC0,hb,hh]
  dsimp only [b]
  ring

private theorem harmonicChart_solution {c : Constants} {A : Wait} (hA : SolvedWait c A)
    (C : OpenPartialHomeomorph Four Four) (hSource : C.source ⊆ A.times ×ˢ univ)
    (hC : ∀ n : ℕ, ContDiffOn ℝ n C C.source ∧ ContDiffOn ℝ n C.symm C.target)
    (hSymm : ∀ q ∈ C.source, (A.metric q)ᵀ = A.metric q)
    (hW : ∀ q ∈ C.source, ∀ a, box A.metric (coordinate a ∘ C) q = 0)
    {U : Set Four} (hU : U ⊆ C.target) :
    HarmonicSolutionOn c (pullMetric C.symm A.metric) (A.scalar ∘ C.symm) U := by
  obtain ⟨hS,hEq⟩ := hA.harmonicChart_equations C hSource hC hSymm hW
  refine ⟨(contDiffOn_infty.mpr fun n => (hS n).1.mono hU),
    (contDiffOn_infty.mpr fun n => (hS n).2.mono hU),
    fun p hp => (hEq p (hU hp)).1,
    fun p hp => (hEq p (hU hp)).2.1,
    fun p hp => (hEq p (hU hp)).2.2.1,
    fun p hp => (hEq p (hU hp)).2.2.2.1,
    fun p hp => (hEq p (hU hp)).2.2.2.2⟩

/-- Smooth local isometries on both signed sides of each matched point,
carrying the scalar and identifying the actual marked slices. -/
theorem comparisonWait_localMarkedComparisons {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) {y z : Amp} {δ ε t s : ℝ}
    (hy : SmoothEnergy y) (hz : SmoothEnergy z) (hySize : xNorm 6 y ≤ δ) (hzSize : xNorm 6 z ≤ ε)
    (hδ : δ ∈ Ioc 0 e.small) (hε : ε ∈ Ioc 0 e.small)
    (ht : t ∈ comparisonTimes e δ) (hs : s ∈ comparisonTimes e ε)
    {O O' : Set Space3} (hO : IsOpen O) (hO' : IsOpen O')
    (σ : SliceIdentification O O') (hM : σ.matches
      (comparisonWait e y δ t ht).cauchy (comparisonWait e z ε s hs).cauchy)
    {v : ℝ} (hSpeed : CausalSpeedBound (comparisonWait e y δ t ht) v) :
    LocalMarkedComparisons (comparisonWait e y δ t ht) (comparisonWait e z ε s hs) σ := by
  intro r hr
  let A := comparisonWait e y δ t ht
  let B := comparisonWait e z ε s hs
  obtain ⟨C,D,T,hT,hrT,hTO,hCU,hDU,hSmooth,hCW,hDW,hCslice,hDslice,hData⟩ :=
    comparisonWait_exists_matched_harmonic_firstJets e hy hz hySize hzSize hδ hε ht hs hO hO' σ hM hr
  let U := C.target ∩ D.target
  let g := pullMetric C.symm A.metric
  let k := pullMetric D.symm B.metric
  let φ := A.scalar ∘ C.symm
  let ψ := B.scalar ∘ D.symm
  have hU : IsOpen U := C.open_target.inter D.open_target
  have hUT : ∀ w ∈ T, (0,w) ∈ U := fun w hw => (hData w hw).1
  have hg : HarmonicSolutionOn c g φ U := harmonicChart_solution
    (comparisonWait_solved e hy hySize hδ ht) C hCU (fun n => ⟨(hSmooth n).1,(hSmooth n).2.1⟩)
    (fun _ hp => comparisonWait_metric_symmetric e hy hySize hδ ht (hCU hp).1) hCW inter_subset_left
  have hk : HarmonicSolutionOn c k ψ U := harmonicChart_solution
    (comparisonWait_solved e hz hzSize hε hs) D hDU (fun n => ⟨(hSmooth n).2.2.1,(hSmooth n).2.2.2⟩)
    (fun _ hp => comparisonWait_metric_symmetric e hz hzSize hε hs (hDU hp).1) hDW inter_subset_right
  obtain ⟨⟨hrC,hrD⟩,hrC',hrD',_,_,_,_,hpos,hg₀,hCpos,hDpos⟩ := hData r hrT
  have hSlice (w : Space3) (hw : w ∈ T) : (0,w) ∈ U ∧ g (0,w) = k (0,w) ∧ φ (0,w) = ψ (0,w) ∧
      fderiv ℝ φ (0,w) = fderiv ℝ ψ (0,w) ∧ ∀ a, matrixD g a (0,w) = matrixD k a (0,w) := by
    obtain ⟨h₁,_,_,h₂,h₃,h₄,h₅,_,_,_,_⟩ := hData w hw
    exact ⟨h₁,h₂,h₃,h₄,h₅⟩
  obtain ⟨P,hP,hrP,hPU,hGeom,hScalar⟩ := harmonic_local_unique hU hT hrT (hUT r hrT) hg hk hpos hg₀ hSlice
  let Q := P ∩ Prod.snd ⁻¹' T
  have hQ : IsOpen Q := hP.inter (hT.preimage continuous_snd)
  have hQC : Q ⊆ C.target := inter_subset_left.trans (hPU.trans inter_subset_left)
  have hQD : Q ⊆ D.target := inter_subset_left.trans (hPU.trans inter_subset_right)
  obtain ⟨b,hb,hTime⟩ := commonChart_time_component C D (hSmooth 1).1 (hSmooth 1).2.1
    (hSmooth 1).2.2.2 hT hrT (fun w hw => by
      obtain ⟨hw',hs₁,hs₂,_⟩ := hData w hw
      exact ⟨hw',hs₁,by rw [hs₂]⟩) hCpos hDpos
  have hCr : (t,r) ∈ C.source := hrC' ▸ C.map_target hrC
  have hC0 : C (t,r) = (0,r) := by rw [← hrC',C.right_inv hrC]
  apply openComparison_of_chart_agreement σ C D
    (fun n => ⟨(hSmooth n).1,(hSmooth n).2.1⟩) (fun n => ⟨(hSmooth n).2.2.1,(hSmooth n).2.2.2⟩)
    hQ hQC hQD hCr (by change C (t,r) ∈ Q; rw [hC0]; exact ⟨hrP,hrT⟩)
    (fun _ hp => (hCU hp).1) (fun _ hp => (hDU hp).1)
    (hGeom.mono inter_subset_left) (hScalar.mono inter_subset_left) hSpeed hb hTime
  · intro w _ hw hp
    change C (t,w) ∈ Q at hp
    change D.symm (C (t,w)) = (s,σ.toFun w)
    rw [hCslice w hw] at hp ⊢
    exact (hData w hp.2).2.2.1
  · intro w hw hwD hp
    change D (s,w) ∈ Q at hp
    change C.symm (D (s,w)) = (t,σ.invFun w)
    rw [hDslice w hwD] at hp ⊢
    exact (hData (σ.invFun w) hp.2).2.1

/-- The harmonic Cauchy comparison supplies attached initial patches on
the two actual Einstein waits. -/
theorem EinsteinFlow.comparisonWait_harmonicInitialPatches {c : Constants} (F : EinsteinFlow c) :
    ∃ d > 0, d ≤ F.size ∧
      ∀ {x : Realized c} (e : QG.Canonical.Background x), e.flow = F.flow → e.lift = F.base.lift →
        e.time ≤ F.time → ∀ {y z : Amp} {δ ε t s : ℝ}, SmoothEnergy y → SmoothEnergy z →
          xNorm 6 y ≤ δ → xNorm 6 z ≤ ε → δ ∈ Ioc 0 e.small → ε ∈ Ioc 0 e.small →
          δ ≤ d → ε ≤ d → ∀ (ht : t ∈ comparisonTimes e δ) (hs : s ∈ comparisonTimes e ε)
            {O O' : Set Space3}, IsOpen O → IsOpen O' → ∀ σ : SliceIdentification O O',
            σ.matches (comparisonWait e y δ t ht).cauchy (comparisonWait e z ε s hs).cauchy →
            InitialPatches (A := comparisonWait e y δ t ht) (B := comparisonWait e z ε s hs) σ := by
  obtain ⟨d,hd,hF,hP⟩ := F.comparisonWait_initialPatches_of_speed
  refine ⟨d,hd,hF,?_⟩
  intro x e hf hl htime y z δ ε t s hy hz hySize hzSize hδ hε hδd hεd ht hs O O' hO hO' σ hM
  exact hP e hf hl htime hy hz hySize hzSize hδ hε hδd hεd ht hs hO hO' σ
    (fun _ hSpeed => comparisonWait_localMarkedComparisons e hy hz hySize hzSize hδ hε ht hs hO hO' σ hM hSpeed)

end QG.Scalar.Geometry
