import QG.Scalar.Fields.Reconstruction.SourcedInverseDensity
import QG.Scalar.Geometry.Dirichlet.Weighted

/-! The mixed coefficient of the compact source and its uniform smallness. -/

noncomputable section
open Matrix Set Filter
open scoped Topology

namespace QG.Scalar.Fields
open QG.Scalar.Geometry
open ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 950000

def sourceMarginDomain : Set SourceJetCoordinates :=
  {q | sourceMetricMargins (sourceBaseMetric q) ∧ sourceMetricMargins (sourcePerturbedMetric q)}

theorem sourceMarginDomain_open : IsOpen sourceMarginDomain := by
  have h₁ : Continuous sourceBaseMetric := sourceBaseMetric_smooth.continuous (n := 0)
  have h₂ : Continuous sourcePerturbedMetric := sourcePerturbedMetric_smooth.continuous (n := 0)
  have hs : Continuous spatialBlock := by
    exact continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply j.succ).comp (continuous_apply i.succ)
  exact ((isOpen_Ioi.preimage (hs.comp h₁).matrix_det).inter
      (isOpen_Iio.preimage h₁.matrix_det)).inter
    ((isOpen_Ioi.preimage (hs.comp h₂).matrix_det).inter
      (isOpen_Iio.preimage h₂.matrix_det))

def sourceTestPoint (z : SourceCoordinates) (v w : AuxiliaryJetSpace) (t s : ℝ) :
    SourceJetCoordinates := (z,t • v + s • w)

def sourceTestD (z : SourceCoordinates) (v w : AuxiliaryJetSpace) (t s : ℝ) : ℝ :=
  fderiv ℝ sourceJetDensity (sourceTestPoint z v w t s) (0,w)

def sourceTestDD (z : SourceCoordinates) (v w : AuxiliaryJetSpace) (t s : ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ sourceJetDensity) (sourceTestPoint z v w t s) (0,v) (0,w)

private theorem testPoint_hasDerivAt_s (z : SourceCoordinates) (v w : AuxiliaryJetSpace) (t s : ℝ) :
    HasDerivAt (fun r => sourceTestPoint z v w t r) (0,w) s := by
  simpa only [sourceTestPoint, one_smul] using
    (hasDerivAt_const s z).prodMk (((hasDerivAt_id' s).smul_const w).const_add (t • v))

private theorem testPoint_hasDerivAt_t (z : SourceCoordinates) (v w : AuxiliaryJetSpace) (t s : ℝ) :
    HasDerivAt (fun r => sourceTestPoint z v w r s) (0,v) t := by
  simpa only [sourceTestPoint, one_smul] using
    (hasDerivAt_const t z).prodMk (((hasDerivAt_id' t).smul_const v).add_const (s • w))

theorem sourceTestD_hasDerivAt (z : SourceCoordinates) (v w : AuxiliaryJetSpace) (t s : ℝ)
    (h : sourceTestPoint z v w t s ∈ sourceMarginDomain) :
    HasDerivAt (fun r => sourceJetDensity (sourceTestPoint z v w t r)) (sourceTestD z v w t s) s := by
  have hF := (sourceJetDensity_smooth _ h.1 h.2 (n := 1)).differentiableAt_one.hasFDerivAt
  exact hF.comp_hasDerivAt_of_eq s (testPoint_hasDerivAt_s z v w t s) rfl

theorem sourceTestDD_hasDerivAt (z : SourceCoordinates) (v w : AuxiliaryJetSpace) (t s : ℝ)
    (h : sourceTestPoint z v w t s ∈ sourceMarginDomain) :
    HasDerivAt (fun r => sourceTestD z v w r s) (sourceTestDD z v w t s) t := by
  have hF := (sourceJetDensity_smooth _ h.1 h.2 (n := 2)).fderiv_right (m := 1) (by norm_num)
  simpa only [sourceTestD, sourceTestDD, Function.comp_apply, map_zero, add_zero] using
    (hF.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq t
      (testPoint_hasDerivAt_t z v w t s) rfl).clm_apply (hasDerivAt_const t (0,w))

private theorem sourceBaseMetric_origin :
    sourceBaseMetric ((sourceFieldOrigin,0),0) = Matrix.diagonal (Fin.cases (-1 : ℝ) (fun _ => 1) : Index → ℝ) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [sourceBaseMetric, sourceFieldOrigin, assemble]
  · simp [sourceBaseMetric, sourceFieldOrigin, assemble, (Fin.succ_ne_zero j).symm]
  · simp [sourceBaseMetric, sourceFieldOrigin, assemble]
  · simp [sourceBaseMetric, sourceFieldOrigin, assemble, Matrix.diagonal_apply, kr]

private theorem sourceBaseMargin_origin : sourceMetricMargins (sourceBaseMetric ((sourceFieldOrigin,0),0)) := by
  have hsp : spatialBlock (sourceBaseMetric ((sourceFieldOrigin,0),0)) = (1 : Mat3) := by
    rw [sourceBaseMetric_origin]
    ext i j
    simp [spatialBlock, Matrix.diagonal_apply, Matrix.one_apply]
  unfold sourceMetricMargins
  rw [hsp, Matrix.det_one, sourceBaseMetric_origin, Matrix.det_diagonal, Fin.prod_univ_succ]
  norm_num

private theorem sourcePerturbedMetric_zero (V : SourceFieldCoordinates) (j : AuxiliaryJetSpace) :
    sourcePerturbedMetric ((V,0),j) = sourceBaseMetric ((V,0),j) := by
  have h : Matrix.of (0 : Index → Index → ℝ) = (0 : Tensor) := by ext i j; rfl
  simp only [sourcePerturbedMetric, h, add_zero]

theorem sourceMarginDomain_origin : ((sourceFieldOrigin,0),0) ∈ sourceMarginDomain := by
  exact ⟨sourceBaseMargin_origin, by simpa only [sourcePerturbedMetric_zero] using sourceBaseMargin_origin⟩

def sourceJetCoefficient (z : SourceCoordinates) (i j : AuxiliaryJet) : ℝ :=
  fderiv ℝ (fderiv ℝ sourceJetDensity) (z,0) (0,Pi.single i 1) (0,Pi.single j 1)

theorem sourceTestDD_eq_coefficients (z : SourceCoordinates) (v w : AuxiliaryJetSpace) :
    sourceTestDD z v w 0 0 = ∑ i, ∑ j, sourceJetCoefficient z i j * v i * w j := by
  let L := fderiv ℝ (fderiv ℝ sourceJetDensity) (z,0)
  have h (u : AuxiliaryJetSpace) : ((0,u) : SourceJetCoordinates) =
      ∑ i, u i • ((0, Pi.single i 1) : SourceJetCoordinates) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · funext j
      rcases j with j | j <;> simp [Prod.snd_sum, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  simp only [sourceTestDD, sourceTestPoint, zero_smul, add_zero]
  change L (0,v) (0,w) = _
  conv_lhs => rw [h v, h w]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, sourceJetCoefficient, L]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem sourceJetCoefficient_continuousAt (z : SourceCoordinates) (h : (z,0) ∈ sourceMarginDomain)
    (i j : AuxiliaryJet) : ContinuousAt (fun p => sourceJetCoefficient p i j) z := by
  have hF := ((sourceJetDensity_smooth _ h.1 h.2 (n := 2)).fderiv_right (m := 1) (by norm_num)).fderiv_right
    (m := 0) (by norm_num)
  have hc : Continuous (fun p : SourceCoordinates => ((p,0) : SourceJetCoordinates)) :=
    continuous_id.prodMk continuous_const
  exact ((hF.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const).comp_of_eq (hc.continuousAt (x := z)) rfl

theorem sourceJetCoefficient_zero (V : SourceFieldCoordinates) (h : ((V,0),0) ∈ sourceMarginDomain)
    (i j : AuxiliaryJet) : sourceJetCoefficient (V,0) i j = 0 := by
  let v : AuxiliaryJetSpace := Pi.single i 1
  let w : AuxiliaryJetSpace := Pi.single j 1
  have hp0 : sourceTestPoint (V,0) v w 0 0 ∈ sourceMarginDomain := by
    simpa only [sourceTestPoint, zero_smul, add_zero] using h
  have hzero (t s : ℝ) : sourceJetDensity (sourceTestPoint (V,0) v w t s) = 0 := by
    simp only [sourceJetDensity, sourceTestPoint, sourcePerturbedMetric_zero, sub_self]
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, sourceTestPoint (V,0) v w t 0 ∈ sourceMarginDomain :=
    (testPoint_hasDerivAt_t (V,0) v w 0 0).continuousAt.eventually
      (sourceMarginDomain_open.eventually_mem hp0)
  have he : (fun t : ℝ => sourceTestD (V,0) v w t 0) =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [hnear] with t ht
    have hs := sourceTestD_hasDerivAt (V,0) v w t 0 ht
    have hg : (fun s : ℝ => sourceJetDensity (sourceTestPoint (V,0) v w t s)) = fun _ => 0 :=
      funext (hzero t)
    rw [hg] at hs
    exact hs.unique (hasDerivAt_const 0 0)
  have hDD := sourceTestDD_hasDerivAt (V,0) v w 0 0 hp0
  simpa only [sourceTestDD, sourceTestPoint, zero_smul, add_zero, sourceJetCoefficient, v, w] using
    (hDD.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const 0 0)

/-- Choose a field radius once. On its entire closed ball, the original
source coefficients are uniformly as small as desired by restricting only
the source metric, since the source coefficient vanishes at zero source. -/
theorem sourceJetCoefficient_uniform_small :
    ∃ r > 0, ∀ ε > 0, ∃ σ > 0, ∀ (V : SourceFieldCoordinates) (M : Index → Index → ℝ),
      dist V sourceFieldOrigin ≤ r → ‖M‖ ≤ σ →
      ((V,M),0) ∈ sourceMarginDomain ∧ ∀ i j, ‖sourceJetCoefficient (V,M) i j‖ ≤ ε := by
  let inc (V : SourceFieldCoordinates) : SourceJetCoordinates := ((V,0),0)
  have hinc : Continuous inc := (continuous_id.prodMk continuous_const).prodMk continuous_const
  have hbaseNear : ∀ᶠ V in 𝓝 sourceFieldOrigin, inc V ∈ sourceMarginDomain :=
    hinc.continuousAt.eventually (sourceMarginDomain_open.eventually_mem sourceMarginDomain_origin)
  obtain ⟨r₀, hr₀, hrsub⟩ := Metric.mem_nhds_iff.mp hbaseNear
  let r := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  let K := Metric.closedBall sourceFieldOrigin r
  have hK : IsCompact K := isCompact_closedBall _ _
  have hbase (V) (hV : V ∈ K) : ((V,0),0) ∈ sourceMarginDomain :=
    hrsub ((Metric.mem_closedBall.mp hV).trans_lt (half_lt_self hr₀))
  refine ⟨r,hr,fun ε hε => ?_⟩
  let push (p : (Index → Index → ℝ) × SourceFieldCoordinates) : SourceJetCoordinates := ((p.2,p.1),0)
  have hpush : Continuous push := (continuous_snd.prodMk continuous_fst).prodMk continuous_const
  have hmargin : ∀ᶠ M : (Index → Index → ℝ) in 𝓝 0, ∀ V ∈ K, ((V,M),0) ∈ sourceMarginDomain := by
    apply hK.eventually_forall_of_forall_eventually
    intro V hV
    exact hpush.continuousAt.eventually (sourceMarginDomain_open.eventually_mem (hbase V hV))
  have hsmall (i j : AuxiliaryJet) : ∀ᶠ M : (Index → Index → ℝ) in 𝓝 0, ∀ V ∈ K,
      ‖sourceJetCoefficient (V,M) i j‖ < ε := by
    apply hK.eventually_forall_of_forall_eventually
    intro V hV
    let swap : (Index → Index → ℝ) × SourceFieldCoordinates → SourceCoordinates := fun p => (p.2,p.1)
    have hswap : Continuous swap := continuous_snd.prodMk continuous_fst
    have hc := (sourceJetCoefficient_continuousAt (V,0) (hbase V hV) i j).comp_of_eq
      (hswap.continuousAt (x := (0,V))) rfl
    have he : sourceJetCoefficient (V,0) i j = 0 := sourceJetCoefficient_zero V (hbase V hV) i j
    have hn := hc.norm
    change Tendsto (fun p => ‖sourceJetCoefficient (p.2,p.1) i j‖) (𝓝 (0,V))
      (𝓝 ‖sourceJetCoefficient (V,0) i j‖) at hn
    rw [he,norm_zero] at hn
    exact hn.eventually (gt_mem_nhds hε)
  have hsmall' : ∀ᶠ M : (Index → Index → ℝ) in 𝓝 0, ∀ i j, ∀ V ∈ K,
      ‖sourceJetCoefficient (V,M) i j‖ < ε := eventually_all.mpr fun i => eventually_all.mpr (hsmall i)
  obtain ⟨σ₀,hσ₀,hball⟩ := Metric.mem_nhds_iff.mp (hmargin.and hsmall')
  refine ⟨σ₀ / 2, half_pos hσ₀, fun V M hV hM => ?_⟩
  have hMb : M ∈ Metric.ball (0 : Index → Index → ℝ) σ₀ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hM.trans_lt (half_lt_self hσ₀)
  exact ⟨(hball hMb).1 V hV, fun i j => ((hball hMb).2 i j V hV).le⟩

end QG.Scalar.Fields
