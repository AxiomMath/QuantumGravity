import QG.Scalar.Geometry.Spacetime.GaugeScalar
import QG.Scalar.Geometry.Spacetime.HarmonicEinstein
import QG.Scalar.Geometry.Spacetime.FrameCurvature
import QG.Scalar.Geometry.Spacetime.Development
import QG.Scalar.Fields.Reconstruction.CausalNormal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! The connection transformation law for open isometry patches. -/

noncomputable section
open Filter Matrix Set Metric
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment QG.Scalar.Fields Gauge

private theorem exists_bump_at {U : Set Four} (hU : IsOpen U) {p : Four} (hp : p ∈ U) :
    ∃ b : ContDiffBump p, tsupport b ⊆ U := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  let b : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
  exact ⟨b, b.tsupport_eq ▸ (closedBall_subset_ball (show r / 2 < r from half_lt_self hr)).trans hball⟩

private theorem contDiff_bump_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Four} (hU : IsOpen U) {p : Four} {n : ℕ∞} {f : Four → E}
    (hf : ContDiffOn ℝ n f U) (b : ContDiffBump p) (hb : tsupport b ⊆ U) :
    ContDiff ℝ n (fun x => b x • f x) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q ∈ U
  · exact b.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hq))
  · have hs : q ∈ (tsupport b)ᶜ := fun h => hq (hb h)
    apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
    have ho : IsOpen (tsupport b)ᶜ := isClosed_closure.isOpen_compl
    filter_upwards [ho.mem_nhds hs] with x hx
    have hz : b x = 0 := Function.notMem_support.mp (fun h => hx (subset_closure h))
    simp [hz]

private theorem matrixD_congr {f g : Metric4} {p : Four} (h : f =ᶠ[𝓝 p] g) (i : Index) :
    matrixD f i p = matrixD g i p := by
  ext a b
  have he : (fun x => f x a b) =ᶠ[𝓝 p] (fun x => g x a b) :=
    h.mono fun x hx => congrFun (congrFun hx a) b
  exact congrArg (fun d : Four →L[ℝ] ℝ => d (unit4 i)) he.fderiv_eq

private theorem gamma_congr {g h : Metric4} {p : Four} (he : g =ᶠ[𝓝 p] h) (i : Index) :
    gamma g i p = gamma h i p := by
  ext a b
  simp only [gamma_apply, connection, he.eq_of_nhds]
  apply congrArg (fun x : ℝ => x / 2)
  apply Finset.sum_congr rfl
  intro j _
  rw [← matrixD_apply (f := g), matrixD_congr he i,
    ← matrixD_apply (f := g), matrixD_congr he b,
    ← matrixD_apply (f := g), matrixD_congr he j]
  rfl

private theorem jacobian_eventuallyEq {u v : Four → Four} {p : Four}
    (he : u =ᶠ[𝓝 p] v) : jacobian u =ᶠ[𝓝 p] jacobian v :=
  he.fderiv.mono fun _ hx => congrArg matrixOf hx

private theorem metricPair_unit (g : Tensor) (i j : Index) :
    metricPair g (unit4 i) (unit4 j) = g i j := by
  have hu (a b : Index) : coordinate a (unit4 b) = if a = b then 1 else 0 := by
    simpa only [matrixOf_apply, ContinuousLinearMap.id_apply, Matrix.one_apply, coordinate_apply]
      using congrFun (congrFun matrixOf_id a) b
  simp [metricPair, ← coordinate_apply, hu, mul_ite]

/-- The Christoffel connection law is local to an open isometry patch. -/
theorem OpenComparison.connection_at {A B : Wait} (F : OpenComparison A B)
    (hA : ∀ p ∈ F.source, (A.metric p).det ≠ 0)
    (hB : ∀ q ∈ F.target, (B.metric q).det ≠ 0)
    (hBs : ∀ q ∈ F.target, (B.metric q)ᵀ = B.metric q)
    (hBg : ∀ i j, ContDiffOn ℝ 1 (fun q => B.metric q i j) F.target)
    {p : Four} (hp : p ∈ F.source) (i : Index) :
    jacobian F.toFun p * gamma A.metric i p = matrixD (jacobian F.toFun) i p +
      pullGamma F.toFun B.metric i p * jacobian F.toFun p := by
  let q := F.toFun p
  have hq := F.maps hp
  have hpN := F.source_open.mem_nhds hp
  have hf := ((F.smooth 2).1 p hp).contDiffAt hpN
  have hEq : pullMetric F.toFun B.metric =ᶠ[𝓝 p] A.metric := by
    filter_upwards [hpN] with x hx
    rw [pullMetric_eq]
    ext a b
    simpa only [Matrix.of_apply, metricPair_unit] using (F.isometry x hx (unit4 a) (unit4 b)).symm
  have hJ : IsUnit (jacobian F.toFun p).det := by
    have hD := hA p hp
    rw [← hEq.eq_of_nhds, pullMetric, det_mul, det_mul, det_transpose] at hD
    exact isUnit_iff_ne_zero.mpr (fun he => hD (by simp [he]))
  obtain ⟨b, hb⟩ := exists_bump_at F.source_open hp
  obtain ⟨d, hd⟩ := exists_bump_at F.target_open hq
  let f : Four → Four := fun x => b x • F.toFun x
  let g : Metric4 := fun x => d x • B.metric x
  have hfC : ContDiff ℝ 2 f := contDiff_bump_smul F.source_open (F.smooth 2).1 b hb
  have hgC : SmoothMatrix 1 g := fun a b => contDiff_bump_smul F.target_open (hBg a b) d hd
  have hge : g =ᶠ[𝓝 q] B.metric := d.eventuallyEq_one.mono fun x hx => by simp [g, hx]
  have hfe : f =ᶠ[𝓝 p] F.toFun := b.eventuallyEq_one.mono fun x hx => by simp [f, hx]
  have hgs : ∀ x, (g x)ᵀ = g x := by
    intro x
    by_cases hx : x ∈ F.target
    · simp only [g, Matrix.transpose_smul, hBs x hx]
    · have hz : d x = 0 := Function.notMem_support.mp (fun h => hx (hd (subset_closure h)))
      simp [g, hz]
  have hj := jacobian_eventuallyEq hfe
  have hq' : f p = q := hfe.eq_of_nhds
  have hge' : g ∘ f =ᶠ[𝓝 p] B.metric ∘ F.toFun :=
    (hge.comp_tendsto (by rw [← hq']; exact hfC.continuous.continuousAt)).trans
      (hfe.mono fun _ hx => congrArg B.metric hx)
  have hpull : pullMetric f g =ᶠ[𝓝 p] A.metric := by
    apply Filter.EventuallyEq.trans _ hEq
    filter_upwards [hj, hge'] with x hx hy
    change g (f x) = B.metric (F.toFun x) at hy
    simp only [pullMetric, hx, hy]
  have hΓ := pullMetric_connection hfC hgC hgs i p (hj.eq_of_nhds ▸ hJ)
    (by rw [hq', hge.eq_of_nhds]; exact isUnit_iff_ne_zero.mpr (hB _ hq))
  have hΓ' : pullGamma f g i p = pullGamma F.toFun B.metric i p := by
    simp only [pullGamma, hj.eq_of_nhds, hq', gamma_congr hge, q]
  rw [hj.eq_of_nhds, gamma_congr hpull, matrixD_congr hj, hΓ'] at hΓ
  exact hΓ

private theorem d4_eventuallyEq {f g : Function4} {p : Four}
    (he : f =ᶠ[𝓝 p] g) (i : Index) : d4 f i =ᶠ[𝓝 p] d4 g i :=
  he.fderiv.mono fun _ h => congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 i)) h

private theorem box_congr {g h : Metric4} {φ ψ : Function4} {p : Four}
    (hg : g =ᶠ[𝓝 p] h) (hφ : φ =ᶠ[𝓝 p] ψ) :
    box g φ p = box h ψ p := by
  have h₁ (i : Index) : d4 φ i p = d4 ψ i p := (d4_eventuallyEq hφ i).eq_of_nhds
  have h₂ (i j : Index) : d4 (d4 φ j) i p = d4 (d4 ψ j) i p :=
    (d4_eventuallyEq (d4_eventuallyEq hφ j) i).eq_of_nhds
  have h₃ (a i j : Index) : connection g p a i j = connection h p a i j :=
    congrArg (fun B : Tensor => B a j) (gamma_congr hg i)
  simp only [box, hg.eq_of_nhds, h₁, h₂, h₃]

private theorem box_pullback_at {u : Four → Four} {g : Metric4} {φ : Function4}
    (hu : ContDiff ℝ 2 u) (hg : SmoothMatrix 1 g) (hφ : ContDiff ℝ 2 φ)
    (hs : ∀ p, (g p)ᵀ = g p) {p : Four} (hJ : IsUnit (jacobian u p).det)
    (hn : IsUnit (g (u p)).det) :
    box (pullMetric u g) (φ ∘ u) p = box g φ (u p) := by
  let J := jacobian u p
  let G := g (u p)
  let H := scalarHessian g φ (u p)
  have htr (A B : Tensor) : contract A B = (Aᵀ * B).trace := by
    simp only [contract, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_comm
  have hG : Gᵀ = G := hs (u p)
  have hP : (Jᵀ * G * J)ᵀ = Jᵀ * G * J := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hG, Matrix.mul_assoc]
  rw [box_eq_contract, box_eq_contract, pullScalarHessian hu hg hφ hs p hJ hn]
  change contract (Jᵀ * G * J)⁻¹ (Jᵀ * H * J) = contract G⁻¹ H
  rw [htr, htr, Matrix.transpose_nonsing_inv, hP, Matrix.transpose_nonsing_inv, hG,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  have he :
      J⁻¹ * (G⁻¹ * (Jᵀ)⁻¹) * (Jᵀ * H * J) = J⁻¹ * (G⁻¹ * H * J) := calc
    _ = J⁻¹ * (G⁻¹ * ((Jᵀ)⁻¹ * Jᵀ) * H * J) := by noncomm_ring
    _ = _ := by
      rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_transpose J hJ), Matrix.mul_one]
  rw [he, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hJ, Matrix.mul_one]

/-- The scalar wave operator transforms on open coordinate patches, with
nonsingularity required at the points used by the equation. -/
theorem box_pullback_on {U V : Set Four} (hU : IsOpen U) (hV : IsOpen V)
    {u : Four → Four} {g : Metric4} {φ : Function4} {p : Four}
    (hp : p ∈ U) (hq : u p ∈ V) (hu : ContDiffOn ℝ 2 u U)
    (hg : ∀ i j, ContDiffOn ℝ 1 (fun q => g q i j) V)
    (hφ : ContDiffOn ℝ 2 φ V) (hs : ∀ q ∈ V, (g q)ᵀ = g q)
    (hJ : IsUnit (jacobian u p).det) (hn : IsUnit (g (u p)).det) :
    box (pullMetric u g) (φ ∘ u) p = box g φ (u p) := by
  obtain ⟨b,hb⟩ := exists_bump_at hU hp
  obtain ⟨d,hd⟩ := exists_bump_at hV hq
  let f : Four → Four := fun z => b z • u z
  let G : Metric4 := fun z => d z • g z
  let ψ : Function4 := fun z => d z • φ z
  have hf : ContDiff ℝ 2 f := contDiff_bump_smul hU hu b hb
  have hG : SmoothMatrix 1 G := fun i j => contDiff_bump_smul hV (hg i j) d hd
  have hψ : ContDiff ℝ 2 ψ := contDiff_bump_smul hV hφ d hd
  have hfe : f =ᶠ[𝓝 p] u := b.eventuallyEq_one.mono fun q h => by simp [f,h]
  have hGe : G =ᶠ[𝓝 (u p)] g := d.eventuallyEq_one.mono fun q h => by simp [G,h]
  have hψe : ψ =ᶠ[𝓝 (u p)] φ := d.eventuallyEq_one.mono fun q h => by simp [ψ,h]
  have hGs (q : Four) : (G q)ᵀ = G q := by
    by_cases hq' : q ∈ V
    · simp only [G, Matrix.transpose_smul, hs q hq']
    · have hz : d q = 0 :=
        Function.notMem_support.mp fun h => hq' (hd (subset_closure h))
      simp [G,hz]
  have hfp : f p = u p := hfe.eq_of_nhds
  have hc : Tendsto f (𝓝 p) (𝓝 (u p)) := hfp ▸ hf.continuous.continuousAt
  have hGf : G ∘ f =ᶠ[𝓝 p] g ∘ u :=
    (hGe.comp_tendsto hc).trans (hfe.mono fun _ h => congrArg g h)
  have hψf : ψ ∘ f =ᶠ[𝓝 p] φ ∘ u :=
    (hψe.comp_tendsto hc).trans (hfe.mono fun _ h => congrArg φ h)
  have hJf := jacobian_eventuallyEq hfe
  have he : pullMetric f G =ᶠ[𝓝 p] pullMetric u g := by
    filter_upwards [hJf,hGf] with q hA hB
    change G (f q) = g (u q) at hB
    simp only [pullMetric,hA,hB]
  rw [← box_congr he hψf,
    box_pullback_at hf hG hψ hGs (hJf.eq_of_nhds ▸ hJ)
      (by rwa [hfp,hGe.eq_of_nhds]), hfp, box_congr hGe hψe]

theorem box_coordinate (g : Metric4) (p : Four) (a : Index) :
    box g (coordinate a) p = -contractedConnection g a p := by
  have h (i : Index) : d4 (coordinate a) i = fun _ => if a = i then 1 else 0 := by
    funext x
    rw [d4, (coordinate a).fderiv]
    simpa only [coordinate_apply, matrixOf_apply, ContinuousLinearMap.id_apply, Matrix.one_apply]
      using congrFun (congrFun matrixOf_id a) i
  have hz (i j : Index) : d4 (d4 (coordinate a) j) i p = 0 := by rw [h j]; simp [d4]
  simp only [box, hz]
  simp [h, mul_ite, contractedConnection]

theorem inverseJacobian_isUnit
    (C : OpenPartialHomeomorph Four Four) {p : Four} (hp : p ∈ C.target)
    (hF : DifferentiableAt ℝ C (C.symm p)) (hG : DifferentiableAt ℝ C.symm p) :
    IsUnit (jacobian C.symm p).det := by
  have he : (C ∘ C.symm) =ᶠ[𝓝 p] id := by
    filter_upwards [C.open_target.mem_nhds hp] with q hq
    exact C.right_inv hq
  have h := congrArg matrixOf he.fderiv_eq
  rw [fderiv_comp p hF hG, fderiv_id, matrixOf_comp, matrixOf_id] at h
  exact Matrix.isUnit_det_of_left_inverse h

/-- Coordinate wave solutions make the contracted connection of the
pulled metric vanish throughout the open chart. -/
theorem harmonic_of_coordinate_waves (C : OpenPartialHomeomorph Four Four)
    {g : Metric4} (hC : ∀ n : ℕ, ContDiffOn ℝ n C C.source ∧ ContDiffOn ℝ n C.symm C.target)
    (hg : ∀ i j, ContDiffOn ℝ 1 (fun q => g q i j) C.source)
    (hs : ∀ q ∈ C.source, (g q)ᵀ = g q) (hn : ∀ q ∈ C.source, IsUnit (g q).det)
    (hW : ∀ q ∈ C.source, ∀ a, box g (coordinate a ∘ C) q = 0)
    {p : Four} (hp : p ∈ C.target) (a : Index) :
    contractedConnection (pullMetric C.symm g) a p = 0 := by
  have hq := C.map_target hp
  have hF := ((hC 1).1.contDiffAt (C.open_source.mem_nhds hq)).differentiableAt one_ne_zero
  have hG := ((hC 1).2.contDiffAt (C.open_target.mem_nhds hp)).differentiableAt one_ne_zero
  have hJ := inverseJacobian_isUnit C hp hF hG
  have he : (coordinate a ∘ C) ∘ C.symm =ᶠ[𝓝 p] coordinate a := by
    filter_upwards [C.open_target.mem_nhds hp] with q hq'
    exact congrArg (coordinate a) (C.right_inv hq')
  have hb := box_pullback_on C.open_target C.open_source hp hq (hC 2).2 hg
    ((coordinate a).contDiff.comp_contDiffOn (hC 2).1) hs hJ (hn _ hq)
  rw [box_congr EventuallyEq.rfl he, box_coordinate, hW _ hq, neg_eq_zero] at hb
  exact hb

private theorem smooth_metric_extension {V : Set Four} (hV : IsOpen V)
    {g : Metric4} {q : Four} (hq : q ∈ V) (hg : ContDiffOn ℝ 2 g V)
    (hs : ∀ z ∈ V, (g z)ᵀ = g z) (hn : IsUnit (g q).det) :
    ∃ G : Metric4, ContDiff ℝ 2 G ∧ (∀ z, (G z)ᵀ = G z) ∧
      (∀ z, (G z).det ≠ 0) ∧ G =ᶠ[𝓝 q] g := by
  have hdet := (ADM.det_differentiable (g q)).continuousAt.eventually_ne hn.ne_zero
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hdet
  let W := V ∩ g ⁻¹' ball (g q) r
  have hW : IsOpen W := hg.continuousOn.isOpen_inter_preimage hV isOpen_ball
  have hqW : q ∈ W := ⟨hq, mem_ball_self hr⟩
  obtain ⟨b, hb⟩ := exists_bump_at hW hqW
  have hbV : tsupport b ⊆ V := hb.trans Set.inter_subset_left
  let G : Metric4 := fun z => g q + b z • (g z - g q)
  refine ⟨G, contDiff_const.add (contDiff_bump_smul hV (hg.sub contDiffOn_const) b hbV),
    ?_, ?_, b.eventuallyEq_one.mono (fun z hz => by simp [G, hz])⟩
  · intro z
    by_cases hz : z ∈ V
    · simp [G, transpose_add, transpose_sub, transpose_smul, hs q hq, hs z hz]
    · have he : b z = 0 := Function.notMem_support.mp fun h => hz (hbV (subset_closure h))
      simp [G, he, hs q hq]
  · intro z
    by_cases hz : z ∈ Function.support b
    · apply hball
      have hz' : g z ∈ ball (g q) r := (hb (subset_closure hz)).2
      rw [mem_ball, dist_eq_norm] at hz' ⊢
      rw [show G z - g q = b z • (g z - g q) by simp [G], norm_smul,
        Real.norm_eq_abs, abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans_lt hz'
    · simpa [G, Function.notMem_support.mp hz] using hn.ne_zero

private theorem gamma_eventuallyEq {g G : Metric4} {p : Four} (he : g =ᶠ[𝓝 p] G)
    (a : Index) : gamma g a =ᶠ[𝓝 p] gamma G a :=
  (he.eventuallyEq_nhds).mono fun _ h => gamma_congr h a

private theorem ricci_congr {g G : Metric4} {p : Four} (he : g =ᶠ[𝓝 p] G) :
    ricci g p = ricci G p := by
  have hc (a b : Index) : curvature (gamma g) a b p = curvature (gamma G) a b p := by
    unfold curvature
    rw [ADM.matrixD_congr_at (gamma_eventuallyEq he b) a,
      ADM.matrixD_congr_at (gamma_eventuallyEq he a) b, gamma_congr he a, gamma_congr he b]
  ext a b
  simp only [ricci, Matrix.of_apply, ← curvature_apply]
  exact Finset.sum_congr rfl fun k _ => congrArg (fun M : Tensor => M k a) (hc k b)

private theorem pullMetric_ricci_at {u : Four → Four} {g : Metric4} {p : Four}
    (hu : ContDiff ℝ 3 u) (hg : SmoothMatrix 2 g) (hs : ∀ q, (g q)ᵀ = g q)
    (hn : ∀ q, (g q).det ≠ 0) (hJ : IsUnit (jacobian u p).det) :
    ricci (pullMetric u g) p = (jacobian u p)ᵀ * ricci g (u p) * jacobian u p := by
  have hJ₂ : SmoothMatrix 2 (jacobian u) := jacobian_smooth (by simpa using hu)
  have hJ₂' : ContDiffAt ℝ 2 (jacobian u) p := ADM.contDiffAt_metric_iff.mpr
    fun i j => (hJ₂ i j).contDiffAt
  have hj : ∀ᶠ q in 𝓝 p, IsUnit (jacobian u q).det :=
    ((hJ₂.det.continuous.continuousAt).eventually_ne hJ.ne_zero).mono
      fun _ h => isUnit_iff_ne_zero.mpr h
  have hu₂ : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hp : SmoothMatrix 2 (pullMetric u g) := pullMetric_smooth (by simpa using hu) hg
  have hp' : ContDiffAt ℝ 2 (pullMetric u g) p := ADM.contDiffAt_metric_iff.mpr
    fun i j => (hp i j).contDiffAt
  have he (a : Index) : (fun q => jacobian u q * gamma (pullMetric u g) a q) =ᶠ[𝓝 p]
      fun q => matrixD (jacobian u) a q + pullGamma u g a q * jacobian u q :=
    hj.mono fun q hq => pullMetric_connection hu₂ (hg.of_le (by decide)) hs a q hq
      (isUnit_iff_ne_zero.mpr (hn (u q)))
  have hb (a : Index) : ContDiffAt ℝ 1 (pullGamma u g a) p :=
    ADM.contDiffAt_metric_iff.mpr fun i j => (pullGamma_smooth (by simpa using hu₂) hg hn a i j).contDiffAt
  have hf (a : Index) : ContDiffAt ℝ 1 (gamma (pullMetric u g) a) p :=
    ADM.connection_smooth_at hp' (pullMetric_isUnit hJ (isUnit_iff_ne_zero.mpr (hn (u p)))) a
  apply pullMetric_ricci_of_curvature u g p hJ
  intro i j
  rw [ADM.curvature_of_local_connection_change hJ₂' hb hf he, pullGamma_curvature hu₂ hg hn]

/-- Ricci covariance under a local coordinate change, with only the
metric germ and the invertible Jacobian at the point required. -/
theorem ricci_pullback_on {U V : Set Four} (hU : IsOpen U) (hV : IsOpen V)
    {u : Four → Four} {g : Metric4} {p : Four} (hp : p ∈ U) (hq : u p ∈ V)
    (hu : ContDiffOn ℝ 3 u U) (hg : ContDiffOn ℝ 2 g V)
    (hs : ∀ z ∈ V, (g z)ᵀ = g z)
    (hJ : IsUnit (jacobian u p).det) (hn : IsUnit (g (u p)).det) :
    ricci (pullMetric u g) p = (jacobian u p)ᵀ * ricci g (u p) * jacobian u p := by
  obtain ⟨b, hb⟩ := exists_bump_at hU hp
  obtain ⟨G, hG, hGs, hGn, hGe⟩ := smooth_metric_extension hV hq hg hs hn
  let f : Four → Four := fun z => b z • u z
  have hf : ContDiff ℝ 3 f := contDiff_bump_smul hU hu b hb
  have hfe : f =ᶠ[𝓝 p] u := b.eventuallyEq_one.mono fun z hz => by simp [f, hz]
  have hfp := hfe.eq_of_nhds
  have hc : Tendsto f (𝓝 p) (𝓝 (u p)) := hfp ▸ hf.continuous.continuousAt
  have hGf : G ∘ f =ᶠ[𝓝 p] g ∘ u :=
    (hGe.comp_tendsto hc).trans (hfe.mono fun _ hx => congrArg g hx)
  have hJf := jacobian_eventuallyEq hfe
  have he : pullMetric f G =ᶠ[𝓝 p] pullMetric u g := by
    filter_upwards [hJf, hGf] with z hA hB
    change G (f z) = g (u z) at hB
    simp only [pullMetric, hA, hB]
  rw [← ricci_congr he, pullMetric_ricci_at hf (SmoothMatrix.of_contDiff hG) hGs hGn
    (hJf.eq_of_nhds ▸ hJ), hJf.eq_of_nhds, hfp, ricci_congr hGe]

private theorem scalarDyad_pullback {u : Four → Four} {φ : Function4} {p : Four}
    (hu : DifferentiableAt ℝ u p) (hφ : DifferentiableAt ℝ φ (u p)) :
    ADM.scalarDyad (φ ∘ u) p =
      (jacobian u p)ᵀ * ADM.scalarDyad φ (u p) * jacobian u p := by
  ext i j
  simp only [ADM.scalarDyad, Matrix.of_apply, d4_chain hφ hu, pullTensor_entry,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The Einstein–scalar field equations transfer to every regular
coordinate patch, with the actual metric and matter pullbacks. -/
theorem fieldEq_pullback_on {c : Constants} {U V : Set Four} (hU : IsOpen U)
    (hV : IsOpen V) {u : Four → Four} {g : Metric4} {φ : Function4} {p : Four}
    (hp : p ∈ U) (hq : u p ∈ V) (hu : ContDiffOn ℝ 3 u U) (hg : ContDiffOn ℝ 2 g V)
    (hφ : ContDiffOn ℝ 2 φ V) (hs : ∀ z ∈ V, (g z)ᵀ = g z)
    (hJ : IsUnit (jacobian u p).det) (hn : IsUnit (g (u p)).det)
    (he : fieldEq c g φ (u p) = 0) : fieldEq c (pullMetric u g) (φ ∘ u) p = 0 := by
  obtain ⟨hR,hB⟩ := ricci_eq_scalarDyad_of_fieldEq hn (hs _ hq) he
  have hu' := (hu.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
  have hφ' := (hφ.contDiffAt (hV.mem_nhds hq)).differentiableAt (by norm_num)
  apply ADM.fieldEq_of_ricciResidual
  · rw [ADM.ricciResidual, ricci_pullback_on hU hV hp hq hu hg hs hJ hn, hR,
      scalarDyad_pullback hu' hφ', Matrix.mul_smul, Matrix.smul_mul, sub_self]
  · have hentries (i j : Index) : ContDiffOn ℝ 1 (fun z => g z i j) V := by
      intro z hz
      have h := (hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt (hV.mem_nhds hz)
      exact ((ADM.contDiffAt_metric_iff.mp h) i j).contDiffWithinAt
    rw [box_pullback_on hU hV hp hq (hu.of_le (by norm_num)) hentries hφ hs hJ hn, hB]

end QG.Scalar.Geometry
