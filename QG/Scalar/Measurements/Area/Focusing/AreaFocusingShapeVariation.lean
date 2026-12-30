import QG.Scalar.Measurements.Area.Focusing.AreaFocusingJacobiScreen
import QG.Geometry.Constraints.MatrixVariation
import QG.Scalar.Geometry.Dirichlet.Agreement
import QG.Scalar.Geometry.Spacetime.ADMAlgebra
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingDensity
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedTaylor

/-! The physical shape variation lies in the tangent trace-free symmetric fiber. -/

noncomputable section
open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private rayScreen_tangent from QG.Scalar.Measurements.Area.Focusing.AreaFocusingJacobiScreen
open private divided_screen_det from QG.Scalar.Measurements.Area.Focusing.AreaFocusingDividedGeometry
open private project_mul_self project_transpose from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private weakBundle_round_shape_zero from QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedTaylor
open QG.Geometry (MatVariation)
open QG.Scalar.Geometry (xNorm_smul x_smul)

private theorem metricPair_comm_of_symmetric {m : Tensor} (hm : m.IsSymm) (v w : Four) :
    metricPair m v w = metricPair m w v := by
  unfold metricPair
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [hm.apply j i]
    ring

private theorem signedRay_metric_symmetric {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) {y : Amp} (hy : SmoothEnergy y)
    {V : ℝ → Four} (hV : ContinuousAt V 0) :
    ∀ᶠ a in 𝓝 (0 : ℝ), (metricPath c e.lift (e.flow (a • y)) (V a)).IsSymm := by
  let M := |(V 0).1| + 1
  let δ := min e.small (e.time / (2*M))
  have hM : 0 < M := by dsimp [M]; positivity
  have hd : 0 < δ := lt_min e.positive.2.1 (div_pos e.positive.2.2.1 (by positivity))
  have hδ : δ ∈ Ioc 0 e.small := ⟨hd,min_le_left _ _⟩
  have hLong : M < e.time / δ := by
    have hDa : δ * (2*M) ≤ e.time := (le_div_iff₀ (by positivity : 0 < 2*M)).mp (min_le_right _ _)
    exact (lt_div_iff₀ hd).mpr (by nlinarith [mul_pos hd hM])
  have hTime : ∀ᶠ a in 𝓝 (0 : ℝ), |(V a).1| < e.time / δ :=
    hV.fst.abs.eventually_lt continuousAt_const (by dsimp [M] at hLong; linarith)
  have hSize : ∀ᶠ a in 𝓝 (0 : ℝ), |a| * xNorm 6 y < δ :=
    (continuousAt_id.abs.mul continuousAt_const).eventually_lt continuousAt_const (by simpa using hd)
  filter_upwards [hTime,hSize] with a ha hSize
  have hy' : SmoothEnergy (a • y) := fun m => x_smul a (hy m)
  have hSmall : xNorm 6 (a • y) ≤ δ := by rw [xNorm_smul a (hy 6)]; exact hSize.le
  obtain ⟨hFlow,_,_⟩ := e.evolution (a • y) δ hy' hSmall hδ
  obtain ⟨hball,hreg,_⟩ := hFlow.2 (V a).1 (Ioo_subset_Icc_self (abs_lt.mp ha))
  have hsp := ((e.constrained _ hball hreg).1.margins (V a).2).1
  exact QG.Scalar.Geometry.ADM.assemble_symm _ _ _ (Matrix.isHermitian_iff_isSymm.mp hsp.1)

private theorem shape_at_positive_radius {g : Metric4} {U : Rays} (n : Angle) {t : ℝ}
    (hm : (g (U n.val t)).IsSymm) (hR : 0 < radiusSq g U t n.val) :
    (shape g U n.val t).IsSymm ∧
      Project n.val * shape g U n.val t = shape g U n.val t + Project n.val - 1 ∧
      (shape g U n.val t).det = 1 := by
  let P := Project n.val
  let S := screenMetric g U t n.val
  let d := radiusSq g U t n.val
  have hn := mem_sphere_zero_iff_norm.mp n.property
  have hPS : P * S = S := rayScreen_tangent g U n.val hn t
  have hPP : P * P = P := project_mul_self n.val hn
  have hPT : Pᵀ = P := project_transpose n.val hn
  have hST : Sᵀ = S := by
    ext i j
    simp only [Matrix.transpose_apply, S, screenMetric, Matrix.of_apply]
    exact metricPair_comm_of_symmetric hm _ _
  have hPos : 0 < (S + 1 - P).det := Real.sqrt_pos.mp hR
  have hd : 0 < d := hR
  have hd2 : (S + 1 - P).det = d^2 := (Real.sq_sqrt hPos.le).symm
  have hRoot := divided_screen_det n (Real.sqrt_pos.mpr (inv_pos.mpr hd)) hPS
  have hScaleSq : (Real.sqrt d⁻¹)^2 = d⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hd.le)
  have hScaleFourth : (Real.sqrt d⁻¹)^4 = (d⁻¹)^2 := by rw [show (4 : ℕ) = 2*2 by decide, pow_mul, hScaleSq]
  change (d⁻¹ • S + 1 - P).IsSymm ∧
    P * (d⁻¹ • S + 1 - P) = (d⁻¹ • S + 1 - P) + P - 1 ∧
    (d⁻¹ • S + 1 - P).det = 1
  refine ⟨?_,?_,?_⟩
  · change (d⁻¹ • S + 1 - P)ᵀ = d⁻¹ • S + 1 - P
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one,
      Matrix.transpose_smul, hST, hPT]
  · simp only [mul_sub,mul_add,mul_one,Matrix.mul_smul,hPS,hPP]
    abel
  · change (((Real.sqrt d⁻¹)^2 : ℝ) • S + 1 - P).det =
      (Real.sqrt d⁻¹)^4 * (S + 1 - P).det at hRoot
    rw [hScaleSq,hScaleFourth,hd2] at hRoot
    rw [hRoot, ← mul_pow, inv_mul_cancel₀ hd.ne', one_pow]

private theorem shapeVariation_of_path (n : Angle) {C : ℝ → Mat3}
    (hZero : C 0 = 1) (hC : DifferentiableAt ℝ C 0)
    (hNear : ∀ᶠ a in 𝓝 (0 : ℝ), (C a).IsSymm ∧
      Project n.val * C a = C a + Project n.val - 1 ∧ (C a).det = 1) :
    let A := deriv C 0
    A.IsSymm ∧ Project n.val * A = A ∧ A * Project n.val = A ∧ A.trace = 0 ∧
      TTproject n.val A = A ∧ (A*A).trace = dot3 A A := by
  intro A
  let P := Project n.val
  let e : Mat3 ≃L[ℝ] (Axis → Axis → ℝ) := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  let entry (i j : Axis) : Mat3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)
  have hV : MatVariation C A := fun i j => (entry i j).hasFDerivAt.comp_hasDerivAt 0 hC.hasDerivAt
  have hSym : A.IsSymm := by
    ext i j
    have hEq : (fun v => C v i j) =ᶠ[𝓝 (0 : ℝ)] fun v => C v j i :=
      hNear.mono fun v hv => hv.1.apply j i
    exact ((hV j i).congr_of_eventuallyEq hEq).unique (hV i j)
  have hPA : P * A = A := by
    ext i j
    have hEq : (fun v => (C v i j + P i j) - (1 : Mat3) i j) =ᶠ[𝓝 (0 : ℝ)]
        fun v => (P * C v) i j := by
      filter_upwards [hNear] with v hv
      exact (congrArg (fun m : Mat3 => m i j) hv.2.1).symm
    have hLeft : HasDerivAt (fun v => (P * C v) i j) ((P * A) i j) 0 := by
      simpa only [zero_mul,zero_add] using (MatVariation.mul (MatVariation.const P) hV) i j
    exact (hLeft.congr_of_eventuallyEq hEq).unique (((hV i j).add_const _).sub_const _)
  have hAP : A * P = A := by
    have h := congrArg Matrix.transpose hPA
    simpa only [Matrix.transpose_mul,hSym.eq,project_transpose n.val
      (mem_sphere_zero_iff_norm.mp n.property), P] using h
  have hTrace : A.trace = 0 := by
    have hD : HasDerivAt (fun v => (C v).det) A.trace 0 := by
      have hOne : 0 < (C 0).det := by rw [hZero,Matrix.det_one]; exact zero_lt_one
      simpa only [hZero,Matrix.det_one,inv_one,mul_one] using hV.det hOne
    have hEq : (fun _ : ℝ => (1 : ℝ)) =ᶠ[𝓝 (0 : ℝ)] fun v => (C v).det :=
      hNear.mono fun v hv => hv.2.2.symm
    exact (hD.congr_of_eventuallyEq hEq).unique (hasDerivAt_const _ _)
  refine ⟨hSym,hPA,hAP,hTrace,?_,?_⟩
  · simp [TTproject, show Project n.val * A = A from hPA,
      show A * Project n.val = A from hAP,hTrace]
  · rw [QG.Scalar.Barriers.dot3_eq_trace,hSym.eq]

set_option maxHeartbeats 600000 in
/-- At every positive radius through the original affine stop, the actual
signed shape derivative is fixed by the same tensor projection used to read
the canonical polar and odd harmonics. The round-screen density uses its
Frobenius square. -/
theorem weakBundle_shapeVariation_transverse_traceFree {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} {Y : Profile}
    {f : Amp} {U : ℝ → Rays} (hBundle : QG.Canonical.Null.WeakBundle e H I Y f U)
    (hf : SmoothEnergy (toEnergy c f)) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    {O : Set ((ℝ × Space3) × ℝ)} (hO : IsOpen O)
    (hBox : ∀ a ∈ Icc (-ε) ε, ∀ n : Angle, ∀ t ∈ Icc 0 (I.B+η), ((a,n.val),t) ∈ O)
    (hRays : ContDiffOn ℝ 5 (fun p : (ℝ × Space3) × ℝ => U p.1.1 p.1.2 p.2) O)
    (hMetric : ∀ i j, ContDiffOn ℝ 3 (fun p : (ℝ × Space3) × ℝ =>
      metricPath c e.lift (e.flow (p.1.1 • toEnergy c f)) (U p.1.1 p.1.2 p.2) i j) O)
    (n : Angle) (t : ℝ) (ht : t ∈ Ioc 0 I.B) :
    let g := fun a : ℝ => metricPath c e.lift (e.flow (a • toEnergy c f))
    let A := deriv (fun a => shape (g a) (U a) n.val t) 0
    A.IsSymm ∧ Project n.val * A = A ∧ A * Project n.val = A ∧ A.trace = 0 ∧
      TTproject n.val A = A ∧ (A*A).trace = dot3 A A := by
  intro g A
  let C : ℝ → Mat3 := fun a => shape (g a) (U a) n.val t
  have hb : 0 < I.B := by unfold Band.B; linarith [I.inside.1,I.inside.2]
  have ht' : t ∈ Ioo 0 (I.B+η) := ⟨ht.1,by linarith [ht.2]⟩
  have hZero : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith,hε.le⟩
  have hn := mem_sphere_zero_iff_norm.mp n.property
  obtain ⟨⟨ρ,hρ,_,T,hT,hMatch⟩,_,_,_⟩ :=
    weakBundle_focusing_of_regular_rays hBundle hε hη hO hBox hRays hMetric
  have hZeroρ : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith,hρ⟩
  have hSlice : ContDiffAt ℝ 3 (fun a : ℝ => (a,n.val,t)) 0 :=
    contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const)
  have hCT : ContDiffAt ℝ 3 (fun a : ℝ => T (a,n.val,t)) 0 :=
    (hT (0,n.val,t) ⟨Ioo_subset_Icc_self hZeroρ,n.property,Ioc_subset_Icc_self ht⟩).comp 0 hSlice
  have hCD : DifferentiableAt ℝ C 0 := by
    apply (hCT.differentiableAt (by norm_num)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hZeroρ] with a ha
    exact (hMatch a ha n t ht').symm
  have hRaysAt : ContDiffAt ℝ 5 (fun p : (ℝ × Space3) × ℝ => U p.1.1 p.1.2 p.2) ((0,n.val),t) :=
    hRays.contDiffAt (hO.mem_nhds (hBox 0 hZero n t (Ioo_subset_Icc_self ht')))
  have hTimeSlice : ContinuousAt (fun a : ℝ => ((a,n.val),t)) 0 :=
    (continuousAt_id.prodMk continuousAt_const).prodMk continuousAt_const
  have hTime : ContinuousAt (fun a => U a n.val t) 0 :=
    hRaysAt.continuousAt.comp (f := fun a : ℝ => ((a,n.val),t)) hTimeSlice
  have hSym := signedRay_metric_symmetric e hf hTime
  have hPositive : ∀ᶠ a in 𝓝 (0 : ℝ), 0 < radiusSq (g a) (U a) t n.val := by
    filter_upwards [(hBundle.2.2 I.B hb).1] with a ha
    obtain ⟨_,_,_,_,hCone⟩ := ha.2
    exact ((hCone n.val hn).2.2.2 t ht).1
  have hNear : ∀ᶠ a in 𝓝 (0 : ℝ), (C a).IsSymm ∧
      Project n.val * C a = C a + Project n.val - 1 ∧ (C a).det = 1 := by
    filter_upwards [hSym,hPositive] with a ha hr
    exact shape_at_positive_radius n ha hr
  exact shapeVariation_of_path n (weakBundle_round_shape_zero hBundle n ht.1) hCD hNear

end QG.Scalar.Laboratory
