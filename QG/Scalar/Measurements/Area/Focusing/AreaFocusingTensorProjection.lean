import QG.Scalar.Measurements.Area.Focusing.AreaFocusingHilbertParseval
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! The symmetric transverse trace-free projection on the original tensor L² space. -/

noncomputable section
open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers
open scoped ContDiff InnerProductSpace Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private TensorEntries matrixEntries matrixEntries_inner tensorField
  from QG.Scalar.Measurements.Area.Focusing.AreaFocusingHilbertParseval
open private extendedProject from QG.Scalar.Measurements.Area.Focusing.AreaFocusingDividedGeometry
open private project_as_rank_one from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra

local instance focusingProjectionSolidFinite : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

local instance focusingProjectionCompactAngle : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

/-- Read Euclidean tensor entries as a matrix on the original Cartesian axes. -/
def focusingTensorMatrix (u : TensorEntries) : Mat3 := Matrix.of fun i j => u (i,j)

@[simp] private theorem matrixEntries_focusingTensorMatrix (u : TensorEntries) :
    matrixEntries (focusingTensorMatrix u) = u := by
  ext k
  rfl

@[simp] private theorem focusingTensorMatrix_matrixEntries (A : Mat3) :
    focusingTensorMatrix (matrixEntries A) = A := by
  ext i j
  rfl

private def symmetrizeMatrix (A : Mat3) : Mat3 := (2 : ℝ)⁻¹ • (A + Aᵀ)

private theorem symmetrizeMatrix_symm (A : Mat3) : (symmetrizeMatrix A).IsSymm := by
  change ((2 : ℝ)⁻¹ • (A + Aᵀ))ᵀ = (2 : ℝ)⁻¹ • (A + Aᵀ)
  rw [Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_transpose,add_comm]

private theorem symmetrizeMatrix_eq {A : Mat3} (hA : A.IsSymm) : symmetrizeMatrix A = A := by
  rw [symmetrizeMatrix,hA.eq,← two_smul ℝ A,smul_smul,inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),one_smul]

private def projectTensorMatrix (P A : Mat3) : Mat3 :=
  P * symmetrizeMatrix A * P - ((P * symmetrizeMatrix A).trace / 2) • P

/-- Apply the original pointwise tensor projection to the symmetric part of
the ambient entries. On a symmetric input the original formula applies directly. -/
def focusingTensorProjectPoint (n : Angle) (u : TensorEntries) : TensorEntries :=
  matrixEntries (TTproject n.val (symmetrizeMatrix (focusingTensorMatrix u)))

private theorem focusingTensorProjectPoint_fiber (n : Angle) (u : TensorEntries) :
    FocusingTensorFiber n (focusingTensorMatrix (focusingTensorProjectPoint n u)) := by
  rw [focusingTensorProjectPoint,focusingTensorMatrix_matrixEntries]
  have hn := mem_sphere_zero_iff_norm.mp n.property
  exact ⟨ttproject_transpose _ hn _ (symmetrizeMatrix_symm _).eq,
    project_mul_ttproject _ hn _,ttproject_mul_project _ hn _,ttproject_trace _ hn _⟩

/-- On symmetric input the projection uses exactly `TTproject`. -/
theorem focusingTensorProjectPoint_of_symm (n : Angle) {u : TensorEntries}
    (hu : (focusingTensorMatrix u).IsSymm) :
    focusingTensorProjectPoint n u = matrixEntries (TTproject n.val (focusingTensorMatrix u)) := by
  rw [focusingTensorProjectPoint,symmetrizeMatrix_eq hu]

private theorem focusingTensorProjectPoint_fix (n : Angle) {u : TensorEntries}
    (hu : FocusingTensorFiber n (focusingTensorMatrix u)) : focusingTensorProjectPoint n u = u := by
  rw [focusingTensorProjectPoint_of_symm n hu.1]
  simp [TTproject,hu.2.1,hu.2.2.1,hu.2.2.2]

private def smoothTensorProjection (p : Space3 × TensorEntries) : TensorEntries :=
  matrixEntries (projectTensorMatrix (extendedProject p.1) (focusingTensorMatrix p.2))

private theorem smoothTensorProjection_smooth : ContDiff ℝ ∞ smoothTensorProjection := by
  apply (contDiff_piLp 2).2
  intro ij
  have hCoord (i : Axis) : ContDiff ℝ ∞ (fun p : Space3 × TensorEntries => p.1 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst
  have hP (i j : Axis) : ContDiff ℝ ∞ (fun p : Space3 × TensorEntries => extendedProject p.1 i j) := by
    simp only [extendedProject, Matrix.sub_apply, vecMulVec_apply]
    exact contDiff_const.sub ((hCoord i).mul (hCoord j))
  have hSym (i j : Axis) : ContDiff ℝ ∞
      (fun p : Space3 × TensorEntries => symmetrizeMatrix (focusingTensorMatrix p.2) i j) := by
    simp only [symmetrizeMatrix,focusingTensorMatrix,Matrix.smul_apply,Matrix.add_apply,
      Matrix.transpose_apply,Matrix.of_apply,smul_eq_mul]
    exact contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (i,j)).contDiff.comp contDiff_snd).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (j,i)).contDiff.comp contDiff_snd))
  change ContDiff ℝ ∞ (fun p : Space3 × TensorEntries => projectTensorMatrix (extendedProject p.1)
    (focusingTensorMatrix p.2) ij.1 ij.2)
  simp only [projectTensorMatrix,Matrix.sub_apply,Matrix.smul_apply,Matrix.mul_apply,Matrix.trace,
    Matrix.diag_apply,smul_eq_mul]
  fun_prop

private theorem smoothTensorProjection_match (n : Angle) (u : TensorEntries) :
    smoothTensorProjection (n.val,u) = focusingTensorProjectPoint n u := by
  have hn := mem_sphere_zero_iff_norm.mp n.property
  have hP : extendedProject n.val = Project n.val := (project_as_rank_one n.val hn).symm
  rw [smoothTensorProjection,hP]
  rfl

private theorem focusingTensorProjectPoint_continuous :
    Continuous (fun p : Angle × TensorEntries => focusingTensorProjectPoint p.1 p.2) := by
  simp_rw [← smoothTensorProjection_match]
  exact smoothTensorProjection_smooth.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

private theorem symmetrizeMatrix_dot3 (A B : Mat3) (hB : B.IsSymm) :
    dot3 (symmetrizeMatrix A) B = dot3 A B := by
  have hTrans : dot3 Aᵀ B = dot3 A B := by
    rw [dot3_eq_trace,dot3_eq_trace,Matrix.transpose_transpose]
    calc
      (A * B).trace = ((A * B)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Aᵀ * B).trace := by rw [Matrix.transpose_mul,hB.eq,Matrix.trace_mul_comm]
  rw [symmetrizeMatrix,QG.Geometry.dot3_scale,QG.Geometry.dot3_add_left,hTrans]
  ring

private theorem focusingTensorProjectPoint_inner (n : Angle) (u v : TensorEntries)
    (hv : FocusingTensorFiber n (focusingTensorMatrix v)) :
    ⟪focusingTensorProjectPoint n u,v⟫_ℝ = ⟪u,v⟫_ℝ := by
  let A := focusingTensorMatrix u
  let B := focusingTensorMatrix v
  let S := symmetrizeMatrix A
  let P := Project n.val
  have hPS : (TTproject n.val S)ᵀ = TTproject n.val S :=
    (focusingTensorProjectPoint_fiber n u).1.eq
  have hS : Sᵀ = S := (symmetrizeMatrix_symm A).eq
  have hLeft : P * B = B := hv.2.1
  have hRight : B * P = B := hv.2.2.1
  have hTrace : B.trace = 0 := hv.2.2.2
  have hProj : dot3 (TTproject n.val S) B = dot3 S B := by
    rw [dot3_eq_trace,hPS,dot3_eq_trace,hS]
    change ((P * S * P - ((P * S).trace / 2) • P) * B).trace = (S * B).trace
    rw [sub_mul,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_smul,hLeft,hTrace,smul_zero,sub_zero]
    rw [Matrix.mul_assoc (P * S),hLeft,Matrix.mul_assoc,Matrix.trace_mul_comm P,Matrix.mul_assoc,hRight]
  calc
    ⟪focusingTensorProjectPoint n u,v⟫_ℝ =
        ⟪matrixEntries (TTproject n.val S),matrixEntries B⟫_ℝ := by
          rw [focusingTensorProjectPoint,matrixEntries_focusingTensorMatrix]
    _ = dot3 S B := (matrixEntries_inner _ _).trans hProj
    _ = dot3 A B := symmetrizeMatrix_dot3 A B hv.1
    _ = ⟪u,v⟫_ℝ := by rw [← matrixEntries_inner]; simp [A,B]

private theorem focusingTensorProjectPoint_norm_le (n : Angle) (u : TensorEntries) :
    ‖focusingTensorProjectPoint n u‖ ≤ ‖u‖ := by
  let v := focusingTensorProjectPoint n u
  have hInner : ‖v‖ * ‖v‖ = ⟪u,v⟫_ℝ := by
    rw [← pow_two,← real_inner_self_eq_norm_sq]
    exact focusingTensorProjectPoint_inner n u v (focusingTensorProjectPoint_fiber n u)
  by_cases hz : ‖v‖ = 0
  · exact hz ▸ norm_nonneg u
  · have h := real_inner_le_norm u v
    rw [← hInner] at h
    exact le_of_mul_le_mul_right h (lt_of_le_of_ne (norm_nonneg v) (Ne.symm hz))

private theorem focusingTensorProjectPoint_add (n : Angle) (u v : TensorEntries) :
    focusingTensorProjectPoint n (u + v) = focusingTensorProjectPoint n u + focusingTensorProjectPoint n v := by
  have he : focusingTensorMatrix (u + v) = focusingTensorMatrix u + focusingTensorMatrix v := by ext i j; rfl
  have hSym (A B : Mat3) : symmetrizeMatrix (A+B) = symmetrizeMatrix A + symmetrizeMatrix B := by
    simp only [symmetrizeMatrix,transpose_add]
    rw [show A + B + (Aᵀ + Bᵀ) = (A + Aᵀ) + (B + Bᵀ) by abel,smul_add]
  have h (A B : Mat3) : TTproject n.val (symmetrizeMatrix (A+B)) =
      TTproject n.val (symmetrizeMatrix A) + TTproject n.val (symmetrizeMatrix B) := by
    simp only [hSym,TTproject,mul_add,add_mul,trace_add,add_div,add_smul]
    abel
  rw [focusingTensorProjectPoint,he,h]
  ext k
  rfl

private theorem focusingTensorProjectPoint_smul (n : Angle) (r : ℝ) (u : TensorEntries) :
    focusingTensorProjectPoint n (r • u) = r • focusingTensorProjectPoint n u := by
  have he : focusingTensorMatrix (r • u) = r • focusingTensorMatrix u := by ext i j; rfl
  have hSym (A : Mat3) : symmetrizeMatrix (r • A) = r • symmetrizeMatrix A := by
    simp only [symmetrizeMatrix,transpose_smul,← smul_add]
    exact smul_comm _ _ _
  have h (A : Mat3) : TTproject n.val (symmetrizeMatrix (r • A)) =
      r • TTproject n.val (symmetrizeMatrix A) := by
    rw [hSym]
    let P := Project n.val
    let S := symmetrizeMatrix A
    change P * (r • S) * P - ((P * (r • S)).trace / 2) • P =
      r • (P * S * P - ((P * S).trace / 2) • P)
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,smul_sub,smul_smul]
    congr 1
    rw [smul_eq_mul,mul_div_assoc]
  rw [focusingTensorProjectPoint,he,h]
  ext k
  rfl

set_option maxHeartbeats 1000000 in
private theorem focusingTensorProjectPoint_memLp (z : Lp TensorEntries 2 solid) :
    MemLp (fun n => focusingTensorProjectPoint n (z n)) 2 solid := by
  refine (Lp.memLp z).of_le ?_ (Eventually.of_forall fun n => focusingTensorProjectPoint_norm_le n (z n))
  have hPair : AEStronglyMeasurable (fun n : Angle => (n,z n)) solid :=
    aestronglyMeasurable_id.prodMk (Lp.aestronglyMeasurable z)
  change AEStronglyMeasurable ((fun p : Angle × TensorEntries =>
    focusingTensorProjectPoint p.1 p.2) ∘ (fun n : Angle => (n,z n))) solid
  exact focusingTensorProjectPoint_continuous.comp_aestronglyMeasurable hPair

private def focusingTensorProjectLpFun (z : Lp TensorEntries 2 solid) : Lp TensorEntries 2 solid :=
  (focusingTensorProjectPoint_memLp z).toLp _

private theorem focusingTensorProjectLpFun_ae (z : Lp TensorEntries 2 solid) :
    focusingTensorProjectLpFun z =ᵐ[solid] fun n => focusingTensorProjectPoint n (z n) :=
  (focusingTensorProjectPoint_memLp z).coeFn_toLp

private def focusingTensorProjectLinear : Lp TensorEntries 2 solid →ₗ[ℝ] Lp TensorEntries 2 solid where
  toFun := focusingTensorProjectLpFun
  map_add' x y := by
    apply Lp.ext
    filter_upwards [focusingTensorProjectLpFun_ae (x+y),focusingTensorProjectLpFun_ae x,
      focusingTensorProjectLpFun_ae y,Lp.coeFn_add x y,
      Lp.coeFn_add (focusingTensorProjectLpFun x) (focusingTensorProjectLpFun y)] with n ha hx hy hxy hb
    simp only [Pi.add_apply] at hxy hb
    rw [ha,hb,hxy,hx,hy,focusingTensorProjectPoint_add]
  map_smul' r x := by
    apply Lp.ext
    filter_upwards [focusingTensorProjectLpFun_ae (r • x),focusingTensorProjectLpFun_ae x,
      Lp.coeFn_smul r x,Lp.coeFn_smul r (focusingTensorProjectLpFun x)] with n ha hx hc hb
    simp only [Pi.smul_apply] at hc hb
    rw [RingHom.id_apply,ha,hb,hc,hx,focusingTensorProjectPoint_smul]

/-- The contractive projection on the original solid-angle tensor L². -/
def focusingTensorProjectLp : Lp TensorEntries 2 solid →L[ℝ] Lp TensorEntries 2 solid :=
  focusingTensorProjectLinear.mkContinuous 1 (fun z => by
    simp only [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [focusingTensorProjectLpFun_ae z] with n hn
    exact hn ▸ focusingTensorProjectPoint_norm_le n (z n))

theorem focusingTensorProjectLp_ae (z : Lp TensorEntries 2 solid) :
    focusingTensorProjectLp z =ᵐ[solid] fun n => focusingTensorProjectPoint n (z n) :=
  focusingTensorProjectLpFun_ae z

theorem focusingTensorProjectLp_norm_le : ‖focusingTensorProjectLp‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem focusingTensorProjectLp_ae_symm (z : Lp TensorEntries 2 solid)
    (hz : ∀ᵐ n ∂solid, (focusingTensorMatrix (z n)).IsSymm) :
    focusingTensorProjectLp z =ᵐ[solid] fun n => matrixEntries (TTproject n.val (focusingTensorMatrix (z n))) := by
  filter_upwards [focusingTensorProjectLp_ae z,hz] with n hn hs
  rw [hn,focusingTensorProjectPoint_of_symm n hs]

set_option maxHeartbeats 1000000 in
private def projectedTensorMap (z : C(Angle,TensorEntries)) : C(Angle,TensorEntries) :=
  ⟨fun n => focusingTensorProjectPoint n (z n), by
    have hPair : Continuous (fun n : Angle => (n,z n)) := continuous_id.prodMk z.continuous
    change Continuous ((fun p : Angle × TensorEntries =>
      focusingTensorProjectPoint p.1 p.2) ∘ (fun n : Angle => (n,z n)))
    exact focusingTensorProjectPoint_continuous.comp hPair⟩

private theorem focusingTensorProjectLp_toLp (z : C(Angle,TensorEntries)) :
    focusingTensorProjectLp (ContinuousMap.toLp 2 solid ℝ z) =
      ContinuousMap.toLp 2 solid ℝ (projectedTensorMap z) := by
  apply Lp.ext
  filter_upwards [focusingTensorProjectLp_ae (ContinuousMap.toLp 2 solid ℝ z),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) solid z,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) solid (projectedTensorMap z)] with n hP hz hZ
  rw [hP,hz,hZ]
  rfl

private theorem projectedTensorMap_eq (A : Angle → Mat3)
    (hA : ∀ i j, Continuous (fun n => A n i j)) (hF : ∀ n, FocusingTensorFiber n (A n)) :
    projectedTensorMap (tensorField A hA) = tensorField A hA := by
  apply ContinuousMap.ext
  intro n
  apply focusingTensorProjectPoint_fix
  exact (focusingTensorMatrix_matrixEntries (A n)).symm ▸ hF n

private theorem projectedTensorMap_mem (z : C(Angle,TensorEntries)) :
    ContinuousMap.toLp 2 solid ℝ (projectedTensorMap z) ∈ focusingTensorSubspace := by
  let A (n : Angle) := focusingTensorMatrix (projectedTensorMap z n)
  have hA (i j : Axis) : Continuous (fun n => A n i j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (i,j)).continuous.comp (projectedTensorMap z).continuous
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨A,hA,?_,?_⟩)
  · exact fun n => focusingTensorProjectPoint_fiber n (z n)
  · congr 1

/-- The pointwise projection takes every ambient L² field into the existing
closed symmetric tangent trace-free subspace. -/
theorem focusingTensorProjectLp_mem (z : Lp TensorEntries 2 solid) :
    focusingTensorProjectLp z ∈ focusingTensorSubspace := by
  have hDense := ContinuousMap.toLp_denseRange TensorEntries solid ℝ (p := 2) ENNReal.ofNat_ne_top
  refine hDense.induction_on z ?_ ?_
  · exact (Submodule.isClosed_topologicalClosure _).preimage focusingTensorProjectLp.continuous
  · intro f
    rw [focusingTensorProjectLp_toLp]
    exact projectedTensorMap_mem f

/-- The projection fixes the existing closed tensor subspace. -/
theorem focusingTensorProjectLp_fix {z : Lp TensorEntries 2 solid}
    (hz : z ∈ focusingTensorSubspace) : focusingTensorProjectLp z = z := by
  let K := (focusingTensorProjectLp - ContinuousLinearMap.id ℝ (Lp TensorEntries 2 solid)).ker
  have hK : IsClosed (K : Set (Lp TensorEntries 2 solid)) :=
    ContinuousLinearMap.isClosed_ker _
  have hsub : focusingTensorSubspace ≤ K := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hK
    rintro _ ⟨A,hA,hF,rfl⟩
    change focusingTensorProjectLp (ContinuousMap.toLp 2 solid ℝ (tensorField A hA)) -
      ContinuousMap.toLp 2 solid ℝ (tensorField A hA) = 0
    rw [focusingTensorProjectLp_toLp,projectedTensorMap_eq A hA hF,sub_self]
  exact sub_eq_zero.mp (hsub hz)

theorem focusingTensorProjectLp_range :
    focusingTensorProjectLp.toLinearMap.range = focusingTensorSubspace := by
  ext z
  constructor
  · rintro ⟨y,rfl⟩
    exact focusingTensorProjectLp_mem y
  · intro hz
    exact ⟨z,focusingTensorProjectLp_fix hz⟩

theorem focusingTensorProjectLp_idempotent (z : Lp TensorEntries 2 solid) :
    focusingTensorProjectLp (focusingTensorProjectLp z) = focusingTensorProjectLp z :=
  focusingTensorProjectLp_fix (focusingTensorProjectLp_mem z)

/-- The closed tensor space consists precisely of the fields satisfying the
symmetric tangent trace-free conditions almost everywhere. -/
theorem mem_focusingTensorSubspace_iff_ae (z : Lp TensorEntries 2 solid) :
    z ∈ focusingTensorSubspace ↔ ∀ᵐ n ∂solid, FocusingTensorFiber n (focusingTensorMatrix (z n)) := by
  constructor
  · intro hz
    have hp := focusingTensorProjectLp_ae z
    rw [focusingTensorProjectLp_fix hz] at hp
    exact hp.mono fun n hn => hn.symm ▸ focusingTensorProjectPoint_fiber n (z n)
  · intro hz
    have hf : focusingTensorProjectLp z = z := by
      apply Lp.ext
      filter_upwards [focusingTensorProjectLp_ae z,hz] with n hn hF
      exact hn.trans (focusingTensorProjectPoint_fix n hF)
    rw [← hf]
    exact focusingTensorProjectLp_mem z

/-- The projection preserves the original Hilbert pairing against
every field in the tensor subspace. -/
theorem focusingTensorProjectLp_inner (z w : Lp TensorEntries 2 solid)
    (hw : w ∈ focusingTensorSubspace) : ⟪focusingTensorProjectLp z,w⟫_ℝ = ⟪z,w⟫_ℝ := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [focusingTensorProjectLp_ae z,(mem_focusingTensorSubspace_iff_ae w).mp hw]
    with n hn hF
  rw [hn]
  exact focusingTensorProjectPoint_inner n _ _ hF

end QG.Scalar.Laboratory
