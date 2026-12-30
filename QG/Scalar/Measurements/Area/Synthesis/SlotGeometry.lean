import QG.Scalar.Measurements.Area.Synthesis.SlotDeterministic

/-! Finite synthesis coordinates for the actual scaled shear and its
marked Hessian on an orthonormal centre frame. -/

noncomputable section

open Filter MeasureTheory Set Finset QG.ScalarModel QG.Boson QG.Recognition QG.Scalar.Laboratory
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.Synthesis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 768

variable {c : Constants} {L : ℝ}

open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

theorem slot_shearVector_inner (A : Shear c) (hL : 0 < L) (u v w : realFrameSpace) :
    ⟪scaledShearVector A hL u v,w⟫_ℝ = scaledShear A hL u v w :=
  riesz_apply _ _

def slotShearVectorBilinear (A : Shear c) (hL : 0 < L) :
    realFrameSpace →ₗ[ℝ] realFrameSpace →ₗ[ℝ] realFrameSpace := by
  refine LinearMap.mk₂ ℝ (scaledShearVector A hL) ?_ ?_ ?_ ?_
  · intro u v w
    apply ext_inner_right ℝ
    intro z
    simp only [slot_shearVector_inner, inner_add_left, scaledShear_apply, map_add, add_apply, mul_add]
  · intro a u v
    apply ext_inner_right ℝ
    intro z
    simp only [slot_shearVector_inner, real_inner_smul_left, scaledShear_apply,
      map_smul, smul_apply, smul_eq_mul]
    ring
  · intro u v w
    apply ext_inner_right ℝ
    intro z
    simp only [slot_shearVector_inner, inner_add_left, scaledShear_apply, map_add, add_apply, mul_add]
  · intro a u v
    apply ext_inner_right ℝ
    intro z
    simp only [slot_shearVector_inner, real_inner_smul_left, scaledShear_apply,
      map_smul, smul_apply, smul_eq_mul]
    ring

theorem slotShearVectorBilinear_apply (A : Shear c) (hL : 0 < L) (u v : realFrameSpace) :
    slotShearVectorBilinear A hL u v = scaledShearVector A hL u v := rfl

theorem slot_shearVector_symm (A : Shear c) (hL : 0 < L) (u v : realFrameSpace) :
    scaledShearVector A hL u v = scaledShearVector A hL v u := by
  apply ext_inner_right ℝ
  intro w
  simp only [slot_shearVector_inner, scaledShear_apply, A.swap₁ (dilationFrame hL u) (dilationFrame hL v)]

theorem slot_scaledShear_swap₂ (A : Shear c) (hL : 0 < L) (u v w : realFrameSpace) :
    scaledShear A hL u v w = scaledShear A hL u w v := by
  simp only [scaledShear_apply, A.swap₂ (dilationFrame hL u) (dilationFrame hL v)]

private def correctedBilinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] E) (U V : E →L[ℝ] E) : E →ₗ[ℝ] E →ₗ[ℝ] E := by
  refine LinearMap.mk₂ ℝ (fun u v => B (V u) (V v) - U (B u v)) ?_ ?_ ?_ ?_
  · intro u v w
    simp only [map_add, LinearMap.add_apply]
    abel
  · intro a u v
    simp only [map_smul, LinearMap.smul_apply, smul_sub]
  · intro u v w
    simp only [map_add]
    abel
  · intro a u v
    simp only [map_smul, smul_sub]

def slotGeometricHessian (A : Shear c) (hL : 0 < L)
    (U V : realFrameSpace →L[ℝ] realFrameSpace) :
    realFrameSpace →ₗ[ℝ] realFrameSpace →ₗ[ℝ] realFrameSpace :=
  correctedBilinear (slotShearVectorBilinear A hL) U V

theorem slotGeometricHessian_apply (A : Shear c) (hL : 0 < L)
    (U V : realFrameSpace →L[ℝ] realFrameSpace) (u v : realFrameSpace) :
    slotGeometricHessian A hL U V u v =
      scaledShearVector A hL (V u) (V v) - U (scaledShearVector A hL u v) := rfl

theorem slotGeometricHessian_symm (A : Shear c) (hL : 0 < L)
    (U V : realFrameSpace →L[ℝ] realFrameSpace) (u v : realFrameSpace) :
    slotGeometricHessian A hL U V u v = slotGeometricHessian A hL U V v u := by
  simp only [slotGeometricHessian_apply, slot_shearVector_symm A hL (V u) (V v),
    slot_shearVector_symm A hL u v]

def slotFrameAssemble {ι : Type} [Fintype ι] (e : ι → realFrameSpace) (v : ι → ℝ) : realFrameSpace :=
  ∑ i, v i • e i

def slotFrameProjection {ι : Type} [Fintype ι] (e : ι → realFrameSpace) (v : realFrameSpace) :
    realFrameSpace := slotFrameAssemble e (fun i => ⟪e i,v⟫_ℝ)

private theorem orthonormal_inner_assemble {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : ι → E)
    (hE : Orthonormal ℝ e) (v : ι → ℝ) (i : ι) : ⟪e i, ∑ j, v j • e j⟫_ℝ = v i := by
  simp only [inner_sum, real_inner_smul_right, orthonormal_iff_ite.mp hE,
    mul_ite, mul_one, mul_zero, sum_ite_eq]
  rw [ite_eq_left (Finset.mem_univ i)]

theorem slot_frame_coordinate {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι → realFrameSpace)
    (hE : Orthonormal ℝ e) (v : ι → ℝ) (i : ι) :
    ⟪e i,slotFrameAssemble e v⟫_ℝ = v i :=
  orthonormal_inner_assemble e hE v i

theorem slot_frame_direction {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι → realFrameSpace)
    (hE : Orthonormal ℝ e) {v : ι → ℝ} (hv : ‖slotFrameAssemble e v‖ ≤ 1) : ‖v‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [← slot_frame_coordinate e hE v i, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (by rw [hE.norm_eq_one, one_mul]; exact hv)

theorem slot_frame_norm {ι : Type} [Fintype ι] (e : ι → realFrameSpace)
    (hE : Orthonormal ℝ e) (v : ι → ℝ) :
    ‖slotFrameAssemble e v‖ ≤ Fintype.card ι * ‖v‖ := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => ‖v‖) fun i _ => ?_).trans_eq ?_)
  · rw [norm_smul, hE.norm_eq_one, mul_one]
    exact norm_le_pi_norm v i
  · simp only [sum_const, card_univ, nsmul_eq_mul]

private theorem linear_left_sum_smul {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] E) (e : ι → E) (v : ι → ℝ) (w : E) :
    B (∑ i, v i • e i) w = ∑ i, v i • B (e i) w := by
  rw [map_sum B]
  let eval : (E →ₗ[ℝ] E) →+ E := LinearMap.evalAddMonoidHom w
  refine (map_sum eval (fun i => B (v i • e i)) univ).trans ?_
  exact sum_congr rfl fun i _ => by
    change B (v i • e i) w = _
    rw [map_smul, LinearMap.smul_apply]

private theorem linear_right_sum_smul {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] E) (e : ι → E) (v : ι → ℝ) (w : E) :
    B w (∑ i, v i • e i) = ∑ i, v i • B w (e i) := by
  simp only [map_sum, map_smul]

private theorem real_inner_sum_smul {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : ι → E) (v : ι → ℝ) (w : E) :
    ⟪∑ i, v i • e i, w⟫_ℝ = ∑ i, v i * ⟪e i,w⟫_ℝ := by
  simp only [sum_inner, real_inner_smul_left]

theorem slot_hessian_finite {ι : Type} [Fintype ι]
    (B : realFrameSpace →ₗ[ℝ] realFrameSpace →ₗ[ℝ] realFrameSpace)
    (e : ι → realFrameSpace) (v w : ι → ℝ) :
    B (slotFrameAssemble e v) (slotFrameAssemble e w) =
      ∑ i, v i • ∑ j, w j • B (e i) (e j) := by
  refine (linear_left_sum_smul B e v _).trans ?_
  exact sum_congr rfl fun i _ => congrArg (v i • ·) (linear_right_sum_smul B e w (e i))

theorem slot_scaledShear_assemble_left {ι : Type} [Fintype ι] (A : Shear c) (hL : 0 < L)
    (e : ι → realFrameSpace) (v : ι → ℝ) (x y : realFrameSpace) :
    scaledShear A hL (slotFrameAssemble e v) x y = ∑ i, v i * scaledShear A hL (e i) x y := by
  rw [← slot_shearVector_inner, ← slotShearVectorBilinear_apply]
  have h := linear_left_sum_smul (slotShearVectorBilinear A hL) e v x
  exact (congrArg (fun z : realFrameSpace => ⟪z,y⟫_ℝ) h).trans
    ((real_inner_sum_smul (fun i => slotShearVectorBilinear A hL (e i) x) v y).trans
      (sum_congr rfl fun i _ => congrArg (v i * ·) (slot_shearVector_inner A hL (e i) x y)))

theorem slot_scaledShear_assemble_middle {ι : Type} [Fintype ι] (A : Shear c) (hL : 0 < L)
    (e : ι → realFrameSpace) (v : ι → ℝ) (x y : realFrameSpace) :
    scaledShear A hL x (slotFrameAssemble e v) y = ∑ i, v i * scaledShear A hL x (e i) y := by
  rw [← slot_shearVector_inner, ← slotShearVectorBilinear_apply]
  have h := linear_right_sum_smul (slotShearVectorBilinear A hL) e v x
  exact (congrArg (fun z : realFrameSpace => ⟪z,y⟫_ℝ) h).trans
    ((real_inner_sum_smul (fun i => slotShearVectorBilinear A hL x (e i)) v y).trans
      (sum_congr rfl fun i _ => congrArg (v i * ·) (slot_shearVector_inner A hL x (e i) y)))

theorem slot_assembly_map {ι : Type} [Fintype ι] (U : realFrameSpace →L[ℝ] realFrameSpace)
    (e : ι → realFrameSpace) (v : ι → ℝ) :
    U (slotFrameAssemble e v) = slotFrameAssemble (fun i => U (e i)) v := by
  simp only [slotFrameAssemble, map_sum, map_smul]

theorem slot_geometric_cross {ι : Type} [Fintype ι]
    (A : Shear c) (hL : 0 < L) (U P : realFrameSpace →L[ℝ] realFrameSpace)
    (hP : IsSelfAdjoint P) (e : ι → realFrameSpace) (r x y : realFrameSpace) :
    scaledShear A hL r (slotFrameProjection e (U.adjoint x)) (P y) =
      ∑ i, ⟪U (e i),x⟫_ℝ * ⟪P (scaledShearVector A hL r (e i)),y⟫_ℝ := by
  rw [slotFrameProjection, slot_scaledShear_assemble_middle]
  exact sum_congr rfl fun i _ => by
    rw [ContinuousLinearMap.adjoint_inner_right, ← slot_shearVector_inner,
      ← ContinuousLinearMap.adjoint_inner_right P, hP.adjoint_eq]

theorem slot_adjoint_orthogonal_zero (X : Submodule ℝ realFrameSpace)
    (U : realFrameSpace →L[ℝ] realFrameSpace) (hU : ∀ v, U v ∈ X)
    (v : realFrameSpace) (hv : v ∈ Xᗮ) : U.adjoint v = 0 := by
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
  exact (X.mem_orthogonal' v).mp hv _ (hU w)

end QG.Scalar.Measurements.Area.Synthesis
