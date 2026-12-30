import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularAssembly
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Explicit symmetric and alternating candidate columns for the higher-spin partner. -/

noncomputable section

open Filter MeasureTheory Matrix QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical BigOperators Gradient InnerProductSpace

namespace QG.Scalar.Microscopic

open private angularSphereMap from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularRotation
open private partnerRotation_columnRead partnerSolid_integral_rotate partnerSolid_integrable
  from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularAssembly

private def partnerVolumeForm : Space3 [⋀^Fin 3]→ₗ[ℝ] ℝ :=
  Matrix.detRowAlternating.compLinearMap (WithLp.linearEquiv 2 ℝ (Axis → ℝ)).toLinearMap

private def partnerTriple (x y z : Space3) : ℝ := partnerVolumeForm ![x,y,z]

private theorem partnerTriple_apply (x y z : Space3) :
    partnerTriple x y z = Matrix.det (![(fun i => x i), (fun i => y i), (fun i => z i)] : Mat3) := by
  unfold partnerTriple partnerVolumeForm
  rw [AlternatingMap.compLinearMap_apply]
  change Matrix.det (fun i j => (![x,y,z] i : Space3) j) = _
  congr 1
  ext i j
  fin_cases i <;> rfl

private theorem partnerTriple_continuous {X : Type*} [TopologicalSpace X]
    {x y z : X → Space3} (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    Continuous (fun p => partnerTriple (x p) (y p) (z p)) := by
  simp_rw [partnerTriple_apply]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  fin_cases i
  · change Continuous (fun p => (x p) j)
    exact (continuous_apply j : Continuous (fun w : Axis → ℝ => w j)).comp ((PiLp.continuous_ofLp 2 (fun _ : Axis => ℝ)).comp hx)
  · change Continuous (fun p => (y p) j)
    exact (continuous_apply j : Continuous (fun w : Axis → ℝ => w j)).comp ((PiLp.continuous_ofLp 2 (fun _ : Axis => ℝ)).comp hy)
  · change Continuous (fun p => (z p) j)
    exact (continuous_apply j : Continuous (fun w : Axis → ℝ => w j)).comp ((PiLp.continuous_ofLp 2 (fun _ : Axis => ℝ)).comp hz)

private theorem partnerTriple_swap (x y z : Space3) :
    partnerTriple x z y = -partnerTriple x y z := by
  have he : (![x,y,z] : Fin 3 → Space3) ∘ Equiv.swap 1 2 = ![x,z,y] := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  unfold partnerTriple
  rw [← he]
  exact partnerVolumeForm.map_swap _ (by decide)

private theorem partnerTriple_rotate (g : Mat3) (hg : spinFrame g) (x y z : Space3) :
    let e := partnerAngularSpatial g hg.1
    partnerTriple (e x) (e y) (e z) = partnerTriple x y z := by
  let e := partnerAngularSpatial g hg.1
  let M : Mat3 := ![(fun i => x i), (fun i => y i), (fun i => z i)]
  have hM : (![(fun i => e x i), (fun i => e y i), (fun i => e z i)] : Mat3) = M * gᵀ := by
    ext i j
    fin_cases i
    · change e x j = ((fun i => x i) ᵥ* gᵀ) j
      rw [Matrix.vecMul_transpose, show e = partnerAngularSpatial g hg.1 from rfl, partnerAngularSpatial_apply]
    · change e y j = ((fun i => y i) ᵥ* gᵀ) j
      rw [Matrix.vecMul_transpose, show e = partnerAngularSpatial g hg.1 from rfl, partnerAngularSpatial_apply]
    · change e z j = ((fun i => z i) ᵥ* gᵀ) j
      rw [Matrix.vecMul_transpose, show e = partnerAngularSpatial g hg.1 from rfl, partnerAngularSpatial_apply]
  change partnerTriple (e x) (e y) (e z) = partnerTriple x y z
  rw [partnerTriple_apply, hM, Matrix.det_mul, Matrix.det_transpose, hg.2, mul_one, partnerTriple_apply]

private theorem partnerTriple_sum_middle {I : Type*} [Fintype I]
    (x z : Space3) (u : I → Space3) (c : I → ℝ) :
    partnerTriple x (∑ i, c i • u i) z = ∑ i, c i * partnerTriple x (u i) z := by
  have he (y : Space3) : Function.update ![x,(0 : Space3),z] (1 : Fin 3) y = ![x,y,z] := by
    funext j
    fin_cases j <;> simp
  change partnerVolumeForm ![x,(∑ i, c i • u i),z] = ∑ i, c i * partnerVolumeForm ![x,u i,z]
  rw [← he (∑ i, c i • u i), partnerVolumeForm.map_update_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [partnerVolumeForm.map_update_smul, he, smul_eq_mul]

private theorem partnerTriple_sum_last {I : Type*} [Fintype I]
    (x y : Space3) (u : I → Space3) (c : I → ℝ) :
    partnerTriple x y (∑ i, c i • u i) = ∑ i, c i * partnerTriple x y (u i) := by
  have he (z : Space3) : Function.update ![x,y,(0 : Space3)] (2 : Fin 3) z = ![x,y,z] := by
    funext j
    fin_cases j <;> simp
  change partnerVolumeForm ![x,y,(∑ i, c i • u i)] = ∑ i, c i * partnerVolumeForm ![x,y,u i]
  rw [← he (∑ i, c i • u i), partnerVolumeForm.map_update_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [partnerVolumeForm.map_update_smul, he, smul_eq_mul]

private theorem partnerGradient_pull (e : Space3 ≃ₗᵢ[ℝ] Space3) {f : Function3}
    (hf : Differentiable ℝ f) (p : Space3) :
    ∇ (f ∘ e.symm) (e p) = e (∇ f p) := by
  apply ext_inner_right ℝ
  intro t
  obtain ⟨y,rfl⟩ := e.surjective t
  rw [e.inner_map_map, inner_gradient_left, inner_gradient_left]
  let U := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  change fderiv ℝ (f ∘ U) (e p) (e y) = fderiv ℝ f p y
  rw [fderiv_comp (e p) (hf _) U.differentiableAt, U.fderiv]
  change fderiv ℝ f (e.symm (e p)) (e.symm (e y)) = _
  rw [e.symm_apply_apply, e.symm_apply_apply]

private theorem partnerGradient_columnRead (H : Harmonics) (l : ℕ)
    (e : Space3 ≃ₗᵢ[ℝ] Space3) (a : Fin (2*l+1)) (p : Space3) :
    (∑ i, partnerAngularRotation H l e i a • ∇ (H.Y l i) (e p)) = e (∇ (H.Y l a) p) := by
  let R := partnerAngularRotation H l e
  have hr : (fun x => ∑ i, R i a * H.Y l i x) = H.Y l a ∘ e.symm :=
    funext (partnerRotation_columnRead H l e a)
  rw [← partnerGradient_pull e ((H.smooth l a 1).differentiable one_ne_zero), ← hr]
  unfold gradient
  have hd (i : Fin (2*l+1)) (x : Space3) :
      DifferentiableAt ℝ (fun p => R i a * H.Y l i p) x :=
    ((H.smooth l i 1).differentiable one_ne_zero x).const_mul _
  rw [fderiv_fun_sum (fun i _ => hd i (e p)), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_const_mul ((H.smooth l i 1).differentiable one_ne_zero (e p)), map_smul]

private theorem partnerGradient_continuous {f : Function3} (hf : ContDiff ℝ 1 f) :
    Continuous (∇ f) :=
  (InnerProductSpace.toDual ℝ Space3).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

/-- The oriented differential moment is an alternating candidate in the
ordered pair factors. The determinant uses the original Cartesian orientation. -/
def partnerOrientedHarmonicMoment (H : Harmonics) (l J : ℕ)
    (m : Fin (2*J+1)) (ij : Fin (2*l+1) × Fin (2*l+1)) : ℝ :=
  ∫ n : Angle, partnerTriple n.val (∇ (H.Y l ij.1) n.val) (∇ (H.Y l ij.2) n.val) *
    H.Y J m n.val ∂solid

theorem partnerOrientedHarmonicMoment_swap (H : Harmonics) (l J : ℕ)
    (m : Fin (2*J+1)) (i j : Fin (2*l+1)) :
    partnerOrientedHarmonicMoment H l J m (j,i) = -partnerOrientedHarmonicMoment H l J m (i,j) := by
  unfold partnerOrientedHarmonicMoment
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards with n
  rw [partnerTriple_swap n.val (∇ (H.Y l i) n.val) (∇ (H.Y l j) n.val), neg_mul]

private theorem partnerOrientedHarmonicMoment_diagonal (H : Harmonics) (l J : ℕ)
    (m : Fin (2*J+1)) (i : Fin (2*l+1)) :
    partnerOrientedHarmonicMoment H l J m (i,i) = 0 := by
  have h := partnerOrientedHarmonicMoment_swap H l J m i i
  linarith

/-- The oriented differential moment intertwines under the exact proper
rotation of the given optical basis, before Gram normalization. -/
theorem partnerOrientedHarmonicMoment_rotate (H : Harmonics) (l J : ℕ)
    (g : Mat3) (hg : spinFrame g) (m : Fin (2*J+1)) (a b : Fin (2*l+1)) :
    let e := partnerAngularSpatial g hg.1
    (∑ ij, (partnerAngularRotation H l e ij.1 a * partnerAngularRotation H l e ij.2 b) *
      partnerOrientedHarmonicMoment H l J m ij) =
      ∑ k, partnerOrientedHarmonicMoment H l J k (a,b) * partnerAngularRotation H J e m k := by
  let e := partnerAngularSpatial g hg.1
  let R := partnerAngularRotation H l e
  let S := partnerAngularRotation H J e
  let U (i : Fin (2*l+1)) := ∇ (H.Y l i)
  let V := H.Y J
  let P (i j : Fin (2*l+1)) (p : Space3) := partnerTriple p (U i p) (U j p)
  have hc (i j : Fin (2*l+1)) : Continuous (fun n : Angle => P i j n.val) :=
    (partnerTriple_continuous continuous_id (partnerGradient_continuous (H.smooth l i 1))
      (partnerGradient_continuous (H.smooth l j 1))).comp continuous_subtype_val
  have hv (k : Fin (2*J+1)) : Continuous (fun n : Angle => V k n.val) :=
    (H.smooth J k 0).continuous.comp continuous_subtype_val
  have hL (ij : Fin (2*l+1) × Fin (2*l+1)) :
      (R ij.1 a * R ij.2 b) * partnerOrientedHarmonicMoment H l J m ij =
        ∫ n : Angle, ((R ij.1 a * R ij.2 b) * P ij.1 ij.2 n.val) * V m n.val ∂solid := by
    rw [partnerOrientedHarmonicMoment, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with n
    change _ * (P ij.1 ij.2 n.val * V m n.val) = _
    ring
  have hR (k : Fin (2*J+1)) :
      partnerOrientedHarmonicMoment H l J k (a,b) * S m k =
        ∫ n : Angle, P a b n.val * (S m k * V k n.val) ∂solid := by
    rw [partnerOrientedHarmonicMoment, mul_comm, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with n
    change _ * (P a b n.val * V k n.val) = _
    ring
  change (∑ ij, (R ij.1 a * R ij.2 b) * partnerOrientedHarmonicMoment H l J m ij) =
    ∑ k, partnerOrientedHarmonicMoment H l J k (a,b) * S m k
  simp_rw [hL, hR]
  rw [← integral_finsetSum, ← integral_finsetSum]
  · let f := fun n : Angle =>
      (∑ ij : Fin (2*l+1) × Fin (2*l+1),
        ((R ij.1 a * R ij.2 b) * P ij.1 ij.2 n.val) * V m n.val)
    have hf : Continuous f := continuous_finsetSum _ fun ij _ =>
      (continuous_const.mul (hc ij.1 ij.2)).mul (hv m)
    change (∫ n, f n ∂solid) = _
    rw [← partnerSolid_integral_rotate e hf]
    apply integral_congr_ae
    filter_upwards with n
    change f (angularSphereMap e n) = ∑ k, P a b n.val * (S m k * V k n.val)
    dsimp only [f, angularSphereMap]
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    simp_rw [← Finset.sum_mul]
    have hsum : (∑ i, ∑ j, (R i a * R j b) * P i j (e n.val)) = P a b n.val := by
      have he (k : Fin (2*l+1)) : (∑ i, R i k • U i (e n.val)) = e (U k n.val) :=
        partnerGradient_columnRead H l e k n.val
      have h := partnerTriple_rotate g hg n.val (U a n.val) (U b n.val)
      change partnerTriple (e n.val) (e (U a n.val)) (e (U b n.val)) = P a b n.val at h
      rw [← he a, ← he b, partnerTriple_sum_middle] at h
      simp_rw [partnerTriple_sum_last, Finset.mul_sum, ← mul_assoc] at h
      exact h
    rw [hsum]
    exact congrArg (P a b n.val * ·) (partnerAngularRotation_read H J e m n.val)
  · intro k _
    exact partnerSolid_integrable ((hc a b).mul (continuous_const.mul (hv k)))
  · intro ij _
    exact partnerSolid_integrable ((continuous_const.mul (hc ij.1 ij.2)).mul (hv m))

private theorem partnerDiagonalHarmonics_fixed (H : Harmonics) (l : ℕ)
    (e : Space3 ≃ₗᵢ[ℝ] Space3) (p : Space3) :
    (∑ i, H.Y l i (e p) ^ 2) = ∑ i, H.Y l i p ^ 2 := by
  let R := partnerAngularRotation H l e
  let v (i : Fin (2*l+1)) := H.Y l i p
  have h : (fun i => H.Y l i (e p)) = R *ᵥ v := funext fun i =>
    partnerAngularRotation_read H l e i p
  simp only [pow_two]
  change (fun i => H.Y l i (e p)) ⬝ᵥ (fun i => H.Y l i (e p)) = v ⬝ᵥ v
  rw [h]
  calc
    _ = (v ᵥ* Rᵀ) ⬝ᵥ (R *ᵥ v) := by rw [Matrix.vecMul_transpose]
    _ = _ := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      partnerAngularRotation_transpose_mul, Matrix.vecMul_one]

private theorem partnerDiagonalHarmonics_sphere (H : Harmonics) (l : ℕ) (p q : Angle) :
    (∑ i, H.Y l i p.val ^ 2) = ∑ i, H.Y l i q.val ^ 2 := by
  have hn : ‖p.val‖ = ‖q.val‖ :=
    (mem_sphere_zero_iff_norm.mp p.property).trans (mem_sphere_zero_iff_norm.mp q.property).symm
  have he := partnerDiagonalHarmonics_fixed H l (Submodule.reflection (ℝ ∙ (p.val - q.val))ᗮ) p.val
  rw [Submodule.reflection_sub hn] at he
  exact he.symm

private theorem partnerDegree_zeroConstant (H : Harmonics) (p : Space3) :
    H.Y 0 0 p = H.Y 0 0 0 := by
  simpa using (H.homogeneous 0 0 (0 : ℝ) p).symm

private theorem partnerDegree_zeroConstant_ne (H : Harmonics) : H.Y 0 0 0 ≠ 0 := by
  intro h
  have ho := H.orthogonal 0 0 0 0
  simp [partnerDegree_zeroConstant, h] at ho

private theorem partnerPositiveDegree_meanZero (H : Harmonics) (J : ℕ) (hJ : 0 < J)
    (m : Fin (2*J+1)) :
    (∫ n : Angle, H.Y J m n.val ∂solid) = 0 := by
  have h := H.orthogonal 0 J 0 m
  simp_rw [partnerDegree_zeroConstant, integral_const_mul] at h
  exact (mul_eq_zero.mp (by simpa [show (0 : ℕ) ≠ J by omega] using h)).resolve_left
    (partnerDegree_zeroConstant_ne H)

/-- Positive-degree symmetric moments are orthogonal to the diagonal
spin-zero vector on each tensor block. -/
theorem partnerHarmonicMoment_traceZero (H : Harmonics) (l J : ℕ) (hJ : 0 < J)
    (m : Fin (2*J+1)) : (∑ i, partnerHarmonicMoment H l J m (i,i)) = 0 := by
  let p : Angle := ⟨axis 0, mem_sphere_zero_iff_norm.mpr (by simp [axis])⟩
  unfold partnerHarmonicMoment
  rw [← integral_finsetSum]
  · simp_rw [← Finset.sum_mul, ← pow_two, fun n : Angle => partnerDiagonalHarmonics_sphere H l n p]
    rw [integral_const_mul, partnerPositiveDegree_meanZero H J hJ m, mul_zero]
  · intro i _
    have hi := (H.smooth l i 0).continuous.comp (continuous_subtype_val (p := (· ∈ Metric.sphere (0 : Space3) 1)))
    have hm := (H.smooth J m 0).continuous.comp (continuous_subtype_val (p := (· ∈ Metric.sphere (0 : Space3) 1)))
    exact partnerSolid_integrable ((hi.mul hi).mul hm)

/-- Use real products in even spin and real oriented derivatives in odd spin. -/
def partnerParityMoment (H : Harmonics) (l J : ℕ) (m : Fin (2*J+1))
    (ij : Fin (2*l+1) × Fin (2*l+1)) : ℝ :=
  if Even J then partnerHarmonicMoment H l J m ij else partnerOrientedHarmonicMoment H l J m ij

theorem partnerParityMoment_rotate (H : Harmonics) (l J : ℕ)
    (g : Mat3) (hg : spinFrame g) (m : Fin (2*J+1)) (ab : Fin (2*l+1) × Fin (2*l+1)) :
    let e := partnerAngularSpatial g hg.1
    (∑ ij, (partnerAngularRotation H l e ij.1 ab.1 * partnerAngularRotation H l e ij.2 ab.2) *
      partnerParityMoment H l J m ij) =
        ∑ k, partnerParityMoment H l J k ab * partnerAngularRotation H J e m k := by
  by_cases h : Even J
  · simpa only [partnerParityMoment, ite_eq_left h] using
      partnerHarmonicMoment_rotate H l J (partnerAngularSpatial g hg.1) m ab.1 ab.2
  · simpa only [partnerParityMoment, ite_eq_right h] using
      partnerOrientedHarmonicMoment_rotate H l J g hg m ab.1 ab.2

theorem partnerParityMoment_traceZero (H : Harmonics) (l J : ℕ) (hJ : 0 < J)
    (m : Fin (2*J+1)) : (∑ i, partnerParityMoment H l J m (i,i)) = 0 := by
  by_cases h : Even J
  · simpa only [partnerParityMoment, ite_eq_left h] using partnerHarmonicMoment_traceZero H l J hJ m
  · simp [partnerParityMoment, h, partnerOrientedHarmonicMoment_diagonal]

private def partnerFiniteTensorRotation {I : Type*} (R : Matrix I I ℝ) :
    Matrix (I × I) (I × I) ℝ :=
  fun x y => R y.1 x.1 * R y.2 x.2

private theorem partnerFiniteTensorRotation_gram {I : Type*} [Fintype I] [DecidableEq I]
    (R : Matrix I I ℝ) (hR : R * Rᵀ = 1) :
    (partnerFiniteTensorRotation R)ᵀ * partnerFiniteTensorRotation R = 1 := by
  ext x y
  have hr (a b : I) : (∑ i, R a i * R b i) = if a = b then 1 else 0 :=
    by simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congrArg (fun A : Matrix I I ℝ => A a b) hR
  change (∑ ab : I × I, (R x.1 ab.1 * R x.2 ab.2) * (R y.1 ab.1 * R y.2 ab.2)) = _
  rw [Fintype.sum_prod_type]
  have h (a b : I) :
      (R x.1 a * R x.2 b) * (R y.1 a * R y.2 b) =
        (R x.1 a * R y.1 a) * (R x.2 b * R y.2 b) := by ring
  simp_rw [h, ← Finset.sum_mul_sum, hr]
  by_cases h₁ : x.1 = y.1 <;> by_cases h₂ : x.2 = y.2 <;>
    simp [Matrix.one_apply, Prod.ext_iff, h₁, h₂]

private def partnerMomentMatrix (H : Harmonics) (l J : ℕ) :
    Matrix (Fin (2*l+1) × Fin (2*l+1)) (Fin (2*J+1)) ℝ :=
  fun ij m => partnerParityMoment H l J m ij

private theorem partnerMomentMatrix_rotate (H : Harmonics) (l J : ℕ) (g : Mat3) (hg : spinFrame g) :
    let e := partnerAngularSpatial g hg.1
    partnerFiniteTensorRotation (partnerAngularRotation H l e) * partnerMomentMatrix H l J =
      partnerMomentMatrix H l J * (partnerAngularRotation H J e)ᵀ := by
  dsimp only
  ext ab m
  exact partnerParityMoment_rotate H l J g hg m ab

private theorem partnerMomentMatrix_rotate_gram (H : Harmonics) (l J K : ℕ)
    (g : Mat3) (hg : spinFrame g) :
    let e := partnerAngularSpatial g hg.1
    let G : Matrix (Fin (2*J+1)) (Fin (2*K+1)) ℝ :=
      (partnerMomentMatrix H l J)ᵀ * partnerMomentMatrix H l K
    G = partnerAngularRotation H J e * G * (partnerAngularRotation H K e)ᵀ := by
  let e := partnerAngularSpatial g hg.1
  let R := partnerFiniteTensorRotation (partnerAngularRotation H l e)
  let A := partnerMomentMatrix H l J
  let B := partnerMomentMatrix H l K
  let S := partnerAngularRotation H J e
  let T := partnerAngularRotation H K e
  have hR : Rᵀ * R = 1 := partnerFiniteTensorRotation_gram _ (partnerAngularRotation_mul_transpose H l e)
  have hA : R * A = A * Sᵀ := partnerMomentMatrix_rotate H l J g hg
  have hB : R * B = B * Tᵀ := partnerMomentMatrix_rotate H l K g hg
  change Aᵀ * B = (S * (Aᵀ * B) : Matrix (Fin (2*J+1)) (Fin (2*K+1)) ℝ) * Tᵀ
  calc
    _ = (R * A)ᵀ * (R * B) := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc Aᵀ, ← Matrix.mul_assoc Rᵀ, hR, Matrix.one_mul]
    _ = _ := by
      rw [hA, hB, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc S,
        Matrix.mul_assoc S, Matrix.mul_assoc Aᵀ]

/-- Average squared norm of the explicit moment family within one degree. -/
def partnerParityMomentScale (H : Harmonics) (l J : ℕ) : ℝ :=
  (∑ m, ∑ ij, partnerParityMoment H l J m ij ^ 2) / (2*J+1 : ℝ)

private theorem partnerParityMomentGram_scale_pos (H : Harmonics) (l J : ℕ)
    (h : ∃ m ij, partnerParityMoment H l J m ij ≠ 0) :
    0 < partnerParityMomentScale H l J := by
  obtain ⟨m,ij,hm⟩ := h
  apply div_pos _ (by positivity)
  have ha : partnerParityMoment H l J m ij ^ 2 ≤ ∑ x, partnerParityMoment H l J m x ^ 2 :=
    Finset.single_le_sum (fun x _ => sq_nonneg _) (Finset.mem_univ ij)
  have hb : (∑ x, partnerParityMoment H l J m x ^ 2) ≤
      ∑ k, ∑ x, partnerParityMoment H l J k x ^ 2 :=
    Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun x _ => sq_nonneg _) (Finset.mem_univ m)
  exact (sq_pos_of_ne_zero hm).trans_le (ha.trans hb)

private theorem partnerRotorMomentMatrix_integral {s : IdleLaw.Setting} {μ : Measure Mat3}
    {H : Harmonics} {D : PartnerFrame.Data s μ} (B : PartnerRotorBasis H D) (hμ : uniformFrames μ)
    (l : ℕ) (J K : PartnerSpin s) (m : PartnerMagnetic J) (n : PartnerMagnetic K) :
    let G : Matrix (PartnerMagnetic J) (PartnerMagnetic K) ℝ :=
      (partnerMomentMatrix H l J.val)ᵀ * partnerMomentMatrix H l K.val
    (Real.sqrt (2*J.val+1 : ℝ) * Real.sqrt (2*K.val+1 : ℝ)) * G m n =
      ∑ i : PartnerMagnetic J, ∑ j : PartnerMagnetic K,
        G i j * if (⟨J,i,m⟩ : PartnerSpinIndex s) = ⟨K,j,n⟩ then 1 else 0 := by
  let G : Matrix (PartnerMagnetic J) (PartnerMagnetic K) ℝ :=
    (partnerMomentMatrix H l J.val)ᵀ * partnerMomentMatrix H l K.val
  let c := Real.sqrt (2*J.val+1 : ℝ) * Real.sqrt (2*K.val+1 : ℝ)
  let q (i : PartnerMagnetic J) := partnerRotorRead H (⟨J,i,m⟩ : PartnerSpinIndex s)
  let r (j : PartnerMagnetic K) := partnerRotorRead H (⟨K,j,n⟩ : PartnerSpinIndex s)
  have he : (fun _ : Mat3 => c * G m n) =ᵐ[μ]
      (fun g => ∑ i, ∑ j, G i j * (q i g * r j g)) := by
    filter_upwards [hμ.2.1] with g hg
    let e := partnerAngularSpatial g hg.1
    let R := partnerAngularRotation H J.val e
    let S := partnerAngularRotation H K.val e
    have hrot := congrArg (fun M : Matrix (PartnerMagnetic J) (PartnerMagnetic K) ℝ => M m n)
      (partnerMomentMatrix_rotate_gram H l J.val K.val g hg)
    change G m n = ∑ j, (∑ i, R m i * G i j) * S n j at hrot
    change c * G m n = ∑ i, ∑ j, _
    rw [hrot, Finset.mul_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [q, r, partnerRotorRead, dite_eq_left hg]
    change (Real.sqrt (2*J.val+1 : ℝ) * Real.sqrt (2*K.val+1 : ℝ)) *
      ((R m i * G i j) * S n j) =
        G i j * ((Real.sqrt (2*J.val+1 : ℝ) * R m i) * (Real.sqrt (2*K.val+1 : ℝ) * S n j))
    ring
  have hint (i : PartnerMagnetic J) (j : PartnerMagnetic K) :
      Integrable (fun g => G i j * (q i g * r j g)) μ := by
    have hq : MemLp (q i) 2 μ := (B.memLp ⟨J,i,m⟩).re
    have hr : MemLp (r j) 2 μ := (B.memLp ⟨K,j,n⟩).re
    exact (hq.integrable_mul hr).const_mul _
  let _ := hμ.1
  change c * G m n = ∑ i : PartnerMagnetic J, ∑ j : PartnerMagnetic K,
    G i j * if (⟨J,i,m⟩ : PartnerSpinIndex s) = ⟨K,j,n⟩ then 1 else 0
  rw [← show (∫ _ : Mat3, c * G m n ∂μ) = c * G m n by simp, integral_congr_ae he,
    integral_finsetSum]
  · have hrow (i : PartnerMagnetic J) :
        (∫ g, ∑ j, G i j * (q i g * r j g) ∂μ) =
          ∑ j : PartnerMagnetic K, G i j *
            if (⟨J,i,m⟩ : PartnerSpinIndex s) = ⟨K,j,n⟩ then 1 else 0 := by
      rw [integral_finsetSum _ (fun j _ => hint i j)]
      simp_rw [integral_const_mul]
      exact Finset.sum_congr rfl fun j _ => congrArg (G i j * ·) (B.gram ⟨J,i,m⟩ ⟨K,j,n⟩)
    simp_rw [hrow]
  · intro i _
    exact integrable_finsetSum _ fun j _ => hint i j

/-- The spherical Haar Gram forces the candidate column Gram to be scalar
within one spin and zero between distinct spins, on every equal-degree block. -/
theorem partnerParityMoment_gram {s : IdleLaw.Setting} {μ : Measure Mat3}
    {H : Harmonics} {D : PartnerFrame.Data s μ} (B : PartnerRotorBasis H D)
    (hμ : uniformFrames μ) (l : ℕ) (J K : PartnerSpin s)
    (m : PartnerMagnetic J) (n : PartnerMagnetic K) :
    (∑ ij, partnerParityMoment H l J.val m ij * partnerParityMoment H l K.val n ij) =
      if (⟨J,m⟩ : Σ J : PartnerSpin s, PartnerMagnetic J) = ⟨K,n⟩
      then partnerParityMomentScale H l J.val else 0 := by
  have h := partnerRotorMomentMatrix_integral B hμ l J K m n
  dsimp only at h
  let G : Matrix (PartnerMagnetic J) (PartnerMagnetic K) ℝ :=
    (partnerMomentMatrix H l J.val)ᵀ * partnerMomentMatrix H l K.val
  change G m n = _
  have hc : 0 < Real.sqrt (2*J.val+1 : ℝ) * Real.sqrt (2*K.val+1 : ℝ) := by positivity
  by_cases hJK : J = K
  · subst K
    by_cases hm : m = n
    · subst n
      have he (i j : PartnerMagnetic J) :
          ((⟨J,i,m⟩ : PartnerSpinIndex s) = ⟨J,j,m⟩) ↔ i = j := by simp
      have hrow (i : PartnerMagnetic J) :
          (∑ j, G i j * if (⟨J,i,m⟩ : PartnerSpinIndex s) = ⟨J,j,m⟩ then 1 else 0) = G i i := by
        simp_rw [he]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [Ne.symm hj]
        · simp
      change (Real.sqrt (2*J.val+1 : ℝ) * Real.sqrt (2*J.val+1 : ℝ)) * G m m =
        ∑ i, ∑ j, G i j * if (⟨J,i,m⟩ : PartnerSpinIndex s) = ⟨J,j,m⟩ then 1 else 0 at h
      rw [Real.mul_self_sqrt (by positivity : 0 ≤ (2*J.val+1 : ℝ))] at h
      simp_rw [hrow] at h
      rw [ite_eq_left rfl, partnerParityMomentScale, eq_div_iff (by positivity)]
      simpa only [G, Matrix.mul_apply, Matrix.transpose_apply, partnerMomentMatrix, pow_two, mul_comm] using h
    · have he (i j : PartnerMagnetic J) :
          (⟨J,i,m⟩ : PartnerSpinIndex s) ≠ ⟨J,j,n⟩ := by
        simp [hm]
      have hz : (⟨J,m⟩ : Σ J : PartnerSpin s, PartnerMagnetic J) ≠ ⟨J,n⟩ := by simpa
      simp only [he, ite_false, mul_zero, Finset.sum_const_zero] at h
      rw [ite_eq_right hz]
      exact (mul_eq_zero.mp h).resolve_left hc.ne'
  · have he (i : PartnerMagnetic J) (j : PartnerMagnetic K) :
        (⟨J,i,m⟩ : PartnerSpinIndex s) ≠ ⟨K,j,n⟩ := fun h => hJK (congrArg Sigma.fst h)
    have hz : (⟨J,m⟩ : Σ J : PartnerSpin s, PartnerMagnetic J) ≠ ⟨K,n⟩ :=
      fun h => hJK (congrArg Sigma.fst h)
    simp only [he, ite_false, mul_zero, Finset.sum_const_zero] at h
    rw [ite_eq_right hz]
    exact (mul_eq_zero.mp h).resolve_left hc.ne'

/-- The remaining nonvanishing input for the explicit moment construction.
One nonzero magnetic coefficient per positive spin in each degree block suffices. -/
def PartnerMomentsNonzero (H : Harmonics) (s : IdleLaw.Setting) : Prop :=
  ∀ (b : PartnerDegreeBlock s) (J : PartnerSpin s), 0 < J.val →
    ∃ m ij, partnerParityMoment H (partnerBlockDegree b) J.val m ij ≠ 0

/-- Conditional real Clebsch–Gordan columns, normalized by the common
moment Gram inferred from the Haar matrix coefficients. -/
def partnerHigherSpinOfMoments {s : IdleLaw.Setting} {μ : Measure Mat3}
    {H : Harmonics} {D : PartnerFrame.Data s μ} (B : PartnerRotorBasis H D)
    (hμ : uniformFrames μ) (h : PartnerMomentsNonzero H s) : PartnerHigherSpin s H where
  column b J _ m ij :=
    (Real.sqrt (partnerParityMomentScale H (partnerBlockDegree b) J.val))⁻¹ *
      partnerParityMoment H (partnerBlockDegree b) J.val m ij
  gram := by
    intro b J K hJ hK m n
    let l := partnerBlockDegree b
    let a := Real.sqrt (partnerParityMomentScale H l J.val)
    let d := Real.sqrt (partnerParityMomentScale H l K.val)
    change (∑ ij, (a⁻¹ * partnerParityMoment H l J.val m ij) *
      (d⁻¹ * partnerParityMoment H l K.val n ij)) = _
    have hu (ij : PartnerBlockComponent b × PartnerBlockComponent b) :
        (a⁻¹ * partnerParityMoment H l J.val m ij) * (d⁻¹ * partnerParityMoment H l K.val n ij) =
          (a⁻¹ * d⁻¹) * (partnerParityMoment H l J.val m ij * partnerParityMoment H l K.val n ij) := by ring
    simp_rw [hu, ← Finset.mul_sum, partnerParityMoment_gram B hμ]
    by_cases he : (⟨J,m⟩ : Σ J : PartnerSpin s, PartnerMagnetic J) = ⟨K,n⟩
    · have hJK : J = K := congrArg Sigma.fst he
      subst K
      have hscale := partnerParityMomentGram_scale_pos H l J.val (h b J hJ)
      simp only [he, ite_true]
      change a⁻¹ * a⁻¹ * partnerParityMomentScale H l J.val = 1
      rw [← mul_inv, show a * a = partnerParityMomentScale H l J.val from Real.mul_self_sqrt hscale.le]
      exact inv_mul_cancel₀ hscale.ne'
    · simp [he]
  traceZero := by
    intro b J hJ m
    rw [← Finset.mul_sum, partnerParityMoment_traceZero H _ _ hJ m, mul_zero]
  rotate := by
    intro g hg b J _ m ab
    dsimp only
    let e := partnerAngularSpatial g hg.1
    let R := partnerAngularRotation H (partnerBlockDegree b) e
    let S := partnerAngularRotation H J.val e
    let c := (Real.sqrt (partnerParityMomentScale H (partnerBlockDegree b) J.val))⁻¹
    let W := partnerParityMoment H (partnerBlockDegree b) J.val
    change (∑ ij, (R ij.1 ab.1 * R ij.2 ab.2) * (c * W m ij)) = ∑ k, (c * W k ab) * S m k
    have hl (ij : PartnerBlockComponent b × PartnerBlockComponent b) :
        (R ij.1 ab.1 * R ij.2 ab.2) * (c * W m ij) =
          c * ((R ij.1 ab.1 * R ij.2 ab.2) * W m ij) := by ring
    simp_rw [hl]
    rw [← Finset.mul_sum]
    have hr :
        (∑ ij, (R ij.1 ab.1 * R ij.2 ab.2) * W m ij) = ∑ k, W k ab * S m k :=
      partnerParityMoment_rotate H _ _ g hg m ab
    rw [hr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

end QG.Scalar.Microscopic
