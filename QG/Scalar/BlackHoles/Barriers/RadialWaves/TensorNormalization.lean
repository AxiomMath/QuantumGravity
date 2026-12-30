import QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorDerivatives
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorCurl

/-! The solid-angle pairings of the two real tensor polarizations. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Geometry MeasureTheory Matrix Metric

namespace QG.Scalar.Barriers

private theorem integrable_solid_continuous {F : Angle → ℝ} (hF : Continuous F) :
    Integrable F solid := by
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
  exact hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem norm_angle (n : Angle) : ‖n.val‖ = 1 :=
  mem_sphere_zero_iff_norm.mp n.property

private theorem hessian_normal_mul {f : Function3} {l : ℕ} (hf : ContDiff ℝ 2 f)
    (hfl : ∀ (a : ℝ) x, f (a • x) = a ^ (l + 2) * f x) (x : Space3) :
    (cartesianHessian f x).mulVec (fun i => x i) =
      ((l : ℝ) + 1) • (fun i => partialD f i x) := by
  funext i
  simpa only [Nat.cast_add, Nat.cast_one, Pi.smul_apply, smul_eq_mul] using
    cartesianHessian_radial (l := l + 1) hf hfl x i

private theorem normal_dot_hessian_normal {f : Function3} {l : ℕ} (hf : ContDiff ℝ 2 f)
    (hfl : ∀ (a : ℝ) x, f (a • x) = a ^ (l + 2) * f x) (x : Space3) :
    (fun i => x i) ⬝ᵥ (cartesianHessian f x).mulVec (fun i => x i) =
      ((l : ℝ) + 1) * ((l : ℝ) + 2) * f x := by
  rw [hessian_normal_mul hf hfl, dotProduct_smul, smul_eq_mul]
  have he := congrFun (euler_homogeneous (hf.differentiable (by decide)) hfl) x
  change (↑l + 1) * (∑ i, x i * partialD f i x) = _
  rw [he]
  push_cast
  ring

private theorem sphereHess_pointwise_pair {f g : Function3} {l k : ℕ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hf0 : grad2 f = 0) (hg0 : grad2 g = 0)
    (hfl : ∀ (a : ℝ) x, f (a • x) = a ^ (l + 2) * f x)
    (hgk : ∀ (a : ℝ) x, g (a • x) = a ^ (k + 2) * g x) (n : Angle) :
    dot3 (sphereHess f n.val) (sphereHess g n.val) =
      dot3 (cartesianHessian f n.val) (cartesianHessian g n.val) -
        (2 * ((l : ℝ) + 1) * ((k : ℝ) + 1)) * gradientPair f g n.val +
        (((l : ℝ) + 1) * ((l : ℝ) + 2) * ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) *
          (f n.val * g n.val) := by
  change dot3 (TTproject n.val (cartesianHessian f n.val))
    (TTproject n.val (cartesianHessian g n.val)) = _
  rw [dot3_ttproject _ (norm_angle n) _ _ (cartesianHessian_symm hf _)
    (cartesianHessian_symm hg _) (cartesianHessian_trace hf0 _) (cartesianHessian_trace hg0 _),
    normal_dot_hessian_normal hf hfl, normal_dot_hessian_normal hg hgk,
    hessian_normal_mul hf hfl, hessian_normal_mul hg hgk, smul_dotProduct, dotProduct_smul]
  change _ =
    dot3 (cartesianHessian f n.val) (cartesianHessian g n.val) -
      (2 * ((l : ℝ) + 1) * ((k : ℝ) + 1)) *
        ((fun i => partialD f i n.val) ⬝ᵥ (fun i => partialD g i n.val)) + _
  simp only [smul_eq_mul]
  ring

/-- The degree-dependent factor before dividing by the tensor norms. -/
private def sphereHessFactor (l k : ℕ) : ℝ :=
  ((k : ℝ) + 1) * ((k : ℝ) + 2) *
    ((((k : ℝ) - l + 1) * ((l : ℝ) + k + 5)) + ((l : ℝ) + 1) * ((l : ℝ) + 2) / 2)

private theorem solid_sphereHess_pair {f g : Function3} {l k : ℕ}
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (hf0 : grad2 f = 0) (hg0 : grad2 g = 0)
    (hfl : ∀ (a : ℝ) x, f (a • x) = a ^ (l + 2) * f x)
    (hgk : ∀ (a : ℝ) x, g (a • x) = a ^ (k + 2) * g x) :
    (∫ n : Angle, dot3 (sphereHess f n.val) (sphereHess g n.val) ∂solid) =
      sphereHessFactor l k * ∫ n : Angle, f n.val * g n.val ∂solid := by
  have h2f : ContDiff ℝ 2 f := hf.of_le (by decide)
  have h2g : ContDiff ℝ 2 g := hg.of_le (by decide)
  let A : Angle → ℝ := fun n => dot3 (cartesianHessian f n.val) (cartesianHessian g n.val)
  let B : Angle → ℝ := fun n => gradientPair f g n.val
  let C : Angle → ℝ := fun n => f n.val * g n.val
  have hEntry {u : Function3} (hu : ContDiff ℝ 3 u) (i j : Axis) :
      Continuous (fun n : Angle => cartesianHessian u n.val i j) :=
    (partialD_smooth (m := 1) (partialD_smooth (m := 2) hu i) j).continuous.comp
      continuous_subtype_val
  have hA : Integrable A solid := by
    apply integrable_solid_continuous
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hEntry hf i j).mul (hEntry hg i j)
  have hB : Integrable B solid :=
    integrable_solid_continuous ((gradientPair_contDiff h2f h2g).continuous.comp continuous_subtype_val)
  have hC : Integrable C solid :=
    integrable_solid_continuous ((hf.continuous.mul hg.continuous).comp continuous_subtype_val)
  let b : ℝ := 2 * ((l : ℝ) + 1) * ((k : ℝ) + 1)
  let c : ℝ := ((l : ℝ) + 1) * ((l : ℝ) + 2) * ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2
  have he : (fun n : Angle => dot3 (sphereHess f n.val) (sphereHess g n.val)) =
      fun n => A n - b * B n + c * C n :=
    funext (sphereHess_pointwise_pair h2f h2g hf0 hg0 hfl hgk)
  have hAB : (∫ n, A n ∂solid) =
      ((l : ℝ) + k + 3) * ((k : ℝ) + 1) * ∫ n, B n ∂solid :=
    solid_hessianPair hf hg hg0 hfl hgk
  have hBC : (∫ n, B n ∂solid) =
      (((l + 1 : ℕ) : ℝ) + (k + 1 : ℕ) + 3) * (((k + 1 : ℕ) : ℝ) + 1) *
        ∫ n, C n ∂solid :=
    solid_gradientPair (l := l + 1) (k := k + 1) h2f h2g hg0 hfl hgk
  rw [he]
  change (∫ n : Angle, (A - (fun n => b * B n)) n + c * C n ∂solid) =
    sphereHessFactor l k * ∫ n, C n ∂solid
  rw [integral_add (hA.sub (hB.const_mul b)) (hC.const_mul c)]
  simp only [Pi.sub_apply]
  rw [integral_sub hA (hB.const_mul b), integral_const_mul, integral_const_mul, hAB, hBC]
  dsimp only [b, c, sphereHessFactor]
  push_cast
  ring

private theorem solid_cross_sphereHess_zero {f g : Function3} {l k : ℕ}
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (hfl : ∀ (a : ℝ) x, f (a • x) = a ^ (l + 2) * f x)
    (hgk : ∀ (a : ℝ) x, g (a • x) = a ^ (k + 2) * g x) :
    (∫ n : Angle, dot3 (sphereHess f n.val) (crossMatrix n.val * sphereHess g n.val) ∂solid) = 0 := by
  have h2f : ContDiff ℝ 2 f := hf.of_le (by decide)
  have h2g : ContDiff ℝ 2 g := hg.of_le (by decide)
  let F (u w : Function3) (n : Angle) :=
    ∑ i, partialD u i n.val * ∑ j, crossMatrix n.val i j * partialD w j n.val
  let h : ℝ := ((l : ℝ) + 1) * ((k : ℝ) + 1)
  have hFcont {u w : Function3} (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 2 w) :
      Continuous (F u w) := by
    have hcross (i j : Axis) : Continuous (fun n : Angle => crossMatrix n.val i j) := by
      fin_cases i <;> fin_cases j <;> simp [crossMatrix] <;> fun_prop
    exact continuous_finsetSum _ fun i _ =>
      ((partialD_smooth (m := 1) hu i).continuous.comp continuous_subtype_val).mul
        (continuous_finsetSum _ fun j _ =>
          (hcross i j).mul ((partialD_smooth (m := 1) hw j).continuous.comp continuous_subtype_val))
  have hInt (i : Axis) : Integrable (F (partialD f i) (partialD g i)) solid :=
    integrable_solid_continuous (hFcont (partialD_smooth (m := 2) hf i) (partialD_smooth (m := 2) hg i))
  have hIntSum : Integrable (fun n => ∑ i : Axis, F (partialD f i) (partialD g i) n) solid :=
    integrable_finsetSum _ fun i _ => hInt i
  have hIntBase : Integrable (F f g) solid := integrable_solid_continuous (hFcont h2f h2g)
  have he (n : Angle) : dot3 (sphereHess f n.val) (crossMatrix n.val * sphereHess g n.val) =
      (∑ i : Axis, F (partialD f i) (partialD g i) n) - h * F f g n := by
    let A := cartesianHessian f n.val
    let B := cartesianHessian g n.val
    let C := crossMatrix n.val
    let v : Axis → ℝ := fun i => n.val i
    change dot3 (TTproject n.val A) (C * TTproject n.val B) = _
    rw [trace_cartesian_ttproject_cross _ (norm_angle n) _ _
      (cartesianHessian_symm h2f _) (cartesianHessian_symm h2g _)]
    have hTrace : (A * C * B).trace = ∑ i, F (partialD f i) (partialD g i) n := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_mul_apply, F, dotProduct,
        Matrix.mulVec, Matrix.transpose_apply, A, B, C, cartesianHessian, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      congr 1
      exact Finset.sum_congr rfl fun a _ => by rw [partialD_comm h2g a i]
    have hNormal : (A *ᵥ v) ⬝ᵥ (C *ᵥ (B *ᵥ v)) = h * F f g n := by
      change ((cartesianHessian f n.val).mulVec v) ⬝ᵥ
        (C *ᵥ (cartesianHessian g n.val).mulVec v) = _
      rw [hessian_normal_mul h2f hfl, hessian_normal_mul h2g hgk, Matrix.mulVec_smul,
        smul_dotProduct, dotProduct_smul]
      change _ = h * ((fun i => partialD f i n.val) ⬝ᵥ
        (C *ᵥ fun i => partialD g i n.val))
      simp only [smul_eq_mul, h]
      ring
    rw [hTrace, hNormal]
  rw [integral_congr_ae (.of_forall he), integral_sub hIntSum (hIntBase.const_mul h),
    integral_const_mul]
  have hSum (i : Axis) : (∫ n, F (partialD f i) (partialD g i) n ∂solid) = 0 :=
    solid_cross_gradient_zero (partialD_smooth (m := 2) hf i) (partialD_smooth (m := 2) hg i)
  have hBase : (∫ n, F f g n ∂solid) = 0 := solid_cross_gradient_zero h2f h2g
  rw [integral_finsetSum Finset.univ (fun i _ => hInt i), hBase]
  simp [hSum]

private def tensorScale (j : ModeIndex) : ℝ :=
  Real.sqrt (2 / (Null.angular j * (Null.angular j - 2)))

private theorem tensorHarmonic_of_polar (H : Harmonics) (j : ModeIndex) (hj : j.type = .polar)
    (n : Angle) : tensorHarmonic H j n.val = tensorScale j • sphereHess (H.atMode j) n.val := by
  simp [tensorHarmonic, hj, tensorScale]

private theorem tensorHarmonic_of_rotated (H : Harmonics) (j : ModeIndex) (hj : j.type ≠ .polar)
    (n : Angle) : tensorHarmonic H j n.val =
      tensorScale j • (crossMatrix n.val * sphereHess (H.atMode j) n.val) := by
  have hs : (crossMatrix n.val * sphereHess (H.atMode j) n.val).transpose =
      crossMatrix n.val * sphereHess (H.atMode j) n.val :=
    crossMatrix_ttproject_symm _ (norm_angle n) _ (cartesianHessian_symm (H.smooth _ _ 2) _)
  rw [tensorHarmonic]
  rw [ite_eq_right hj, hs]
  change tensorScale j • ((2 : ℝ)⁻¹ • (_ + _)) = _
  rw [← two_smul ℝ (crossMatrix n.val * sphereHess (H.atMode j) n.val)]
  simp only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), mul_one]

private theorem tensorScale_factor (i j : ModeIndex) {l : ℕ}
    (hi : i.degree = l + 2) (hj : j.degree = l + 2) :
    tensorScale i * tensorScale j * sphereHessFactor l l = 1 := by
  let D : ℝ := ((l : ℝ) + 1) * ((l : ℝ) + 2) * ((l : ℝ) + 3) * ((l : ℝ) + 4)
  have hD : 0 < D := by dsimp [D]; positivity
  have hden {m : ModeIndex} (hm : m.degree = l + 2) : Null.angular m * (Null.angular m - 2) = D := by
    simp only [Null.angular, hm, Nat.cast_add, Nat.cast_ofNat, D]
    ring
  have hF : sphereHessFactor l l = D / 2 := by
    dsimp [sphereHessFactor, D]
    ring
  rw [tensorScale, tensorScale, hden hi, hden hj, hF, ← pow_two,
    Real.sq_sqrt (by positivity)]
  field_simp

/-- The real polar and odd tensor modes are orthonormal for the solid-angle measure. -/
theorem tensorHarmonic_orthogonal (H : Harmonics) (i j : ModeIndex)
    (hi : i.type ≠ .scalar) (hj : j.type ≠ .scalar) :
    (∫ n : Angle, dot3 (tensorHarmonic H i n.val) (tensorHarmonic H j n.val) ∂solid) =
      if i.type = j.type ∧ i.degree = j.degree ∧ i.component.val = j.component.val then 1 else 0 := by
  let f := H.atMode i
  let g := H.atMode j
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (i.high hi)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (j.high hj)
  have hli : i.degree = l + 2 := by omega
  have hkj : j.degree = k + 2 := by omega
  have hf : ContDiff ℝ 3 f := H.smooth i.degree i.component 3
  have hg : ContDiff ℝ 3 g := H.smooth j.degree j.component 3
  have hfl (a : ℝ) (x : Space3) : f (a • x) = a ^ (l + 2) * f x := by
    rw [← hli]
    exact H.homogeneous _ _ _ _
  have hgk (a : ℝ) (x : Space3) : g (a • x) = a ^ (k + 2) * g x := by
    rw [← hkj]
    exact H.homogeneous _ _ _ _
  have hscalar : (∫ n : Angle, f n.val * g n.val ∂solid) =
      if i.degree = j.degree ∧ i.component.val = j.component.val then 1 else 0 :=
    H.orthogonal _ _ _ _
  have hsame : tensorScale i * tensorScale j *
      (∫ n : Angle, dot3 (sphereHess f n.val) (sphereHess g n.val) ∂solid) =
      if i.degree = j.degree ∧ i.component.val = j.component.val then 1 else 0 := by
    rw [solid_sphereHess_pair hf hg (H.harmonic _ _) (H.harmonic _ _) hfl hgk, hscalar]
    split_ifs with he
    · have hEq : k = l := by omega
      rw [hEq, mul_one]
      exact tensorScale_factor i j hli (hEq ▸ hkj)
    · simp
  by_cases hs : i.type = j.type
  · have he (n : Angle) :
        dot3 (tensorHarmonic H i n.val) (tensorHarmonic H j n.val) =
          tensorScale i * tensorScale j * dot3 (sphereHess f n.val) (sphereHess g n.val) := by
      by_cases hp : i.type = .polar
      · rw [tensorHarmonic_of_polar H i hp, tensorHarmonic_of_polar H j (hs.symm.trans hp),
          dot3_scale]
      · rw [tensorHarmonic_of_rotated H i hp,
          tensorHarmonic_of_rotated H j (fun hjp => hp (hs.trans hjp)),
          dot3_scale]
        simp only [sphereHess, dot3_crossMatrix_ttproject _ (norm_angle n)]
        rfl
    rw [integral_congr_ae (.of_forall he), integral_const_mul]
    simpa [hs] using hsame
  · rw [ite_eq_right (fun he => hs he.1)]
    by_cases hip : i.type = .polar
    · have hjp : j.type ≠ .polar := fun hjp => hs (hip.trans hjp.symm)
      have he (n : Angle) :
          dot3 (tensorHarmonic H i n.val) (tensorHarmonic H j n.val) =
            tensorScale i * tensorScale j *
              dot3 (sphereHess f n.val) (crossMatrix n.val * sphereHess g n.val) := by
        rw [tensorHarmonic_of_polar H i hip, tensorHarmonic_of_rotated H j hjp, dot3_scale]
      rw [integral_congr_ae (.of_forall he), integral_const_mul,
        solid_cross_sphereHess_zero hf hg hfl hgk, mul_zero]
    · have hjp : j.type = .polar := by
        cases hi' : i.type <;> cases hj' : j.type <;> simp_all
      have he (n : Angle) :
          dot3 (tensorHarmonic H i n.val) (tensorHarmonic H j n.val) =
            tensorScale j * tensorScale i *
              dot3 (sphereHess g n.val) (crossMatrix n.val * sphereHess f n.val) := by
        rw [dot3_comm, tensorHarmonic_of_polar H j hjp, tensorHarmonic_of_rotated H i hip,
          dot3_scale]
      rw [integral_congr_ae (.of_forall he), integral_const_mul,
        solid_cross_sphereHess_zero hg hf hgk hfl, mul_zero]

end QG.Scalar.Barriers
