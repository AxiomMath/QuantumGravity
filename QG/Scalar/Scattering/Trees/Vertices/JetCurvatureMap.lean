import QG.Scalar.Scattering.Trees.Vertices.JetCurvature

/-! Ring evaluation and derivative scaling of the curvature and scalar jets. -/

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι K L : Type} [DecidableEq ι]

section Semirings

variable [Semiring K] [Semiring L]

theorem map_jetMul (F : K →+* L) (f g : Finset ι → K) (A : Finset ι) :
    F (jetMul f g A) = jetMul (fun B => F (f B)) (fun B => F (g B)) A := by
  simp only [jetMul, map_sum, map_mul]

omit [DecidableEq ι] in
theorem map_jetD (F : K →+* L) (d : Finset ι → Index → K) (i : Index)
    (f : Finset ι → K) (A : Finset ι) :
    F (jetD d i f A) = jetD (fun B j => F (d B j)) i (fun B => F (f B)) A :=
  map_mul F _ _

end Semirings

section Rings

variable [CommRing K] [CommRing L]

theorem map_jetChristoffel (F : K →+* L) (half : K) (d : Finset ι → Index → K)
    (g h : Finset ι → Matrix Index Index K) (a i j : Index) (A : Finset ι) :
    F (jetChristoffel half d g h a i j A) =
      jetChristoffel (F half) (fun B k => F (d B k))
        (fun B => F.mapMatrix (g B)) (fun B => F.mapMatrix (h B)) a i j A := by
  simp only [jetChristoffel, map_mul, map_sum, map_jetMul, map_add, map_sub, map_jetD,
    RingHom.mapMatrix_apply, Matrix.map_apply]

theorem map_jetRicci (F : K →+* L) (d : Finset ι → Index → K)
    (Γ : Index → Index → Index → Finset ι → K) (A : Finset ι) :
    F.mapMatrix (jetRicci d Γ A) =
      jetRicci (fun B k => F (d B k)) (fun a i j B => F (Γ a i j B)) A := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, jetRicci, Matrix.of_apply,
    map_sum, map_add, map_sub, map_jetD, map_jetMul]

theorem map_jetGradProduct (F : K →+* L) (d : Finset ι → Index → K)
    (φ : Finset ι → K) (A : Finset ι) :
    F.mapMatrix (jetGradProduct d φ A) =
      jetGradProduct (fun B k => F (d B k)) (fun B => F (φ B)) A := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, jetGradProduct, Matrix.of_apply,
    map_jetMul, map_jetD]

theorem map_jetBox (F : K →+* L) (d : Finset ι → Index → K) (h : Finset ι → Matrix Index Index K)
    (Γ : Index → Index → Index → Finset ι → K) (φ : Finset ι → K) (A : Finset ι) :
    F (jetBox d h Γ φ A) =
      jetBox (fun B k => F (d B k)) (fun B => F.mapMatrix (h B))
        (fun a i j B => F (Γ a i j B)) (fun B => F (φ B)) A := by
  simp only [jetBox, map_sum, map_jetMul, map_sub, map_jetD, RingHom.mapMatrix_apply,
    Matrix.map_apply]

end Rings

section Scaling

variable [CommRing K]

private theorem jetMul_scale_left (z : K) (f g : Finset ι → K) (A : Finset ι) :
    jetMul (fun B => z * f B) g A = z * jetMul f g A := by
  simp only [jetMul, Finset.mul_sum, mul_assoc]

private theorem jetMul_scale_right (z : K) (f g : Finset ι → K) (A : Finset ι) :
    jetMul f (fun B => z * g B) A = z * jetMul f g A := by
  simp only [jetMul, Finset.mul_sum, mul_left_comm z]

private theorem jetMul_scale_both (z : K) (f g : Finset ι → K) (A : Finset ι) :
    jetMul (fun B => z * f B) (fun B => z * g B) A = z ^ 2 * jetMul f g A := by
  rw [jetMul_scale_left, jetMul_scale_right, ← mul_assoc, ← pow_two]

omit [DecidableEq ι] in
private theorem jetD_scale_d (z : K) (d : Finset ι → Index → K) (i : Index)
    (f : Finset ι → K) (A : Finset ι) :
    jetD (fun B k => z * d B k) i f A = z * jetD d i f A := by
  simp only [jetD, mul_assoc]

omit [DecidableEq ι] in
private theorem jetD_scale_both (z : K) (d : Finset ι → Index → K) (i : Index)
    (f : Finset ι → K) (A : Finset ι) :
    jetD (fun B k => z * d B k) i (fun B => z * f B) A = z ^ 2 * jetD d i f A := by
  simp only [jetD, mul_mul_mul_comm, pow_two]

/-- The Christoffel recurrence is linear in the derivative multiplier. -/
theorem jetChristoffel_scale (z half : K) (d : Finset ι → Index → K)
    (g h : Finset ι → Matrix Index Index K) (a i j : Index) (A : Finset ι) :
    jetChristoffel half (fun B k => z * d B k) g h a i j A =
      z * jetChristoffel half d g h a i j A := by
  simp only [jetChristoffel, jetD_scale_d, ← mul_add, ← mul_sub, jetMul_scale_right, ← Finset.mul_sum]
  rw [mul_left_comm]

/-- Scaling the derivatives and the Christoffel coefficients together scales Ricci quadratically. -/
theorem jetRicci_scale (z : K) (d : Finset ι → Index → K)
    (Γ : Index → Index → Index → Finset ι → K) (A : Finset ι) :
    jetRicci (fun B k => z * d B k) (fun a i j B => z * Γ a i j B) A = z ^ 2 • jetRicci d Γ A := by
  ext i j
  simp only [jetRicci, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, jetD_scale_both,
    jetMul_scale_both, ← mul_sub, ← Finset.mul_sum, ← mul_add]

/-- The scalar gradient product is quadratic in the derivative multiplier. -/
theorem jetGradProduct_scale (z : K) (d : Finset ι → Index → K)
    (φ : Finset ι → K) (A : Finset ι) :
    jetGradProduct (fun B k => z * d B k) φ A = z ^ 2 • jetGradProduct d φ A := by
  ext i j
  have hD (k : Index) : jetD (fun B l => z * d B l) k φ = fun B => z * jetD d k φ B :=
    funext (jetD_scale_d z d k φ)
  simp only [jetGradProduct, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hD, jetMul_scale_both]

/-- Scaling the derivatives and the Christoffel coefficients together scales the wave
operator quadratically. -/
theorem jetBox_scale (z : K) (d : Finset ι → Index → K) (h : Finset ι → Matrix Index Index K)
    (Γ : Index → Index → Index → Finset ι → K) (φ : Finset ι → K) (A : Finset ι) :
    jetBox (fun B k => z * d B k) h (fun a i j B => z * Γ a i j B) φ A = z ^ 2 * jetBox d h Γ φ A := by
  have hD (k : Index) : jetD (fun B l => z * d B l) k φ = fun B => z * jetD d k φ B :=
    funext (jetD_scale_d z d k φ)
  simp only [jetBox, hD, jetD_scale_both, jetMul_scale_both, ← Finset.mul_sum, ← mul_sub]
  simp only [jetMul_scale_right, ← Finset.mul_sum]

end Scaling

theorem jetRicci_scale_I (d : Finset ι → Index → ℂ)
    (Γ : Index → Index → Index → Finset ι → ℂ) (A : Finset ι) :
    jetRicci (fun B k => Complex.I * d B k) (fun a i j B => Complex.I * Γ a i j B) A =
      -jetRicci d Γ A := by
  simpa only [Complex.I_sq, neg_one_smul] using jetRicci_scale Complex.I d Γ A

theorem jetGradProduct_scale_I (d : Finset ι → Index → ℂ) (φ : Finset ι → ℂ) (A : Finset ι) :
    jetGradProduct (fun B k => Complex.I * d B k) φ A = -jetGradProduct d φ A := by
  simpa only [Complex.I_sq, neg_one_smul] using jetGradProduct_scale Complex.I d φ A

theorem jetBox_scale_I (d : Finset ι → Index → ℂ) (h : Finset ι → Matrix Index Index ℂ)
    (Γ : Index → Index → Index → Finset ι → ℂ) (φ : Finset ι → ℂ) (A : Finset ι) :
    jetBox (fun B k => Complex.I * d B k) h (fun a i j B => Complex.I * Γ a i j B) φ A =
      -jetBox d h Γ φ A := by
  simpa only [Complex.I_sq, neg_one_mul] using jetBox_scale Complex.I d h Γ φ A

end QG.Scalar.Scattering
