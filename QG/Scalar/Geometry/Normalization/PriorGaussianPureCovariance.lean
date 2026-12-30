import Mathlib.Analysis.Matrix.Order

/-! A positive covariance satisfying the finite-dimensional uncertainty
inequality dominates a pure covariance in vacuum units. -/

noncomputable section

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QG.Scalar.Geometry.PriorGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entrywise complexification of the real phase-space matrix. -/
def complexify : Matrix ι ι ℝ →+* Matrix ι ι ℂ :=
  Complex.ofRealHom.mapMatrix

private theorem complexify_apply (A : Matrix ι ι ℝ) (i j : ι) :
    complexify A i j = (A i j : ℂ) := rfl

private theorem transpose_complexify (A : Matrix ι ι ℝ) :
    (complexify A)ᵀ = complexify Aᵀ := rfl

private theorem conjTranspose_complexify (A : Matrix ι ι ℝ) :
    (complexify A)ᴴ = complexify Aᵀ := by
  ext i j
  simp [complexify_apply]

private theorem complexify_mulVec (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    complexify A *ᵥ (fun i => (x i : ℂ)) = fun i => ((A *ᵥ x) i : ℂ) := by
  ext i
  simp [Matrix.mulVec, dotProduct, complexify_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private theorem complexify_quadratic (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    (star (fun i => (x i : ℂ))) ⬝ᵥ (complexify A *ᵥ fun i => (x i : ℂ)) =
      ((star x ⬝ᵥ A *ᵥ x : ℝ) : ℂ) := by
  rw [complexify_mulVec]
  simp [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]

omit [Fintype ι] [DecidableEq ι] in
private theorem transpose_of_psd {A : Matrix ι ι ℝ} (hA : A.PosSemidef) : Aᵀ = A := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq

private theorem psd_of_complexify {A : Matrix ι ι ℝ} (hA : (complexify A).PosSemidef) :
    A.PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    exact Complex.ofReal_injective (by simpa [complexify_apply] using congrFun (congrFun hA.isHermitian.eq i) j)
  · intro x
    have h := hA.dotProduct_mulVec_nonneg (fun i => (x i : ℂ))
    rw [complexify_quadratic] at h
    exact_mod_cast h

/-- A real covariance satisfying the uncertainty inequality for a
nondegenerate skew form is positive definite. -/
theorem covariance_posDef_of_uncertainty {Q J : Matrix ι ι ℝ} (hJt : Jᵀ = -J) (hJ : IsUnit J)
    (hU : (complexify Q + Complex.I • complexify J).PosSemidef) : Q.PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · ext i j
    have h := congrArg Complex.re (congrFun (congrFun hU.isHermitian.eq i) j)
    simpa [complexify_apply, Complex.mul_re] using h
  · intro x hx
    let z : ι → ℂ := fun i => (x i : ℂ)
    have hSkew : star x ⬝ᵥ J *ᵥ x = 0 := by
      have h := dotProduct_transpose_mulVec J x x
      rw [hJt, neg_mulVec, dotProduct_neg] at h
      simpa only [star_trivial] using (show x ⬝ᵥ J *ᵥ x = 0 by linarith)
    have hRead : star z ⬝ᵥ ((complexify Q + Complex.I • complexify J) *ᵥ z) =
        ((star x ⬝ᵥ Q *ᵥ x : ℝ) : ℂ) := by
      rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul]
      change star z ⬝ᵥ (complexify Q *ᵥ z) + Complex.I • (star z ⬝ᵥ (complexify J *ᵥ z)) = _
      rw [complexify_quadratic, complexify_quadratic, hSkew]
      simp
    have hNonneg := hU.dotProduct_mulVec_nonneg z
    rw [hRead] at hNonneg
    refine lt_of_le_of_ne' (by exact_mod_cast hNonneg) fun hZero => hx ?_
    have hNull : (complexify Q + Complex.I • complexify J) *ᵥ z = 0 :=
      hU.dotProduct_mulVec_zero_iff.mp (by rw [hRead, hZero, Complex.ofReal_zero])
    have hJx : J *ᵥ x = 0 := by
      rw [add_mulVec, smul_mulVec, complexify_mulVec, complexify_mulVec] at hNull
      ext i
      have h := congrArg Complex.im (congrFun hNull i)
      simpa [Complex.mul_im] using h
    exact mulVec_injective_of_isUnit hJ (hJx.trans (mulVec_zero J).symm)

private theorem skew_square_le_one {K : Matrix ι ι ℝ} (hK : Kᵀ = -K)
    (h : (1 + Complex.I • complexify K).PosSemidef) : -(K * K) ≤ 1 := by
  let B := Complex.I • complexify K
  have hp : (1 + B).PosSemidef := h
  have hm : (1 - B).PosSemidef := by
    simpa only [B, transpose_add, transpose_one, transpose_smul, transpose_complexify, hK,
      map_neg, smul_neg, ← sub_eq_add_neg] using hp.transpose
  have hcomm : Commute (1 - B) (1 + B) := (Commute.one_right (1 - B)).add_right
    ((Commute.one_left B).sub_left (Commute.refl B))
  have hprod := (hcomm.mul_nonneg hm.nonneg hp.nonneg).posSemidef
  have hB : B * B = -(complexify (K * K)) := by
    simp [B, smul_smul, Complex.I_mul_I]
  have he : (1 - B) * (1 + B) = complexify (1 - -(K * K)) := by
    rw [show (1 - B) * (1 + B) = 1 - B * B by noncomm_ring, hB, map_sub, map_one, map_neg]
  exact psd_of_complexify (he ▸ hprod)

private theorem sqrt_psd (A : Matrix ι ι ℝ) : (CFC.sqrt A).PosSemidef :=
  (CFC.sqrt_nonneg A).posSemidef

private theorem sqrt_le_one {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (h : A ≤ 1) : CFC.sqrt A ≤ 1 := by
  have h' : A ≤ algebraMap ℝ (Matrix ι ι ℝ) 1 := by simpa only [map_one] using h
  rw [CFC.sqrt_eq_real_sqrt A hA.nonneg, cfcₙ_eq_cfc, ← map_one (algebraMap ℝ (Matrix ι ι ℝ))]
  apply (cfc_le_algebraMap_iff Real.sqrt 1 A (ha := hA.isHermitian)).mpr
  intro x hx
  exact Real.sqrt_le_one.mpr ((le_algebraMap_iff_spectrum_le (ha := hA.isHermitian)).mp h' x hx)

private theorem psd_sqrt_commute {A B : Matrix ι ι ℝ} (h : Commute A B) :
    Commute (CFC.sqrt A) B := by
  rw [CFC.sqrt_eq_cfc]
  exact h.cfc_nnreal _

private theorem sandwich_cancel (A B : Matrix ι ι ℝ) (hA : IsUnit A) :
    A * (A⁻¹ * B * A⁻¹) * A = B := by
  have hl := A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA)
  have hr := A.nonsing_inv_mul (A.isUnit_iff_isUnit_det.mp hA)
  calc
    _ = (A * A⁻¹) * B * (A⁻¹ * A) := by noncomm_ring
    _ = B := by rw [hl, hr, one_mul, mul_one]

/-- The pure covariance obtained from the absolute value of the
symplectic matrix in covariance-normalized coordinates. -/
def pureCovariance (Q J : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  let R := CFC.sqrt Q
  let K := R⁻¹ * J * R⁻¹
  R * CFC.sqrt (-(K * K)) * R

/-- For vacuum covariance the pure covariance is exactly the identity. -/
theorem pureCovariance_one (J : Matrix ι ι ℝ) (hJ : J * J = -1) : pureCovariance 1 J = 1 := by
  simp [pureCovariance, CFC.sqrt_one, hJ]

/-- A Gaussian with covariance `Q` in vacuum units can be formed from a
pure covariance and an independent positive classical covariance. -/
theorem pureCovariance_spec {Q J : Matrix ι ι ℝ} (hQ : Q.PosDef)
    (hJt : Jᵀ = -J) (hJ : J * J = -1)
    (hU : (complexify Q + Complex.I • complexify J).PosSemidef) :
    let P := pureCovariance Q J
    P.PosDef ∧ P * J * P = J ∧ (Q - P).PosSemidef := by
  let R := CFC.sqrt Q
  let V := R⁻¹
  let K := V * J * V
  let S := CFC.sqrt (-(K * K))
  have hRt : Rᵀ = R := transpose_of_psd (sqrt_psd Q)
  have hVt : Vᵀ = V := by rw [show V = R⁻¹ from rfl, Matrix.transpose_nonsing_inv, hRt]
  have hQsq : R * R = Q := CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg
  have hRu : IsUnit R := (CFC.isUnit_sqrt_iff Q hQ.posSemidef.nonneg).mpr hQ.isUnit
  have hVu : IsUnit V := by rwa [show V = R⁻¹ from rfl, Matrix.isUnit_nonsing_inv_iff]
  have hRV : R * V = 1 := R.mul_nonsing_inv (R.isUnit_iff_isUnit_det.mp hRu)
  have hVR : V * R = 1 := R.nonsing_inv_mul (R.isUnit_iff_isUnit_det.mp hRu)
  have hKt : Kᵀ = -K := by simp [K, transpose_mul, hVt, hJt, Matrix.mul_assoc]
  have hJu : IsUnit J := IsUnit.of_mul_eq_one (-J) (by simp [hJ])
  have hKu : IsUnit K := (hVu.mul hJu).mul hVu
  have hKpos : (-(K * K)).PosSemidef := by
    have hStar : Kᴴ = -K := by simpa only [conjTranspose_eq_transpose_of_trivial] using hKt
    simpa only [hStar, neg_mul] using posSemidef_conjTranspose_mul_self K
  have hSsq : S * S = -(K * K) := CFC.sqrt_mul_sqrt_self _ hKpos.nonneg
  have hSpos : S.PosSemidef := sqrt_psd _
  have hSu : IsUnit S := (CFC.isUnit_sqrt_iff _ hKpos.nonneg).mpr (hKu.mul hKu).neg
  have hSk : Commute S K := psd_sqrt_commute ((Commute.refl K |>.mul_left (Commute.refl K)).neg_left)
  have hUc : (1 + Complex.I • complexify K).PosSemidef := by
    have h := hU.conjTranspose_mul_mul_same (complexify V)
    have hVQV : V * Q * V = 1 := by
      rw [← hQsq, ← Matrix.mul_assoc V R R, hVR, one_mul, hRV]
    rw [conjTranspose_complexify, hVt, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      ← map_mul, ← map_mul, hVQV, map_one, ← map_mul, ← map_mul] at h
    exact h
  have hSle : S ≤ 1 := sqrt_le_one hKpos (skew_square_le_one hKt hUc)
  have hRR : R * S * R = pureCovariance Q J := rfl
  have hJK : K * (R * J * R) = -1 := by
    calc
      _ = V * J * (V * R) * J * R := by rw [show K = V * J * V from rfl]; noncomm_ring
      _ = -1 := by rw [hVR, mul_one, Matrix.mul_assoc V J J, hJ, mul_neg, mul_one, neg_mul, hVR]
  have hInner : S * (R * J * R) * S = K := by
    apply hKu.mul_left_cancel
    calc
      _ = (K * S) * (R * J * R) * S := by noncomm_ring
      _ = S * (K * (R * J * R)) * S := by rw [← hSk.eq]; noncomm_ring
      _ = K * K := by rw [hJK, mul_neg, mul_one, neg_mul, hSsq, neg_neg]
  dsimp only
  rw [← hRR]
  refine ⟨?_, ?_, ?_⟩
  · have h := hSpos.conjTranspose_mul_mul_same R
    have hRstar : Rᴴ = R := (sqrt_psd Q).isHermitian.eq
    rw [hRstar] at h
    exact h.posDef_iff_isUnit.mpr ((hRu.mul hSu).mul hRu)
  · calc
      _ = R * (S * (R * J * R) * S) * R := by noncomm_ring
      _ = J := by rw [hInner]; exact sandwich_cancel R J hRu
  · have h := (Matrix.le_iff.mp hSle).conjTranspose_mul_mul_same R
    rw [(sqrt_psd Q).isHermitian.eq, mul_sub, sub_mul, mul_one, hQsq] at h
    exact h

/-- The positive square root of a pure covariance is a symplectic matrix. -/
theorem symplectic_sqrt_of_pure {P J : Matrix ι ι ℝ} (hP : P.PosDef)
    (hJt : Jᵀ = -J) (hJ : J * J = -1) (hPure : P * J * P = J) :
    let T := CFC.sqrt P
    Tᵀ * J * T = J ∧ Tᵀ * T = P := by
  let T := CFC.sqrt P
  let U := J * T * (-J)
  have hTpsd : T.PosSemidef := sqrt_psd P
  have hTt : Tᵀ = T := transpose_of_psd hTpsd
  have hT : T * T = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hTi : IsUnit T := (CFC.isUnit_sqrt_iff P hP.posSemidef.nonneg).mpr hP.isUnit
  have hJi : -J * J = 1 := by rw [neg_mul, hJ, neg_neg]
  have hJstar : Jᴴ = -J := (conjTranspose_eq_transpose_of_trivial J).trans hJt
  have hUpos : U.PosSemidef := by
    have h := hTpsd.mul_mul_conjTranspose_same J
    rwa [hJstar] at h
  have hPinv : P⁻¹ = J * P * (-J) := by
    apply inv_eq_right_inv
    calc
      P * (J * P * (-J)) = (P * J * P) * (-J) := by noncomm_ring
      _ = 1 := by rw [hPure, mul_neg, hJ, neg_neg]
  have hUsq : U * U = P⁻¹ := by
    calc
      _ = J * T * ((-J) * J) * T * (-J) := by rw [show U = J * T * (-J) from rfl]; noncomm_ring
      _ = P⁻¹ := by rw [hJi, mul_one, Matrix.mul_assoc J T T, hT, ← hPinv]
  have hTU : T⁻¹ = U := hP.posSemidef.inv_sqrt.trans (CFC.sqrt_unique hUsq hUpos.nonneg)
  have hOne : T * U = 1 := by rw [← hTU, T.mul_nonsing_inv (T.isUnit_iff_isUnit_det.mp hTi)]
  dsimp only
  rw [hTt, hT]
  refine ⟨?_, rfl⟩
  calc
    T * J * T = (T * J * T) * ((-J) * J) := by rw [hJi, mul_one]
    _ = (T * U) * J := by rw [show U = J * T * (-J) from rfl]; noncomm_ring
    _ = J := by rw [hOne, one_mul]

/-- A covariance in vacuum units is the quadratic form of a symplectic
change of variables plus a positive semidefinite classical covariance. -/
theorem covariance_symplectic_decomposition {Q J : Matrix ι ι ℝ} (hQ : Q.PosDef)
    (hJt : Jᵀ = -J) (hJ : J * J = -1)
    (hU : (complexify Q + Complex.I • complexify J).PosSemidef) :
    let T := CFC.sqrt (pureCovariance Q J)
    Tᵀ * J * T = J ∧ (Q - Tᵀ * T).PosSemidef := by
  obtain ⟨hP, hPure, hResidual⟩ := pureCovariance_spec hQ hJt hJ hU
  obtain ⟨hT, hSquare⟩ := symplectic_sqrt_of_pure hP hJt hJ hPure
  exact ⟨hT, hSquare.symm ▸ hResidual⟩

end QG.Scalar.Geometry.PriorGaussian
