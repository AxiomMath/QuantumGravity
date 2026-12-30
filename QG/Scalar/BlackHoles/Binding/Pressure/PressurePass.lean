import QG.ScalarModel.BlackHoles.Binding
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The two ordered pressure bounds of Volume V. The first event is an orthogonal
projection and the subsequent vacancy and label tests are contractions. The estimates are
on the full Hilbert norm, including a retained reference. -/

noncomputable section
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Binding

open QG.ScalarModel

section TwoVectors

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The ordered test on a selected vector, expressed using the auxiliary test
on the entire input and the norm left outside the first projection. -/
theorem ordered_pressure_of_orthogonal (K : E →L[ℂ] F) (hK : ‖K‖ ≤ 1)
    {y z : E} (horth : ⟪y, z⟫_ℂ = 0) :
    ‖K y‖ ≤ min ((‖K (y + z)‖ + ‖y + z‖) / 2) (‖K (y + z)‖ + ‖z‖) := by
  have hcontract (x : E) : ‖K x‖ ≤ ‖x‖ :=
    (K.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right hK (norm_nonneg x))
  have hsame : ‖y - z‖ = ‖y + z‖ := by
    have h₁ := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y z horth
    have h₂ := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) y (-z)
      (by rw [inner_neg_right, horth, neg_zero])
    rw [← sub_eq_add_neg, norm_neg] at h₂
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
    simpa only [pow_two] using h₂.trans h₁.symm
  apply le_min
  · have htwo : K (y + z) + K (y - z) = (2 : ℂ) • K y := by
      rw [map_add, map_sub, two_smul]
      abel
    have h := norm_add_le (K (y + z)) (K (y - z))
    rw [htwo, norm_smul] at h
    have h₂ : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h₂] at h
    have hc := (hcontract (y - z)).trans_eq hsame
    linarith
  · have he : K y = K (y + z) - K z := by simp
    calc
      _ = ‖K (y + z) - K z‖ := congrArg norm he
      _ ≤ ‖K (y + z)‖ + ‖K z‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add_right (hcontract z) _

theorem ordered_pressure_of_projection [CompleteSpace E] (P : E →L[ℂ] E)
    (hP : IsStarProjection P) (K : E →L[ℂ] F) (hK : ‖K‖ ≤ 1)
    (x : E) :
    ‖K (P x)‖ ≤ min ((‖K x‖ + ‖x‖) / 2)
      (‖K x‖ + Real.sqrt (‖x‖ ^ 2 - ‖P x‖ ^ 2)) := by
  have hP' : P (P x) = P x := congrArg (fun S : E →L[ℂ] E => S x) hP.isIdempotentElem.eq
  have ho : ⟪P x, x - P x⟫_ℂ = 0 := by
    rw [← P.adjoint_inner_right, hP.isSelfAdjoint.adjoint_eq, map_sub, hP', sub_self,
      inner_zero_right]
  have hs : P x + (x - P x) = x := by abel
  have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P x) (x - P x) ho
  rw [hs] at hnorm
  have hsq : Real.sqrt (‖x‖ ^ 2 - ‖P x‖ ^ 2) = ‖x - P x‖ := by
    simp only [pow_two]
    rw [hnorm, add_sub_cancel_left, Real.sqrt_mul_self (norm_nonneg _)]
  rw [hsq]
  simpa only [hs] using ordered_pressure_of_orthogonal K hK ho

/-- For a normalized input the bounds read exactly as bounds on square roots
of the joint and auxiliary probabilities. -/
theorem ordered_pressure_probability [CompleteSpace E] (P : E →L[ℂ] E)
    (hP : IsStarProjection P) (K : E →L[ℂ] F) (hK : ‖K‖ ≤ 1)
    (x : E) (hx : ‖x‖ = 1) :
    Real.sqrt (‖K (P x)‖ ^ 2) ≤
      min ((1 + Real.sqrt (‖K x‖ ^ 2)) / 2)
        (Real.sqrt (‖K x‖ ^ 2) + Real.sqrt (1 - ‖P x‖ ^ 2)) := by
  simp only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  simpa only [hx, one_pow, add_comm (‖K x‖) (1 : ℝ)] using
    ordered_pressure_of_projection P hP K hK x

end TwoVectors

section Families

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {ι : Type*}

/-- Apply a bounded field operator to every retained reference component. -/
def referenceOp (K : E →L[ℂ] F) (ι : Type*) :
    lp (fun _ : ι => E) 2 →L[ℂ] lp (fun _ : ι => F) 2 :=
  let K₀ : lp (fun _ : ι => E) 2 →ₗ[ℂ] lp (fun _ : ι => F) 2 := {
    toFun x := ⟨fun i => K (x i),
      Memℓp.mono ((lp.memℓp x).norm.const_mul ‖K‖) fun i => K.le_opNorm (x i)⟩
    map_add' x y := lp.ext (funext fun i => K.map_add (x i) (y i))
    map_smul' a x := lp.ext (funext fun i => K.map_smul a (x i)) }
  K₀.mkContinuous ‖K‖ fun x =>
    (lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (y := (‖K‖ : ℂ) • x) (fun i => by
        change ‖K (x i)‖ ≤ ‖(‖K‖ : ℂ) • x i‖
        simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg K)] using
          K.le_opNorm (x i))).trans_eq (by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg K)])

@[simp] theorem referenceOp_apply (K : E →L[ℂ] F) (x : lp (fun _ : ι => E) 2) (i : ι) :
    referenceOp K ι x i = K (x i) := rfl

theorem referenceOp_norm_le (K : E →L[ℂ] F) (ι : Type*) : ‖referenceOp K ι‖ ≤ ‖K‖ := by
  unfold referenceOp
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

theorem referenceOp_projection [CompleteSpace E] (P : E →L[ℂ] E) (hP : IsStarProjection P) (ι : Type*) :
    IsStarProjection (referenceOp P ι) := by
  refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ?_⟩
  · ext x i
    change P (P (x i)) = P (x i)
    exact congrArg (fun S : E →L[ℂ] E => S (x i)) hP.isIdempotentElem.eq
  · intro x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1
    funext i
    change ⟪P (x i), y i⟫_ℂ = ⟪x i, P (y i)⟫_ℂ
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP.isSelfAdjoint) (x i) (y i)

end Families

section NormalState

variable {E : Type} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The vector of square-root-weighted components of a normal state. -/
def densityReference (ρ : Density E) : lp (fun _ : ℕ => E) 2 :=
  ⟨ρ.vec, (memℓp_gen_iff (show 0 < (2 : ℝ≥0∞).toReal by norm_num)).mpr (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using ρ.trace_one.summable)⟩

omit [InnerProductSpace ℂ E] in
theorem densityReference_norm (ρ : Density E) : ‖densityReference ρ‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 2 ≠ 0)).mp
  have h := lp.norm_rpow_eq_tsum (show 0 < (2 : ℝ≥0∞).toReal by norm_num) (densityReference ρ)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, one_pow, densityReference,
    ρ.trace_one.tsum_eq] using h

theorem density_effect_norm_sq [CompleteSpace E] [CompleteSpace F] (ρ : Density E) (K : E →L[ℂ] F) :
    (ρ.read (K.adjoint.comp K)).re = ‖referenceOp K ℕ (densityReference ρ)‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
    (referenceOp K ℕ (densityReference ρ))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, referenceOp_apply] at h
  rw [h, Density.read]
  change (∑' i, ⟪ρ.vec i, K.adjoint (K (ρ.vec i))⟫_ℂ).re =
      ∑' i, ‖K (ρ.vec i)‖ ^ 2
  have he (i : ℕ) : ⟪ρ.vec i, K.adjoint (K (ρ.vec i))⟫_ℂ = (↑(‖K (ρ.vec i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [K.adjoint_inner_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      Complex.ofReal_pow]
  simp_rw [he]
  rw [← Complex.ofReal_tsum]
  rfl

/-- Volume V · Pressure pass bound on the density reached by any sequence of earlier
operations, with the original-summand test before the auxiliary tests. -/
theorem ordered_pressure_density [CompleteSpace E] [CompleteSpace F] (P : E →L[ℂ] E) (hP : IsStarProjection P)
    (K : E →L[ℂ] F) (hK : ‖K‖ ≤ 1) (ρ : Density E) :
    let A := K.comp P
    Real.sqrt (ρ.read (A.adjoint.comp A)).re ≤
      min ((1 + Real.sqrt (ρ.read (K.adjoint.comp K)).re) / 2)
        (Real.sqrt (ρ.read (K.adjoint.comp K)).re + Real.sqrt (1 - (ρ.read P).re)) := by
  dsimp only
  have hpp : P.adjoint.comp P = P := by
    rw [hP.isSelfAdjoint.adjoint_eq]
    exact hP.isIdempotentElem.eq
  have hcomp : referenceOp (K.comp P) ℕ (densityReference ρ) =
      referenceOp K ℕ (referenceOp P ℕ (densityReference ρ)) :=
    lp.ext (funext fun i => rfl)
  have hpR := density_effect_norm_sq ρ P
  rw [hpp] at hpR
  rw [density_effect_norm_sq, density_effect_norm_sq, hpR, hcomp]
  exact ordered_pressure_probability (referenceOp P ℕ) (referenceOp_projection P hP ℕ)
    (referenceOp K ℕ) ((referenceOp_norm_le K ℕ).trans hK) (densityReference ρ)
    (densityReference_norm ρ)

end NormalState

end QG.Scalar.Binding
