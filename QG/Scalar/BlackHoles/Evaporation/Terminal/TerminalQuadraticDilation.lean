import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticGenerator
import QG.Scalar.Laboratory.Resets.ResetCoordinateShear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! The strong derivative of the finite, Jacobian-normalized adjoint dilation. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace LineDeriv SchwartzMap Topology

namespace QG.Scalar.Evaporation.TerminalQuadraticDilation

open ScalarModel Oscillator Recognition QG.Scalar.Laboratory QG.Scalar.Geometry.PriorGaussian
open QG.Scalar.Evaporation.TerminalQuadraticGenerator

open private jacobian jacobian_pos quasiMeasurePreserving_change
  from QG.Scalar.Geometry.Normalization.PriorGaussianLinearChange

variable {n : ℕ}

private abbrev Change (n : ℕ) := Coord n ≃L[ℝ] Coord n
private abbrev PositionMap (n : ℕ) := Coord n →L[ℝ] Coord n
private abbrev Wave (n : ℕ) := 𝓢(Coord n, ℂ)

/-- The positive square root of the absolute coordinate determinant. -/
def density (A : Change n) : ℝ := Real.sqrt (jacobian A)

/-- The inverse of the literal pullback is the pullback by the inverse
coordinate map, with its reciprocal half-density. -/
theorem linearChange_symm (A : Change n) : (linearChange A).symm = linearChange A.symm := by
  apply LinearIsometryEquiv.ext
  intro u
  apply (linearChange A).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  have h := (quasiMeasurePreserving_change A).ae (linearChange_apply A.symm u)
  have hd : jacobian A.symm = (jacobian A)⁻¹ := by
    simp [jacobian, LinearEquiv.det_coe_symm]
  have hs : (Real.sqrt (jacobian A) : ℂ) * Real.sqrt (jacobian A.symm) = 1 := by
    rw [hd, Real.sqrt_inv, Complex.ofReal_inv, mul_inv_cancel₀
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (jacobian_pos A)).ne')]
  filter_upwards [linearChange_apply A (linearChange A.symm u), h] with q h₁ h₂
  rw [h₁, show linearChange A.symm u (A q) =
    (Real.sqrt (jacobian A.symm) : ℂ) * u (A.symm (A q)) from h₂,
    A.symm_apply_apply, ← mul_assoc, hs, one_mul]

private abbrev axis (j : Fin n) : Coord n := EuclideanSpace.single j 1

/-- The differential of the half-density pullback in the fixed input
coordinates. The scalar is the logarithmic half-density derivative. -/
def dilationGenerator (a : ℝ) (T : PositionMap n) (f : Wave n) : Wave n :=
  (a : ℂ) • f + ∑ i : Fin n, ∑ j : Fin n,
    (T (axis i) j : ℂ) • schwartzCanonical (1 / 2) (.inl i) (∂_{axis j} f)

private theorem coordinates_sum (q : Coord n) : ∑ i : Fin n, q i • axis i = q := by
  simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr q

theorem dilationGenerator_apply (a : ℝ) (T : PositionMap n) (f : Wave n) (q : Coord n) :
    dilationGenerator a T f q = (a : ℂ) * f q + fderiv ℝ (⇑f) q (T q) := by
  have hCoord (i : Fin n) : fderiv ℝ (⇑f) q (T (axis i)) =
      ∑ j : Fin n, (T (axis i) j) • fderiv ℝ (⇑f) q (axis j) := by
    conv_lhs => rw [← coordinates_sum (T (axis i))]
    simp only [map_sum, map_smul]
  have hCol : fderiv ℝ (⇑f) q (T q) =
      ∑ i : Fin n, q i • ∑ j : Fin n, (T (axis i) j) • fderiv ℝ (⇑f) q (axis j) := by
    calc
      _ = fderiv ℝ (⇑f) q (T (∑ i : Fin n, q i • axis i)) := by rw [coordinates_sum]
      _ = _ := by simp only [map_sum, map_smul, hCoord]
  rw [hCol]
  simp only [dilationGenerator, add_apply, smul_apply,
    sum_apply, schwartzCanonical_apply, canonical,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, Complex.real_smul, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem pullback_toLp (A : Change n) (f : Wave n) :
    (resetConfigurationSchwartz A f).toLp 2 volume = linearChange A (f.toLp 2 volume) :=
  resetConfigurationSchwartz_toLp A f

private theorem pullback_apply (A : Change n) (f : Wave n) (q : Coord n) :
    resetConfigurationSchwartz A f q = (density A : ℂ) * f (A q) := rfl

private theorem pullback_point_deriv {A : ℝ → Change n} {D : ℝ → PositionMap n} {a : ℝ → ℝ}
    {s : Set ℝ} {t : ℝ}
    (hA : HasDerivWithinAt (fun r => (A r).toContinuousLinearMap) (D t) s t)
    (hDensity : HasDerivWithinAt (fun r => density (A r)) (density (A t) * a t) s t)
    (f : Wave n) (q : Coord n) :
    HasDerivWithinAt (fun r => resetConfigurationSchwartz (A r) f q)
      (resetConfigurationSchwartz (A t)
        (dilationGenerator (a t) ((D t).comp (A t).symm.toContinuousLinearMap) f) q) s t := by
  have hApply : HasDerivWithinAt (fun r => A r q) (D t q) s t := by
    have h := hA.clm_apply (hasDerivWithinAt_const t s q)
    rw [map_zero, add_zero] at h
    exact h
  have hChain : HasDerivWithinAt (fun r => f (A r q))
      (fderiv ℝ (⇑f) (A t q) (D t q)) s t :=
    (f.hasFDerivAt (A t q)).comp_hasDerivWithinAt t hApply
  convert hDensity.ofReal_comp.mul hChain using 1
  · rfl
  · rw [pullback_apply, dilationGenerator_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, Complex.ofReal_mul]
    ring

private theorem schwartz_pullback_decay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : 𝓢(Coord n, E)) (k : ℕ) (R : ℝ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Change n, ‖A.symm.toContinuousLinearMap‖ ≤ R → ∀ q,
      (1 + ‖q‖) ^ k * ‖f (A q)‖ ≤ C := by
  let C := R ^ k *
    (2 ^ k * ((Finset.Iic (k, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f)
  refine ⟨C, by dsimp [C]; positivity, fun A hA q => ?_⟩
  have hEq : (A.symm.toContinuousLinearMap) (A q) = q := A.symm_apply_apply q
  have hq : ‖q‖ ≤ R * ‖A q‖ := by
    calc
      ‖q‖ = ‖(A.symm.toContinuousLinearMap) (A q)‖ := congrArg norm hEq.symm
      _ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖A q‖ :=
        (A.symm.toContinuousLinearMap).le_opNorm _
      _ ≤ R * ‖A q‖ := mul_le_mul_of_nonneg_right hA (norm_nonneg _)
  have hScale : 1 + ‖q‖ ≤ R * (1 + ‖A q‖) := by linarith
  calc
    _ ≤ (R * (1 + ‖A q‖)) ^ k * ‖f (A q)‖ := by gcongr
    _ ≤ C := by
      rw [mul_pow, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [norm_iteratedFDeriv_zero] using
        (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0))
          (le_refl k) (le_refl 0) f (A q))

private theorem pullback_deriv_decay (f : Wave n) (k : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Change n) (D : PositionMap n) (a : ℝ),
      ‖A.symm.toContinuousLinearMap‖ ≤ R → |density A| ≤ R → ‖D‖ ≤ R → |a| ≤ R → ∀ q,
      (1 + ‖q‖) ^ k * ‖resetConfigurationSchwartz A
        (dilationGenerator a (D.comp A.symm.toContinuousLinearMap) f) q‖ ≤ C := by
  obtain ⟨C₀, hC₀, h₀⟩ := schwartz_pullback_decay f k R hR
  obtain ⟨C₁, hC₁, h₁⟩ := schwartz_pullback_decay (SchwartzMap.fderivCLM ℝ (Coord n) ℂ f) (k+1) R hR
  refine ⟨R ^ 2 * (C₀ + C₁), by positivity, fun A D a hA hd hD ha q => ?_⟩
  let w := (1 + ‖q‖) ^ k
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hderiv (u : Coord n) : ‖fderiv ℝ (⇑f) (A q) u‖ ≤ ‖fderiv ℝ (⇑f) (A q)‖ * ‖u‖ :=
    (fderiv ℝ (⇑f) (A q)).le_opNorm u
  have hgrad : w * (1 + ‖q‖) * ‖fderiv ℝ (⇑f) (A q)‖ ≤ C₁ := by
    simpa only [w, pow_succ, SchwartzMap.fderivCLM_apply] using h₁ A hA q
  have hdq : ‖D q‖ ≤ R * (1 + ‖q‖) := by
    exact (D.le_opNorm q).trans (mul_le_mul hD (le_add_of_nonneg_left zero_le_one)
      (norm_nonneg _) (zero_le_one.trans hR))
  rw [pullback_apply, dilationGenerator_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  calc
    _ ≤ w * (R * (R * ‖f (A q)‖ + ‖fderiv ℝ (⇑f) (A q)‖ * (R * (1 + ‖q‖)))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul hd ?_ (norm_nonneg _) (zero_le_one.trans hR)) hw
      refine (norm_add_le _ _).trans (add_le_add ?_ ((hderiv _).trans ?_))
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_left hdq (norm_nonneg _)
    _ = R ^ 2 * (w * ‖f (A q)‖ + w * (1 + ‖q‖) * ‖fderiv ℝ (⇑f) (A q)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (h₀ A hA q) hgrad) (sq_nonneg _)

set_option maxHeartbeats 500000 in
/-- Strong within-set derivative of the adjoint of the literal dilation.
The bounds on the closed interval may be chosen from the finite matrix path.
The derivative is the same normalized pullback of the fixed-input generator. -/
theorem adjoint_dilation_hasDerivWithinAt {s : Set ℝ} (hs : Convex ℝ s)
    (A : ℝ → Change n) (D : ℝ → PositionMap n) (a : ℝ → ℝ)
    (hA : ∀ t ∈ s, HasDerivWithinAt (fun r => (A r).toContinuousLinearMap) (D t) s t)
    (hDensity : ∀ t ∈ s, HasDerivWithinAt (fun r => density (A r)) (density (A t) * a t) s t)
    {R : ℝ} (hR : 1 ≤ R)
    (hBound : ∀ t ∈ s, ‖(A t).symm.toContinuousLinearMap‖ ≤ R ∧ |density (A t)| ≤ R ∧
      ‖D t‖ ≤ R ∧ |a t| ≤ R)
    (f : Wave n) (t : ℝ) (ht : t ∈ s) :
    HasDerivWithinAt (fun r => (linearChange (A r).symm).symm (f.toLp 2 volume))
      (linearChange (A t) ((dilationGenerator (a t)
        ((D t).comp (A t).symm.toContinuousLinearMap) f).toLp 2 volume)) s t := by
  let F (r : ℝ) := resetConfigurationSchwartz (A r) f
  let G (r : ℝ) := resetConfigurationSchwartz (A r)
    (dilationGenerator (a r) ((D r).comp (A r).symm.toContinuousLinearMap) f)
  let S (r : ℝ) := (r - t)⁻¹ • (F r - F t)
  have hPoint (r : ℝ) (hr : r ∈ s) (q : Coord n) :
      HasDerivWithinAt (fun z => F z q) (G r q) s r :=
    pullback_point_deriv (hA r hr) (hDensity r hr) f q
  have hEval (r : ℝ) : (S r).toLp 2 volume = slope (fun z => (F z).toLp 2 volume) t r := by
    rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℝ)]
    simp only [S, map_smul, map_sub, SchwartzMap.toLpCLM_apply, slope_def_module]
  simp only [linearChange_symm, ContinuousLinearEquiv.symm_symm, ← pullback_toLp]
  change HasDerivWithinAt (fun r => (F r).toLp 2 volume) ((G t).toLp 2 volume) s t
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let l := 𝓝[s \ {t}] t
  change Tendsto (fun r => slope (fun z => (F z).toLp 2 volume) t r) l (𝓝 ((G t).toLp 2 volume))
  simp_rw [← hEval]
  have hGT : sqRep volume (G t) = (G t).toLp 2 volume := sqRepEq ((G t).memLp 2 volume)
  rw [← hGT]
  have hS (r : ℝ) : sqRep volume (S r) = (S r).toLp 2 volume := sqRepEq ((S r).memLp 2 volume)
  simp_rw [← hS]
  obtain ⟨k, hk⟩ := Measure.HasTemperateGrowth.exists_integrable (μ := (volume : Measure (Coord n)))
  let w (q : Coord n) : ℝ := ((1 + ‖q‖) ^ k)⁻¹
  have hw : Integrable w volume := by
    convert hk using 1
    funext q
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  obtain ⟨C, hC, hdec⟩ := pullback_deriv_decay f k hR
  have hG (r : ℝ) (hr : r ∈ s) (q : Coord n) : ‖G r q‖ ≤ C * w q := by
    obtain ⟨hInv, hd, hD, ha⟩ := hBound r hr
    change ‖G r q‖ ≤ C / (1 + ‖q‖) ^ k
    exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hdec _ _ _ hInv hd hD ha q)
  apply sqDominated (fun r => (S r).memLp 2 volume) ((G t).memLp 2 volume)
    (b := fun q => (2 * C) ^ 2 * w q) (hw.const_mul _)
  · filter_upwards [self_mem_nhdsWithin (s := s \ {t}) (a := t)] with r hr
    apply ae_of_all
    intro q
    have hdist := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (fun z hz => hPoint z hz q)
      (fun z hz => hG z hz q) ht hr.1
    have hr' : r - t ≠ 0 := sub_ne_zero.mpr hr.2
    have hquot : ‖S r q‖ ≤ C * w q := by
      simp only [S, smul_apply, sub_apply, norm_smul, norm_inv]
      calc
        _ ≤ ‖r - t‖⁻¹ * (C * w q * ‖r - t‖) :=
          mul_le_mul_of_nonneg_left hdist (by positivity)
        _ = C * w q := by
          rw [mul_comm (C * w q), ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr'), one_mul]
    have hw₀ : 0 ≤ w q := by dsimp [w]; positivity
    have hw₁ : w q ≤ 1 := inv_le_one_of_one_le₀
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg q)))
    calc
      _ ≤ ((2 * C) * w q) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        exact (norm_sub_le _ _).trans ((add_le_add hquot (hG t ht q)).trans_eq (by ring))
      _ ≤ (2 * C) ^ 2 * w q := by
        rw [mul_pow, pow_two (w q)]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hw₀ hw₁) (sq_nonneg _)
  · exact ae_of_all _ fun q => (hasDerivWithinAt_iff_tendsto_slope.mp (hPoint t ht q)).congr
      fun r => by rw [slope_def_module]; rfl


private def matrix (T : PositionMap n) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis T.toLinearMap

private theorem matrix_entry (T : PositionMap n) (i j : Fin n) :
    matrix T i j = T (axis j) i := by
  rw [matrix, LinearMap.toMatrix_apply]
  change (EuclideanSpace.basisFun (Fin n) ℝ).repr
    (T ((EuclideanSpace.basisFun (Fin n) ℝ) j)) i = _
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

/-- Half the real trace of the logarithmic matrix derivative. -/
def halfTrace (T : PositionMap n) : ℝ := (∑ i : Fin n, T (axis i) i) / 2

/-- Entrywise absolute sum in the orthonormal position coordinates. -/
def matrixCoefficientSum (T : PositionMap n) : ℝ := ∑ i : Fin n, ∑ j : Fin n, |T (axis i) j|

private theorem entry_le_opNorm (T : PositionMap n) (i j : Fin n) : |T (axis i) j| ≤ ‖T‖ := by
  rw [← Real.norm_eq_abs]
  refine (PiLp.norm_apply_le (T (axis i)) j).trans ((T.le_opNorm _).trans_eq ?_)
  rw [show ‖axis i‖ = 1 by simp [axis, EuclideanSpace.single, PiLp.norm_single], mul_one]

/-- The trace allowance is controlled by the operator norm in every finite
dimension, including zero active modes. -/
theorem abs_halfTrace_le (T : PositionMap n) : |halfTrace T| ≤ (n : ℝ) * ‖T‖ / 2 := by
  rw [halfTrace, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∑ _i : Fin n, ‖T‖ := norm_sum_le_of_le _ fun i _ => by
      rw [Real.norm_eq_abs]
      exact entry_le_opNorm T i i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The entrywise budget also controls the trace without a separate
dimension factor. -/
theorem abs_halfTrace_le_coefficients (T : PositionMap n) :
    |halfTrace T| ≤ matrixCoefficientSum T / 2 := by
  rw [halfTrace, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [← Real.norm_eq_abs]
  apply norm_sum_le_of_le
  intro i _
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun j => |T (axis i) j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

private def rowDet (n : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin n => Fin n → ℝ) ℝ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := continuous_id.matrix_det

/-- Jacobi's formula for the normalized absolute determinant, including
orientation-reversing coordinate maps. -/
theorem density_hasDerivWithinAt {A : ℝ → Change n} {D : PositionMap n} {s : Set ℝ}
    {t : ℝ} (hA : HasDerivWithinAt (fun r => (A r).toContinuousLinearMap) D s t) :
    HasDerivWithinAt (fun r => density (A r))
      (density (A t) * halfTrace (D.comp (A t).symm.toContinuousLinearMap)) s t := by
  let M (r : ℝ) := matrix (A r).toContinuousLinearMap
  let B := matrix D
  let T := matrix (D.comp (A t).symm.toContinuousLinearMap)
  have hM : HasDerivWithinAt (fun r i j => M r i j) (fun i j => B i j) s t := by
    refine hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mpr fun j => ?_
    simp only [M, B, matrix_entry]
    have h := hA.clm_apply (hasDerivWithinAt_const t s (axis j))
    rw [map_zero, add_zero] at h
    exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivWithinAt t h
  have hDet := (rowDet n |>.hasFDerivAt (fun i j => M t i j)).comp_hasDerivWithinAt t hM
  rw [ContinuousMultilinearMap.linearDeriv_apply] at hDet
  change HasDerivWithinAt (fun r => (M r).det)
    (∑ i, ((M t).updateRow i (B i)).det) s t at hDet
  have hProd : T * M t = B := by
    simp only [T, M, B, matrix, ← LinearMap.toMatrix_comp]
    congr 1
    apply LinearMap.ext
    intro q
    change D ((A t).symm (A t q)) = D q
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hRow (i : Fin n) : ((M t).updateRow i (B i)).det = T i i * (M t).det := by
    have h : B i = ∑ j, T i j • M t j := by
      funext k
      calc
        B i k = (T * M t) i k := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X i k) hProd.symm
        _ = _ := by simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [h, Matrix.det_updateRow_sum, smul_eq_mul]
  have hdet_eq (r : ℝ) :
      (M r).det = LinearMap.det ((A r).toLinearEquiv : Coord n →ₗ[ℝ] Coord n) :=
    LinearMap.det_toMatrix _ _
  have hAbs : |(M t).det| = jacobian (A t) := by rw [hdet_eq, jacobian]
  have hp : 0 < |(M t).det| := hAbs ▸ jacobian_pos (A t)
  simp only [hRow, ← Finset.sum_mul] at hDet
  have hJac : HasDerivWithinAt (fun r => |(M r).det|)
      ((∑ i, T i i) * |(M t).det|) s t := by
    rcases lt_or_gt_of_ne (abs_pos.mp hp) with hNeg | hPos
    · have h := (hasDerivAt_abs_neg hNeg).comp_hasDerivWithinAt t hDet
      convert h using 1
      · rfl
      · rw [abs_of_neg hNeg]
        ring
    · have h := (hasDerivAt_abs_pos hPos).comp_hasDerivWithinAt t hDet
      simpa only [Function.comp_def, abs_of_pos hPos, one_mul] using h
  have hSqrt := hJac.sqrt hp.ne'
  have hSq : (Real.sqrt |(M t).det|) ^ 2 = |(M t).det| := Real.sq_sqrt hp.le
  have hSqrt_ne : Real.sqrt |(M t).det| ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  simp only [hAbs] at hSq hSqrt_ne
  have hFun : (fun r => Real.sqrt |(M r).det|) = fun r => density (A r) := by
    funext r
    rw [hdet_eq, density, jacobian]
  rw [hFun] at hSqrt
  convert hSqrt using 1
  rw [hAbs]
  change density (A t) * halfTrace (D.comp (A t).symm.toContinuousLinearMap) =
    (∑ i, T i i) * jacobian (A t) / (2 * density (A t))
  rw [← show density (A t) ^ 2 = jacobian (A t) from hSq]
  simp only [T, matrix_entry, halfTrace]
  field_simp [show density (A t) ≠ 0 from hSqrt_ne]

private theorem canonical_position_lineDeriv (i j : Fin n) (f : Wave n) :
    schwartzCanonical (1 / 2) (.inl i) (∂_{axis j} f) =
      (2 * Complex.I) •
        schwartzCanonical (1 / 2) (.inl i) (schwartzCanonical (1 / 2) (.inr j) f) := by
  ext q : 1
  simp only [smul_apply, smul_eq_mul, schwartzCanonical_apply, canonical,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  linear_combination ((q i : ℂ) * fderiv ℝ (⇑f) q (axis j)) * Complex.I_mul_I

/-- The trace term costs the first number weight and each mixed term
costs two canonical letters. The coefficient sum is an entrywise matrix
budget in the chosen orthonormal coordinates. -/
theorem dilationGenerator_onCore (a : ℝ) (T : PositionMap n) {H : Hilbert}
    (U : H.E ≃ₗᵢ[ℂ] Osc n) (p : CorePoly n) :
    let hh : 0 < (1 / 2 : ℝ) := by norm_num
    ‖(dilationGenerator a T (schwartzRealize hh p)).toLp 2 volume‖ ≤
      (|a| + 2 * (8 * scale (1 / 2) ^ 2) * matrixCoefficientSum T) *
        ‖core hh U (weight hh U (powerWeight 1) p)‖ := by
  let hh : 0 < (1 / 2 : ℝ) := by norm_num
  let W := ‖core hh U (weight hh U (powerWeight 1) p)‖
  have hNorm (r : CorePoly n) : ‖(schwartzRealize hh r).toLp 2 volume‖ = ‖core hh U r‖ := by
    rw [← U.norm_map (core hh U r), core_coord]
    rfl
  have hBase : ‖core hh U p‖ ≤ W := by
    have h := halfWeight_mono_norm hh U (Nat.zero_le (2 * 1)) p
    have hz : halfWeight (n := n) 0 = fun _ => 1 := by funext m; simp [halfWeight]
    rw [halfWeight_even, hz, weight_one, Module.End.one_apply] at h
    exact h
  have hMixed (i j : Fin n) :
      ‖(schwartzCanonical (1 / 2) (.inl i) (∂_{axis j} (schwartzRealize hh p))).toLp 2 volume‖ ≤
        (2 * (8 * scale (1 / 2) ^ 2)) * W := by
    rw [canonical_position_lineDeriv, ← schwartz_polyOp hh, ← schwartz_polyOp hh,
      ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_smul, SchwartzMap.toLpCLM_apply,
      norm_smul, hNorm, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, mul_assoc]
    exact mul_le_mul_of_nonneg_left (two_letter_core_bound hh U p (.inl i) (.inr j)) (by norm_num)
  change ‖(dilationGenerator a T (schwartzRealize hh p)).toLp 2 volume‖ ≤ _ * W
  rw [dilationGenerator, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_add]
  simp only [map_sum, map_smul, SchwartzMap.toLpCLM_apply]
  apply (norm_add_le _ _).trans
  let K := 2 * (8 * scale (1 / 2) ^ 2)
  calc
    _ ≤ |a| * W + ∑ i : Fin n, ∑ j : Fin n, |T (axis i) j| * (K * W) := by
      apply add_le_add
      · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hNorm]
        exact mul_le_mul_of_nonneg_left hBase (abs_nonneg a)
      · refine norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hMixed i j) (abs_nonneg _)
    _ = _ := by
      simp only [← Finset.sum_mul, K, matrixCoefficientSum]
      ring


/-- The explicit adjoint dilation differentiates strongly on Schwartz inputs.
The finite-path bounds refer only to the actual inverse, half-density and
matrix derivative. The logarithmic half-density term is proved above. -/
theorem adjoint_dilation_of_matrix_path {s : Set ℝ} (hs : Convex ℝ s)
    (A : ℝ → Change n) (D : ℝ → PositionMap n)
    (hA : ∀ t ∈ s, HasDerivWithinAt (fun r => (A r).toContinuousLinearMap) (D t) s t)
    {R : ℝ} (hR : 1 ≤ R)
    (hBound : ∀ t ∈ s, ‖(A t).symm.toContinuousLinearMap‖ ≤ R ∧
      |density (A t)| ≤ R ∧ ‖D t‖ ≤ R)
    (f : Wave n) (t : ℝ) (ht : t ∈ s) :
    let T := (D t).comp (A t).symm.toContinuousLinearMap
    HasDerivWithinAt (fun r => (linearChange (A r).symm).symm (f.toLp 2 volume))
      (linearChange (A t) ((dilationGenerator (halfTrace T) T f).toLp 2 volume)) s t := by
  let R' := ((n : ℝ) + 1) * R ^ 2
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hR' : R ≤ R' := by
    calc
      R = 1 * (R * 1) := by ring
      _ ≤ ((n : ℝ) + 1) * (R * R) :=
        mul_le_mul (le_add_of_nonneg_left (Nat.cast_nonneg n))
          (mul_le_mul_of_nonneg_left hR hR₀) (by positivity) (by positivity)
      _ = R' := by simp only [R', pow_two]
  refine adjoint_dilation_hasDerivWithinAt hs A D _ hA
    (fun r hr => density_hasDerivWithinAt (hA r hr)) (hR.trans hR') ?_ f t ht
  intro r hr
  obtain ⟨hInv, hDen, hD⟩ := hBound r hr
  refine ⟨hInv.trans hR', hDen.trans hR', hD.trans hR', ?_⟩
  let T := (D r).comp (A r).symm.toContinuousLinearMap
  have hT : ‖T‖ ≤ R ^ 2 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by rw [pow_two]; exact mul_le_mul hD hInv (norm_nonneg _) hR₀)
  calc
    |halfTrace T| ≤ (n : ℝ) * ‖T‖ / 2 := abs_halfTrace_le T
    _ ≤ (n : ℝ) * (R ^ 2) / 2 := by gcongr
    _ ≤ R' := by
      have hn : 0 ≤ (n : ℝ) * R ^ 2 := by positivity
      dsimp [R']
      nlinarith [sq_nonneg R]

/-- On the original Hermite core the strong adjoint derivative costs one
number power, with separate trace and mixed position–momentum allowances. -/
theorem adjoint_dilation_onCore {s : Set ℝ} (hs : Convex ℝ s)
    (A : ℝ → Change n) (D : ℝ → PositionMap n)
    (hA : ∀ t ∈ s, HasDerivWithinAt (fun r => (A r).toContinuousLinearMap) (D t) s t)
    {R : ℝ} (hR : 1 ≤ R)
    (hBound : ∀ t ∈ s, ‖(A t).symm.toContinuousLinearMap‖ ≤ R ∧
      |density (A t)| ≤ R ∧ ‖D t‖ ≤ R)
    {H : Hilbert} (U : H.E ≃ₗᵢ[ℂ] Osc n) (p : CorePoly n) (t : ℝ) (ht : t ∈ s) :
    let hh : 0 < (1 / 2 : ℝ) := by norm_num
    let T := (D t).comp (A t).symm.toContinuousLinearMap
    ∃ w : Osc n,
      HasDerivWithinAt (fun r => (linearChange (A r).symm).symm (hermiteLp hh p)) w s t ∧
      ‖w‖ ≤ (|halfTrace T| + 4 * matrixCoefficientSum T) *
        ‖core hh U (weight hh U (powerWeight 1) p)‖ := by
  let hh : 0 < (1 / 2 : ℝ) := by norm_num
  let T := (D t).comp (A t).symm.toContinuousLinearMap
  refine ⟨linearChange (A t) ((dilationGenerator (halfTrace T) T
    (schwartzRealize hh p)).toLp 2 volume),
    adjoint_dilation_of_matrix_path hs A D hA hR hBound (schwartzRealize hh p) t ht, ?_⟩
  rw [LinearIsometryEquiv.norm_map]
  have hScale : scale (1 / 2) ^ 2 = 1 / 4 := by
    rw [scale, Real.sq_sqrt (by norm_num)]
    norm_num
  simpa only [hScale, show (2 : ℝ) * (8 * (1 / 4)) = 4 by norm_num] using
    dilationGenerator_onCore (halfTrace T) T U p

end QG.Scalar.Evaporation.TerminalQuadraticDilation
