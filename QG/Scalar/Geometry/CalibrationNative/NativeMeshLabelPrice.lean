import QG.Scalar.Geometry.CalibrationNative.NativeAntiWickCoherent
import QG.Scalar.Geometry.CalibrationNative.NativeProbeRegularity
import QG.Scalar.Geometry.CalibrationNative.NativePlaneLocality
import QG.Scalar.Geometry.CalibrationNative.NativeStageLeakage

/-! The actual orthonormal mesh contracts the one-particle norm. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.NativeAntiWickCoherent

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH
open NativePlaneLocality
open private amplitude_translated normAmp_translate_exact from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private pair_translate_affine from QG.Scalar.Geometry.CalibrationNative.NativeProbeRegularity
open private normAmp_smul_real normAmp_dilate from QG.Scalar.Geometry.CalibrationNative.NativeStageLeakage
open private amplitude_of_ae from QG.Scalar.Geometry.CalibrationNative.NativePlaneLocality

private theorem mesh_orthonormal (P : DS.Modes) : Orthonormal ℂ (fun i => ampLp (P.b i)) := by
  rw [orthonormal_iff_ite]
  intro i j
  exact (ampLp_inner (P.valid i) (P.valid j)).trans (P.ortho i j)

private theorem mesh_analysis_le (P : DS.Modes) (u : RealFrameAmbient) :
    ‖WithLp.toLp 2 (fun i => ⟪ampLp (P.b i), u⟫_ℂ)‖ ≤ ‖u‖ := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
  rw [EuclideanSpace.norm_sq_eq]
  exact (mesh_orthonormal P).sum_inner_products_le (s := Finset.univ) u

/-- The mesh analysis operator on the installed complex one-particle L²
space, taking values in the same Euclidean space as the Gaussian label. -/
def labelLinear (P : DS.Modes) : RealFrameAmbient →L[ℂ] MeshSpace P := by
  let A : RealFrameAmbient →ₗ[ℂ] MeshSpace P :=
    { toFun := fun u => WithLp.toLp 2 (fun i => ⟪ampLp (P.b i), u⟫_ℂ)
      map_add' := by intro u v; ext i; exact inner_add_right _ _ _
      map_smul' := by intro t u; ext i; exact inner_smul_right _ _ _ }
  exact A.mkContinuous 1 (fun u => by
    change ‖WithLp.toLp 2 (fun i => ⟪ampLp (P.b i), u⟫_ℂ)‖ ≤ 1 * ‖u‖
    simpa only [one_mul] using mesh_analysis_le P u)

@[simp] theorem labelLinear_apply (P : DS.Modes) (u : RealFrameAmbient) (i : Fin P.d) :
    labelLinear P u i = ⟪ampLp (P.b i), u⟫_ℂ := rfl

theorem labelLinear_norm_le_one (P : DS.Modes) : ‖labelLinear P‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  exact mesh_analysis_le P u

theorem labelLinear_norm_eq_one (P : DS.Modes) (hP : 0 < P.d) : ‖labelLinear P‖ = 1 := by
  let i : Fin P.d := ⟨0, hP⟩
  let u := ampLp (P.b i)
  have hU : ‖u‖ = 1 := (mesh_orthonormal P).norm_eq_one i
  have hCoord : labelLinear P u i = 1 := by
    rw [labelLinear_apply, show u = ampLp (P.b i) from rfl, ampLp_inner (P.valid i) (P.valid i), P.ortho]
    simp
  apply le_antisymm (labelLinear_norm_le_one P)
  calc
    (1 : ℝ) = ‖labelLinear P u i‖ := by simp [hCoord]
    _ ≤ ‖labelLinear P u‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖labelLinear P‖ * ‖u‖ := (labelLinear P).le_opNorm u
    _ = ‖labelLinear P‖ := by rw [hU, mul_one]

theorem labelLinear_ampLp_eq (P : DS.Modes) {f : Amp} (hf : Amplitude f) :
    labelLinear P (ampLp f) = label P f := by
  ext i
  exact ampLp_inner (P.valid i) hf

theorem label_norm_le (P : DS.Modes) {f : Amp} (hf : Amplitude f) : ‖label P f‖ ≤ normAmp f := by
  rw [← labelLinear_ampLp_eq P hf, ← ampLp_norm hf]
  exact (labelLinear P).le_of_opNorm_le (labelLinear_norm_le_one P) _ |>.trans_eq (one_mul _)

/-- The slope of the actual label on the original sup-norm parameter space
is at most the sum of the ordinary L² norms of its amplitude directions,
uniformly in the spatial translation and the dimension of the mesh. -/
theorem affine_label_linear_norm_le (P : DS.Modes) {w : Amp} (hw : Amplitude w)
    {n : ℕ} {v : Fin n → Amp} (hv : ∀ i, Amplitude (v i)) (a : Space3) :
    ∃ L : (Fin n → ℝ) →L[ℝ] MeshSpace P,
      ‖L‖ ≤ ∑ i, normAmp (v i) ∧ ∀ p : Fin n → ℝ,
        label P (DS.translate a (w + ∑ i, p i • v i)) = label P (DS.translate a w) + L p := by
  let J : (Fin n → ℝ) →L[ℝ] MeshSpace P :=
    ∑ i, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (label P (DS.translate a (v i)))
  have hJval (p : Fin n → ℝ) : J p = ∑ i, p i • label P (DS.translate a (v i)) := by
    simp only [J, sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  refine ⟨J, ?_, fun p => ?_⟩
  · have hNonneg (i : Fin n) : 0 ≤ normAmp (v i) := by rw [← ampLp_norm (hv i)]; positivity
    apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => hNonneg i)
    intro p
    rw [hJval]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_smul, mul_comm ‖p i‖]
    have hV := label_norm_le P (amplitude_translated (hv i) a)
    rw [normAmp_translate_exact] at hV
    exact mul_le_mul hV (norm_le_pi_norm p i) (norm_nonneg _) (hNonneg i)
  · ext l
    rw [PiLp.add_apply, hJval]
    have hCoord : (∑ i, p i • label P (DS.translate a (v i))) l =
        ∑ i, p i • pairAmp (P.b l) (DS.translate a (v i)) := by
      let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin P.d => ℂ)
      change e (∑ i, p i • label P (DS.translate a (v i))) l = _
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
      rfl
    rw [hCoord]
    exact pair_translate_affine (P.valid l) hw hv p a

/-- The same slope bound on the prescribed native plane, in terms of the
original annular directions before energy conversion and dilation. -/
theorem native_label_linear_norm_le (P : DS.Modes) {R : ℝ} (hR : 0 < R) (j : ℕ)
    {y : Amp} (hy : Amplitude (toAmp units y)) {n : ℕ} {v : Fin n → Amp}
    (hv : ∀ i, Amplitude (v i)) (a : Space3) :
    ∃ L : (Fin n → ℝ) →L[ℝ] MeshSpace P,
      ‖L‖ ≤ (R / r j) * ∑ i, normAmp (v i) ∧ ∀ p : Fin n → ℝ,
        label P (DS.translate a (nativePlane R j y v p)) =
          label P (DS.translate a (native R j y)) + L p := by
  obtain ⟨L, hL, hAffine⟩ := affine_label_linear_norm_le P (amplitude_native hR j hy)
    (fun i => amplitude_native_direction hR j (hv i)) a
  refine ⟨L, hL.trans_eq ?_, ?_⟩
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hRatio : 0 < R / r j := div_pos hR (by unfold r; positivity)
    have hEq := (QG.Scalar.Fields.toAmp_toEnergy units (v i)).symm
    have hAmp := amplitude_of_ae (hv i) hEq
    rw [native, normAmp_smul_real (dilate_valid hRatio hAmp) hRatio.le, normAmp_dilate hRatio,
      ← ampLp_norm hAmp, ampLp_congr hAmp (hv i) hEq.symm, ampLp_norm (hv i)]
  · intro p
    rw [nativePlane_eq_affine]
    exact hAffine p

end QG.Scalar.Geometry.NativeAntiWickCoherent
