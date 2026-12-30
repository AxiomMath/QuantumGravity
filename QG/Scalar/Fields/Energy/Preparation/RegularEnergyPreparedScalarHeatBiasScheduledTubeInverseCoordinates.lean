import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeCoordinateMoments
import QG.Scalar.Geometry.CalibrationNative.NativePositiveDilation

/-! The inverse physical dilation acts linearly between the weighted Fourier coordinates. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH
open QG.Canonical.BH.RegularFlow (Phase coordinates)
open QG.Scalar.Geometry Dirichlet NativeCoefficientPlacedCover

open private scheduledTube_compact_dilation_lp
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeCoordinateMoments
open private coordinates_ae from QG.Scalar.Geometry.Flow.CutFlowMultiplier

set_option maxHeartbeats 650000

private def scheduledTube_pullFourier {D : ℝ} (hD : D ∈ Icc (1 / 4 : ℝ) 4)
    (f : FourierLp) : FourierLp :=
  ((scheduledTube_compact_dilation_lp (Lp.memLp f) hD).1).toLp
    (fun k => f (D • k))

private theorem scheduledTube_pullFourier_ae {D : ℝ} (hD : D ∈ Icc (1 / 4 : ℝ) 4)
    (f : FourierLp) :
    scheduledTube_pullFourier hD f =ᵐ[volume] fun k => f (D • k) :=
  ((scheduledTube_compact_dilation_lp (Lp.memLp f) hD).1).coeFn_toLp

private theorem scheduledTube_pullFourier_bound {D : ℝ} (hD : D ∈ Icc (1 / 4 : ℝ) 4)
    (f : FourierLp) : ‖scheduledTube_pullFourier hD f‖ ≤ 64 * ‖f‖ := by
  rw [scheduledTube_pullFourier, Lp.norm_toLp, Lp.norm_def]
  exact (scheduledTube_compact_dilation_lp (Lp.memLp f) hD).2

private def scheduledTube_pullFourierCLM {D : ℝ} (hD : D ∈ Icc (1 / 4 : ℝ) 4) :
    FourierLp →L[ℝ] FourierLp := by
  have hD₀ : 0 < D := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hD.1
  let hQ := Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hD₀.ne'
  let T : FourierLp →ₗ[ℝ] FourierLp :=
    { toFun := scheduledTube_pullFourier hD
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [scheduledTube_pullFourier_ae hD (f + g),
          scheduledTube_pullFourier_ae hD f, scheduledTube_pullFourier_ae hD g,
          Lp.coeFn_add (scheduledTube_pullFourier hD f) (scheduledTube_pullFourier hD g),
          hQ.ae (Lp.coeFn_add f g)] with k hAdd hf hg hSum hPre
        simpa only [hAdd, hSum, Pi.add_apply, hf, hg] using hPre
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [scheduledTube_pullFourier_ae hD (c • f),
          scheduledTube_pullFourier_ae hD f, Lp.coeFn_smul c (scheduledTube_pullFourier hD f),
          hQ.ae (Lp.coeFn_smul c f)] with k hCf hf hMul hPre
        simpa only [RingHom.id_apply, hCf, hMul, Pi.smul_apply, hf] using hPre }
  exact T.mkContinuous 64 (scheduledTube_pullFourier_bound hD)

private theorem scheduledTube_pullFourierCLM_norm {D : ℝ} (hD : D ∈ Icc (1 / 4 : ℝ) 4) :
    ‖scheduledTube_pullFourierCLM hD‖ ≤ 64 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (scheduledTube_pullFourier_bound hD)

private def scheduledTube_pullPhase {D : ℝ} (hD : D ∈ Icc (1 / 4 : ℝ) 4) :
    Phase →L[ℝ] Phase :=
  ContinuousLinearMap.pi fun i : Component => scheduledTube_pullFourierCLM hD ∘L ContinuousLinearMap.proj i

private theorem scheduledTube_pullPhase_norm {D : ℝ} (hD : D ∈ Icc (1 / 4 : ℝ) 4) :
    ‖scheduledTube_pullPhase hD‖ ≤ 64 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  exact ((scheduledTube_pullFourierCLM hD).le_opNorm (f i)).trans
    (mul_le_mul (scheduledTube_pullFourierCLM_norm hD) (norm_le_pi_norm f i) (norm_nonneg _) (by norm_num))

private def scheduledTube_inverseRatio (D : ℝ) (N : ℕ) (k : Space3) : ℂ :=
  ((bracket (D⁻¹ • k) ^ 6 / bracket k ^ N : ℝ) : ℂ)

private theorem scheduledTube_inverseRatio_bound {D : ℝ} (hD : D ∈ Icc (1 / 4 : ℝ) 4)
    {N : ℕ} (hN : 6 ≤ N) (k : Space3) :
    ‖scheduledTube_inverseRatio D N k‖ ≤ (4 : ℝ) ^ (6 : ℕ) := by
  have hD₀ : 0 < D := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hD.1
  have hInv : D⁻¹ ≤ 4 := (inv_le_iff_one_le_mul₀ hD₀).mpr (by linarith [hD.1])
  have hB (u : Space3) : 0 ≤ bracket u := Real.sqrt_nonneg _
  have hB₁ : 1 ≤ bracket k := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hSq (u : Space3) : bracket u ^ 2 = 1 + ‖u‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hScale : bracket (D⁻¹ • k) ≤ 4 * bracket k := by
    apply (sq_le_sq₀ (hB _) (by positivity)).mp
    rw [mul_pow, hSq, hSq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD₀.le), mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (inv_nonneg.mpr hD₀.le) hInv 2) (sq_nonneg ‖k‖)]
  rw [scheduledTube_inverseRatio, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (pow_nonneg (hB _) _) (pow_nonneg (hB k) _))]
  apply (div_le_iff₀ (pow_pos (zero_lt_one.trans_le hB₁) _)).mpr
  calc
    _ ≤ (4 * bracket k) ^ (6 : ℕ) := pow_le_pow_left₀ (hB _) hScale _
    _ = 4 ^ (6 : ℕ) * bracket k ^ (6 : ℕ) := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB₁ hN) (by positivity)

/-- The fixed native dilation sends Fourier weight `N ≥ 6` to order six
by one real-linear map. Its norm is uniform over the full active ratio interval. -/
theorem regularHeatScheduledTube_inverse_coordinate_map {D : ℝ}
    (hD : D ∈ Icc (1 / 4 : ℝ) 4) {N : ℕ} (hN : 6 ≤ N) :
    ∃ T : Phase →L[ℝ] Phase, ‖T‖ ≤ 1024 * (4 : ℝ) ^ (6 : ℕ) ∧
      ∀ y, SmoothEnergy y → T (coordinates N y) = coordinates 6 (dilatedEnergy D y) := by
  let w := scheduledTube_inverseRatio D N
  have hw : Measurable w := by unfold w scheduledTube_inverseRatio bracket; fun_prop
  let M := mulPhase hw (scheduledTube_inverseRatio_bound hD hN)
  let U := scheduledTube_pullPhase hD
  let T := D ^ (2 : ℕ) • (U ∘L M)
  have hD₀ : 0 < D := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hD.1
  have hD₂ : D ^ (2 : ℕ) ≤ 16 := (pow_le_pow_left₀ hD₀.le hD.2 2).trans_eq (by norm_num)
  refine ⟨T, ?_, ?_⟩
  · calc
      ‖T‖ ≤ D ^ (2 : ℕ) * ‖U ∘L M‖ := by
        rw [show T = D ^ (2 : ℕ) • (U ∘L M) from rfl, norm_smul,
          Real.norm_of_nonneg (sq_nonneg D)]
      _ ≤ 16 * (64 * (4 : ℝ) ^ (6 : ℕ)) :=
        mul_le_mul hD₂ ((U.opNorm_comp_le M).trans
          (mul_le_mul (scheduledTube_pullPhase_norm hD)
            (mulPhase_opNorm hw (scheduledTube_inverseRatio_bound hD hN)) (norm_nonneg _) (by norm_num)))
          (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  · intro y hy
    funext i
    apply Lp.ext
    have hM := Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hD₀.ne'
    have hY := (dilatedEnergy_X_of_pos hD₀ (hy 6)).1
    let f := M (coordinates N y) i
    filter_upwards [Lp.coeFn_smul (D ^ (2 : ℕ)) (scheduledTube_pullFourier hD f),
      scheduledTube_pullFourier_ae hD f, hM.ae (mulPhase_ae hw (scheduledTube_inverseRatio_bound hD hN)
        (coordinates N y) i), hM.ae (coordinates_ae (hy N) i), coordinates_ae hY i]
      with k hMul hPull hRatio hIn hOut
    change (D ^ (2 : ℕ) • scheduledTube_pullFourier hD f) k = _
    change f (D • k) = w (D • k) * coordinates N y i (D • k) at hRatio
    change coordinates N y i (D • k) = xWeight N y (D • k) i at hIn
    rw [hMul, Pi.smul_apply, hPull, hRatio, hIn, hOut]
    simp only [w, scheduledTube_inverseRatio, smul_smul, inv_mul_cancel₀ hD₀.ne',
      one_smul, xWeight, weightedAmp, Pi.smul_apply, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_pow, dilatedEnergy]
    have hk : (bracket (D • k) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'
    field_simp [hk]

end QG.Scalar.Fields
