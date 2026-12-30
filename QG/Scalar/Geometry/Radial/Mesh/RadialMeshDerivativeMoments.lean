import QG.Scalar.Geometry.Radial.Mesh.RadialMeshLocalModes
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshSpectralError

/-! First log-frequency and spherical-degree moments on the installed product basis. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Scalar.Laboratory

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

local instance derivativeMomentFiniteSolid : IsFiniteMeasure solid :=
  inferInstanceAs (IsFiniteMeasure (volume : Measure Space3).toSphere)

local instance derivativeMomentCompactAngle : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

variable {T : ℝ} [Fact (0 < T)]

/-- The product coefficient integrates the circle coefficient against
the very same normalized spherical harmonic. -/
theorem radialMeshProduct_repr_slice {F : Angle × AddCircle T → ℂ}
    (hF : MemLp F 2 (radialMeshMeasure T)) (i : RadialMeshIndex) :
    (radialMeshProductBasis T).repr (hF.toLp F) i =
      ∫ x : Angle, (solidHarmonic i.2 x : ℂ) *
        fourierCoeff (fun t => F (x, t)) i.1 ∂solid := by
  let mode : C(Angle × AddCircle T, ℂ) := ⟨fun x => conj (radialMeshProductMode i x),
    Complex.continuous_conj.comp (radialMeshProductMode i).continuous⟩
  have hmode : MemLp (fun x => conj (radialMeshProductMode i x)) 2 (radialMeshMeasure T) :=
    mode.memLp (p := 2) (μ := radialMeshMeasure T) ℂ
  rw [radialMeshProduct_repr hF]
  rw [integral_prod (fun p => conj (radialMeshProductMode i p) * F p) (hmode.integrable_mul hF)]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  dsimp only
  simp_rw [radialMeshProductMode, ContinuousMap.coe_mk, map_mul, Complex.conj_ofReal,
    ← fourier_neg, mul_assoc, integral_const_mul]
  rfl

private theorem circle_coeff_derivative {a b : ℝ} (hab : a < b) {f g : ℝ → ℂ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (g x) x) (hg : IntervalIntegrable g volume a b)
    (hend : f b = f a) (n : ℤ) :
    fourierCoeffOn hab g n =
      (2 * Real.pi * Complex.I * (n : ℂ) / (b-a)) * fourierCoeffOn hab f n := by
  by_cases hn : n = 0
  · subst n
    rw [fourierCoeffOn_eq_integral]
    simp only [Int.cast_zero, mul_zero, zero_div, neg_zero, fourier_zero, one_smul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx =>
      hf x (by rwa [uIcc_of_le hab.le] at hx)) hg, hend, sub_self, smul_zero, zero_mul]
  have h := fourierCoeffOn_of_hasDerivAt hab hn (fun x hx =>
    hf x (by rwa [uIcc_of_le hab.le] at hx)) hg
  rw [hend, sub_self, mul_zero, zero_sub] at h
  rw [h]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hba : (b : ℂ) - a ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hab.ne')
  field_simp [hp, Complex.I_ne_zero, hn', hba]

/-- Integration by parts on the unwrapped window gives the log-frequency
multiplier, including the zero frequency. The boundary condition is
satisfied by a window supported strictly inside its chart. -/
theorem radialMeshProduct_log_derivative {F G : Angle × AddCircle T → ℂ}
    (hF : MemLp F 2 (radialMeshMeasure T)) (hG : MemLp G 2 (radialMeshMeasure T))
    (a : ℝ) (f g : Angle → ℝ → ℂ)
    (hFQ : ∀ x, AddCircle.liftIoc T a (f x) = fun t => F (x, t))
    (hGQ : ∀ x, AddCircle.liftIoc T a (g x) = fun t => G (x, t))
    (hDiff : ∀ x u, u ∈ Icc a (a+T) → HasDerivAt (f x) (g x u) u)
    (hInt : ∀ x, IntervalIntegrable (g x) volume a (a+T))
    (hend : ∀ x, f x (a+T) = f x a) (i : RadialMeshIndex) :
    (radialMeshProductBasis T).repr (hG.toLp G) i =
      (2 * Real.pi * Complex.I * (i.1 : ℂ) / T) *
        (radialMeshProductBasis T).repr (hF.toLp F) i := by
  rw [radialMeshProduct_repr_slice hG, radialMeshProduct_repr_slice hF, ← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun x => by
    dsimp only
    rw [← hGQ x, ← hFQ x, fourierCoeff_liftIoc_eq, fourierCoeff_liftIoc_eq,
      circle_coeff_derivative _ (hDiff x) (hInt x) (hend x), Complex.ofReal_add, add_sub_cancel_left]
    ring

private theorem radialMeshProduct_hasSum_sq (f : Lp ℂ 2 (radialMeshMeasure T)) :
    HasSum (fun i => ‖(radialMeshProductBasis T).repr f i‖ ^ 2) (‖f‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ((radialMeshProductBasis T).repr f)

/-- The unwrapped derivative contributes exactly the squared integer
Fourier moment after rescaling by the fixed period. -/
theorem radialMeshProduct_log_moment (F G : Lp ℂ 2 (radialMeshMeasure T))
    (hLog : ∀ i : RadialMeshIndex, (radialMeshProductBasis T).repr G i =
      (2 * Real.pi * Complex.I * (i.1 : ℂ) / T) * (radialMeshProductBasis T).repr F i) :
    HasSum (fun i => (i.1.natAbs : ℝ) ^ 2 * ‖(radialMeshProductBasis T).repr F i‖ ^ 2)
      ((T / (2 * Real.pi)) ^ 2 * ‖G‖ ^ 2) := by
  have hT : 0 < T := Fact.out
  have hN (i : RadialMeshIndex) : ‖(radialMeshProductBasis T).repr G i‖ ^ 2 =
      ((2 * Real.pi) / T) ^ 2 *
        ((i.1.natAbs : ℝ) ^ 2 * ‖(radialMeshProductBasis T).repr F i‖ ^ 2) := by
    rw [hLog, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hT.le, Complex.norm_intCast,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    norm_num [div_pow, mul_pow]
    ring
  have h := (radialMeshProduct_hasSum_sq G).mul_left ((T / (2 * Real.pi)) ^ 2)
  refine h.congr_fun fun i => ?_
  rw [hN i]
  field_simp [hT.ne', Real.pi_ne_zero]

/-- A bound on the angular degree component and the period-scaled log
derivative controls the actual maximum-order moment of a local chart. -/
theorem radialMeshProduct_joint_moment (F G A : Lp ℂ 2 (radialMeshMeasure T))
    (hLog : ∀ i : RadialMeshIndex, (radialMeshProductBasis T).repr G i =
      (2 * Real.pi * Complex.I * (i.1 : ℂ) / T) * (radialMeshProductBasis T).repr F i)
    (hAng : ∀ i : RadialMeshIndex,
      (i.2.1 : ℝ) ^ 2 * ‖(radialMeshProductBasis T).repr F i‖ ^ 2 ≤
        ‖(radialMeshProductBasis T).repr A i‖ ^ 2) :
    let M (i : RadialMeshIndex) :=
      (logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) i : ℝ)^2 *
        ‖(radialMeshProductBasis T).repr F i‖ ^ 2
    Summable M ∧ ∑' i, M i ≤ (T / (2 * Real.pi)) ^ 2 * ‖G‖ ^ 2 + ‖A‖ ^ 2 := by
  intro M
  let L (i : RadialMeshIndex) := (i.1.natAbs : ℝ)^2 * ‖(radialMeshProductBasis T).repr F i‖ ^ 2
  let J (i : RadialMeshIndex) := ‖(radialMeshProductBasis T).repr A i‖ ^ 2
  have hL := radialMeshProduct_log_moment F G hLog
  have hJ := radialMeshProduct_hasSum_sq A
  have hsum := hL.add hJ
  have hcmp (i : RadialMeshIndex) : M i ≤ L i + J i := by
    change ((max i.1.natAbs i.2.1 : ℕ) : ℝ)^2 * _ ≤ _
    rcases le_total i.1.natAbs i.2.1 with h | h
    · rw [max_eq_right h]
      exact (hAng i).trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hM : Summable M :=
    hsum.summable.of_nonneg_of_le (fun i => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hcmp
  exact ⟨hM, (hM.tsum_le_tsum hcmp hsum.summable).trans_eq hsum.tsum_eq⟩

end QG.Scalar.Geometry
