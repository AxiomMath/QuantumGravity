import QG.Scalar.Measurements.Area.Traces.MomentHessian
import QG.Scalar.Measurements.Area.Traces.TensorRotation
import QG.Scalar.Measurements.Area.Traces.TensorTrace
import QG.Scalar.Measurements.Area.Traces.ScalarPhase
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Tensor optical plane waves in every angular mode. -/

noncomputable section
open Filter Matrix MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers
open scoped ContDiff InnerProductSpace Matrix Topology

namespace QG.Scalar.Measurements.Area.Cone
open QG.Scalar.Laboratory

open private tensorScale tensorHarmonic_of_polar from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorNormalization
open private crossMatrix_anticommutator crossMatrix_zero crossMatrix_mul_normal trace_mul_crossMatrix_eq_zero
  from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private polarCompanion polarCompanion_tensor_eq from QG.Scalar.Measurements.Area.Traces.TensorRotation
open private expTerm hasSum_expTerm expTerm_scale expTerm_norm_summable degreeMultiplier_norm_le
  raiseAll_exp_hasSum from QG.Scalar.Measurements.Area.Traces.ScalarPhase
open private degreeMultiplier_zero from QG.Scalar.Measurements.Area.Traces.AngularNormalization
open private continuous_tensorHarmonic_on_sphere from QG.Scalar.Measurements.Area.Traces.TensorTrace

local instance : IsFiniteMeasure solid := by unfold solid; infer_instance

private def tensorOpticalCoefficient (l m : ℕ) : ℝ :=
  4*Real.pi * ((4*((m : ℝ)+4))/(((m : ℝ)+1)*((m : ℝ)+2))) * degreeMultiplier l (m+2)

private def opticalModeWeight (j : ModeIndex) (e n : Angle) (Z : Mat3) : ℝ :=
  let A := opticalPlaneMap n.val e.val
  dot3 (tensorHarmonic modes j n.val) (A * Z * Aᵀ)

private theorem opticalModeWeight_continuous (j : ModeIndex) (e : Angle) (Z : Mat3) :
    Continuous (fun n : Angle => opticalModeWeight j e n Z) := by
  unfold opticalModeWeight
  dsimp only
  have h (a b : Axis) : Continuous (fun n : Angle => opticalPlaneMap n.val e.val a b) := by
    unfold opticalPlaneMap dotProduct
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, vecMulVec_apply, smul_eq_mul]
    have hN (i : Axis) : Continuous (fun n : Angle => n.val i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val
    exact ((continuous_const.add (continuous_finsetSum _ fun i _ => (hN i).mul continuous_const)).mul
      continuous_const).sub (continuous_const.mul (hN b))
  have hS (a b : Axis) : Continuous (fun n : Angle => tensorHarmonic modes j n.val a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp (continuous_tensorHarmonic_on_sphere modes j))
  simp only [dot3, Matrix.mul_apply, Matrix.transpose_apply]
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    (hS a b).mul (continuous_finsetSum _ fun c _ =>
      (continuous_finsetSum _ fun d _ => (h a d).mul continuous_const).mul (h b c))

private theorem polarOpticalMode_zonalMoment (j : ModeIndex) (hj : j.type = .polar)
    (e : Angle) (m : ℕ) {Z : Mat3} (hS : Zᵀ = Z) (hTr : Z.trace = 0)
    (hZ : e.val.ofLp ᵥ* Z = 0) :
    (∫ n : Angle, zonalCoordinate e.val n.val^m * opticalModeWeight j e n Z ∂solid) =
      tensorOpticalCoefficient j.degree m * dot3 (tensorHarmonic modes j e.val) Z := by
  have hs (n : Angle) (B : Mat3) :
      dot3 (tensorHarmonic modes j n.val) B =
        tensorScale j * dot3 (sphereHess (modes.Y j.degree j.component) n.val) B := by
    rw [tensorHarmonic_of_polar modes j hj n, ← one_smul ℝ B, dot3_scale, mul_one]
    simp only [one_smul, Harmonics.atMode]
  simp only [opticalModeWeight, hs, mul_left_comm (_ ^ m), integral_const_mul]
  rw [polarOptical_zonalMoment e j.degree j.component m hS hTr hZ]
  unfold tensorOpticalCoefficient
  ring

/-- Both tensor harmonics return the same angular coefficient, with
the sign of rotation retained in the tensor harmonic at momentum. -/
theorem tensorOpticalMode_zonalMoment (j : ModeIndex) (hj : j.type ≠ .scalar)
    (e : Angle) (m : ℕ) {Z : Mat3} (hS : Zᵀ = Z) (hTr : Z.trace = 0)
    (hZ : e.val.ofLp ᵥ* Z = 0) :
    (∫ n : Angle, zonalCoordinate e.val n.val^m * opticalModeWeight j e n Z ∂solid) =
      tensorOpticalCoefficient j.degree m * dot3 (tensorHarmonic modes j e.val) Z := by
  by_cases hp : j.type = .polar
  · exact polarOpticalMode_zonalMoment j hp e m hS hTr hZ
  have ho : j.type = .odd := by cases h : j.type <;> simp_all
  let C := crossMatrix e.val
  let q := polarCompanion j (j.high (by simp [ho]))
  have hZe : Z *ᵥ e.val.ofLp = 0 := by
    rw [← hS, ← Matrix.vecMul_transpose]
    exact hZ
  have hCZ : (C*Z)ᵀ = C*Z := by
    have h := crossMatrix_anticommutator e.val Z hS
    rw [hTr, zero_smul, hZe, WithLp.toLp_zero, crossMatrix_zero, sub_zero] at h
    change C*Z + Z*C = 0 at h
    rw [transpose_mul, hS, crossMatrix_transpose, mul_neg]
    exact (eq_neg_of_add_eq_zero_left h).symm
  have hCTr : (C*Z).trace = 0 := by
    rw [trace_mul_comm]
    exact trace_mul_crossMatrix_eq_zero e.val Z hS
  have hCe : e.val.ofLp ᵥ* C = 0 := by
    rw [← Matrix.transpose_transpose C, Matrix.vecMul_transpose]
    change (crossMatrix e.val)ᵀ *ᵥ e.val.ofLp = 0
    rw [crossMatrix_transpose, neg_mulVec, crossMatrix_mul_normal, neg_zero]
  have hCT : e.val.ofLp ᵥ* (C*Z) = 0 := by rw [← Matrix.vecMul_vecMul, hCe, zero_vecMul]
  have hRay (n : Angle) : opticalModeWeight j e n Z = -opticalModeWeight q e n (C*Z) :=
    odd_opticalPlane_eq_polar modes j ho n e hZ
  have hMom : dot3 (tensorHarmonic modes j e.val) Z = -dot3 (tensorHarmonic modes q e.val) (C*Z) := by
    rw [polarCompanion_tensor_eq modes j ho e, dot3_eq_trace, dot3_eq_trace,
      transpose_mul, crossMatrix_transpose, Matrix.mul_neg, neg_mul, trace_neg, Matrix.mul_assoc]
  simp only [hRay, mul_neg, integral_neg]
  rw [polarOpticalMode_zonalMoment q rfl e m hCZ hCTr hCT, hMom]
  change -(tensorOpticalCoefficient j.degree m * _) = _
  ring

private def raisedExp (l : ℕ) (a : ℂ) (r : ℝ) : ℂ :=
  raiseAll l (fun t => Complex.exp (a*(t : ℂ))) r

private def raisedExpSlope (l : ℕ) (a : ℂ) (r : ℝ) : ℂ :=
  ∑' m : ℕ, (degreeMultiplier l (↑(m+1 : ℕ)) : ℂ) * a * expTerm (a*(r : ℂ)) m

private theorem expTerm_succ_factor (a : ℂ) (m : ℕ) :
    ((m : ℂ)+1) * expTerm a (m+1) = a * expTerm a m := by
  have h : (m : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hF : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  simp only [expTerm, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  field_simp

private theorem expTerm_succ_hasDeriv (a : ℂ) (m : ℕ) (r : ℝ) :
    HasDerivAt (fun t : ℝ => expTerm (a*(t : ℂ)) (m+1))
      (a * expTerm (a*(r : ℂ)) m) r := by
  have hR : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) r := Complex.ofRealCLM.hasDerivAt
  have h := ((hR.const_mul a).pow (m+1)).div_const ((m+1).factorial : ℂ)
  apply h.congr_deriv
  simp only [expTerm, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one]
  have hN : (m : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hF : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

private theorem raisedExp_hasDeriv {l : ℕ} (hl : 0 < l) (a : ℂ) (r : ℝ) :
    HasDerivAt (raisedExp l a) (raisedExpSlope l a r) r := by
  let g (m : ℕ) (t : ℝ) := (degreeMultiplier l (↑(m+1 : ℕ)) : ℂ) * expTerm (a*(t : ℂ)) (m+1)
  let d (m : ℕ) (t : ℝ) := (degreeMultiplier l (↑(m+1 : ℕ)) : ℂ) * a * expTerm (a*(t : ℂ)) m
  let R := |r|+1
  let B (m : ℕ) := ‖a‖*‖expTerm ((‖a‖*R : ℝ) : ℂ) m‖
  have hB : Summable B := (expTerm_norm_summable _).mul_left _
  have hS (t : ℝ) : Summable (fun m => g m t) := by
    have h := (raiseAll_exp_hasSum l a t).summable
    exact (summable_nat_add_iff 1).mpr h
  have hEq : raisedExp l a = fun t => ∑' m, g m t := by
    funext t
    have h := raiseAll_exp_hasSum l a t
    rw [raisedExp, ← h.tsum_eq, h.summable.tsum_eq_zero_add]
    simp only [degreeMultiplier_zero hl, Complex.ofReal_zero, zero_mul, zero_add]
    rfl
  rw [hEq]
  exact hasDerivAt_tsum_of_isPreconnected (g := g) (g' := d) (t := Ioo (r-1) (r+1))
    hB isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun m t _ => by simpa only [g, d, mul_assoc] using
      (expTerm_succ_hasDeriv a m t).const_mul ((degreeMultiplier l (↑(m+1 : ℕ)) : ℝ) : ℂ))
    (fun m t ht => by
      have ht' : |t-r| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have htR : ‖t‖ ≤ R := by
        rw [Real.norm_eq_abs, show t = r+(t-r) by ring]
        exact (abs_add_le _ _).trans (add_le_add_right ht' _)
      have hNorm : ‖expTerm (a*(t : ℂ)) m‖ ≤ ‖expTerm ((‖a‖*R : ℝ) : ℂ) m‖ := by
        rw [expTerm, expTerm, norm_div, norm_div, norm_pow, norm_pow, norm_mul,
          Complex.norm_real, Complex.norm_real]
        rw [Real.norm_of_nonneg (by dsimp [R]; positivity : 0 ≤ ‖a‖*R)]
        gcongr
      simp only [d, B, norm_mul, Complex.norm_real]
      exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (degreeMultiplier_norm_le l (m+1)))
        hNorm (norm_nonneg _) (norm_nonneg _))
    (by constructor <;> linarith) (hS r) (by constructor <;> linarith)

private theorem weighted_raisedExp_hasSum (l : ℕ) (a : ℂ) (r : ℝ) :
    HasSum (fun m : ℕ => ((m : ℂ)+2) * (degreeMultiplier l m : ℂ) * expTerm (a*(r : ℂ)) m)
      (2*raisedExp l a r + (r : ℂ)*raisedExpSlope l a r) := by
  let b := a*(r : ℂ)
  let F (m : ℕ) := ((m : ℂ)*(degreeMultiplier l m : ℂ)) * expTerm b m
  have hd : Summable (fun m : ℕ => (degreeMultiplier l (↑(m+1 : ℕ)) : ℂ)*a*expTerm b m) := by
    refine Summable.of_norm_bounded ((expTerm_norm_summable b).mul_left ‖a‖) fun m => ?_
    simp only [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg _) (degreeMultiplier_norm_le l (m+1))) (norm_nonneg _)
  have hShift : HasSum (fun m => F (m+1)) ((r : ℂ)*raisedExpSlope l a r) := by
    refine (hd.hasSum.mul_left (r : ℂ)).congr_fun fun m => ?_
    have h : F (m+1) = (degreeMultiplier l (↑(m+1 : ℕ)) : ℂ) * (((m : ℂ)+1)*expTerm b (m+1)) := by
      simp only [F, Nat.cast_succ]
      ring
    rw [h, expTerm_succ_factor]
    unfold b
    ring
  have hF : HasSum F ((r : ℂ)*raisedExpSlope l a r) := by
    simpa only [F, Finset.sum_range_one, Nat.cast_zero, zero_mul, add_zero] using (hasSum_nat_add_iff (f := F) 1).mp hShift
  exact (((raiseAll_exp_hasSum l a r).mul_left (2 : ℂ)).add hF).congr_fun fun m => by
    dsimp [F, b]
    ring

/-- The angular optical curvature of one affine plane phase is the
second weighted derivative of the tensor radial master. -/
theorem tensorPhase_projection (j : ModeIndex) (hj : j.type ≠ .scalar) (e : Angle)
    {Z : Mat3} (hS : Zᵀ = Z) (hTr : Z.trace = 0) (hZ : e.val.ofLp ᵥ* Z = 0)
    (a : ℂ) (r : ℝ) :
    (a*(r : ℂ))^2/4 *
      (∫ n : Angle, (opticalModeWeight j e n Z : ℂ) *
        Complex.exp (a*(r : ℂ)*(zonalCoordinate e.val n.val : ℂ)) ∂solid) =
      ((4*Real.pi : ℝ) : ℂ) * (dot3 (tensorHarmonic modes j e.val) Z : ℂ) *
        (2*raisedExp j.degree a r + (r : ℂ)*raisedExpSlope j.degree a r) := by
  let z := a*(r : ℂ)
  let v (n : Angle) := zonalCoordinate e.val n.val
  let O (n : Angle) := opticalModeWeight j e n Z
  let T : ℂ := (dot3 (tensorHarmonic modes j e.val) Z : ℂ)
  let F (m : ℕ) (n : Angle) := (O n : ℂ)*expTerm (z*(v n : ℂ)) m
  have hO : Continuous O := opticalModeWeight_continuous j e Z
  have hv : Continuous v := by unfold v zonalCoordinate; fun_prop
  obtain ⟨M, hM⟩ := (HasCompactSupport.of_compactSpace O).exists_bound_of_continuous hO
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM e)
  let B (m : ℕ) := M*‖expTerm z m‖
  have hB : Summable B := (expTerm_norm_summable z).mul_left M
  have hInt : HasSum (fun m => ∫ n, F m n ∂solid)
      (∫ n : Angle, (O n : ℂ)*Complex.exp (z*(v n : ℂ)) ∂solid) := by
    apply hasSum_integral_of_dominated_convergence (fun m _ => B m)
    · intro m
      exact (show Continuous (F m) by unfold F expTerm; fun_prop).aestronglyMeasurable
    · intro m
      refine ae_of_all _ fun n => ?_
      have hV := zonalCoordinate_mem e n
      have hN : ‖expTerm (z*(v n : ℂ)) m‖ ≤ ‖expTerm z m‖ := by
        rw [mul_comm z, expTerm_scale, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hV.1]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hV.1 hV.2)
      simp only [F, norm_mul, Complex.norm_real, B]
      exact mul_le_mul (hM n) hN (norm_nonneg _) hM₀
    · exact ae_of_all _ fun _ => hB
    · exact integrable_const _
    · exact ae_of_all _ fun n => (hasSum_expTerm (z*(v n : ℂ))).mul_left (O n : ℂ)
  have hM₂ : 2 ≤ j.degree := j.high hj
  let G (m : ℕ) := ((m : ℂ)+2)*(degreeMultiplier j.degree m : ℂ)*expTerm z m
  have hG : HasSum G (2*raisedExp j.degree a r + (r : ℂ)*raisedExpSlope j.degree a r) :=
    weighted_raisedExp_hasSum j.degree a r
  have hG₀ : G 0 = 0 := by
    have h : degreeMultiplier j.degree 0 = 0 := by
      simpa only [Nat.cast_zero] using degreeMultiplier_zero (show 0 < j.degree by omega)
    simp only [G, Nat.cast_zero, h, Complex.ofReal_zero, mul_zero, zero_mul]
  have hG₁ : G 1 = 0 := by
    have h : degreeMultiplier j.degree 1 = 0 := by
      simpa only [Nat.cast_one] using degreeMultiplier_zero (show 1 < j.degree by omega)
    simp only [G, Nat.cast_one, h, Complex.ofReal_zero, mul_zero, zero_mul]
  have hTail : HasSum (fun m => G (m+2)) (2*raisedExp j.degree a r + (r : ℂ)*raisedExpSlope j.degree a r) := by
    apply (hasSum_nat_add_iff (f := G) 2).mpr
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, hG₀, hG₁,
      add_zero] using hG
  apply (hInt.mul_left (z^2/4)).unique
  refine (hTail.mul_left (((4*Real.pi : ℝ) : ℂ)*T)).congr_fun fun m => ?_
  have hPoint (n : Angle) : F m n = expTerm z m * ((v n^m*O n : ℝ) : ℂ) := by
    unfold F
    rw [mul_comm z, expTerm_scale, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  simp_rw [hPoint, integral_const_mul]
  rw [integral_complex_ofReal, tensorOpticalMode_zonalMoment j hj e m hS hTr hZ]
  rw [Complex.ofReal_mul]
  symm
  change (((4*Real.pi : ℝ) : ℂ)*T) * G (m+2) =
    z^2/4 * (expTerm z m * ((tensorOpticalCoefficient j.degree m : ℂ)*T))
  have h12 : ((m : ℂ)+1)*((m : ℂ)+2)*expTerm z (m+2) = z^2*expTerm z m := by
    calc
      _ = ((m : ℂ)+1)*(((m : ℂ)+2)*expTerm z (m+2)) := by ring
      _ = ((m : ℂ)+1)*(z*expTerm z (m+1)) := by
        have h := expTerm_succ_factor z (m+1)
        push_cast at h
        convert congrArg (fun t : ℂ => ((m : ℂ)+1)*t) h using 1; ring
      _ = _ := by rw [mul_left_comm, expTerm_succ_factor]; ring
  have h1 : (m : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have h2 : (m : ℂ)+2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m+1)
  dsimp only [G, tensorOpticalCoefficient]
  push_cast
  field_simp [h1,h2]
  linear_combination (T*((m : ℂ)+4)*(degreeMultiplier j.degree ((m : ℝ)+2) : ℂ)) * h12

end QG.Scalar.Measurements.Area.Cone
