import QG.Geometry.Hamiltonian.VolumeRay
import QG.Geometry.Constraints.MatrixCalc

/-! Inverse and volume coefficients for an arbitrary affine matrix ray. -/

noncomputable section

open Filter Matrix
open scoped Topology

namespace QG.Geometry
open ScalarModel

private theorem affine_inverse_analytic (M : Mat3) :
    RayMat (fun t : ℝ => (1 + t • M)⁻¹) := by
  simpa only [metricRay, add_zero, one_smul] using
    metricRay_inverse_analytic M (u := fun _ => 0) analyticAt_const rfl

private theorem affine_volume_analytic (M : Mat3) :
    AnalyticAt ℝ (fun t : ℝ => Real.sqrt (1 + t • M).det) 0 := by
  have h := volumeRay_analytic M (u := fun _ => 0) analyticAt_const rfl
  change AnalyticAt ℝ (fun t => Real.sqrt (metricRay M (fun _ => 0) t).det) 0 at h
  simpa only [metricRay, add_zero, one_smul] using h

private theorem affine_det_differentiable (M : Mat3) :
    Differentiable ℝ (fun t : ℝ => (1 + t • M).det) := by
  simp only [Matrix.det_fin_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

private theorem affine_det_pos (M : Mat3) : ∀ᶠ t : ℝ in 𝓝 0, 0 < (1 + t • M).det :=
  ((affine_det_differentiable M) 0).continuousAt.eventually (lt_mem_nhds (by simp))

private theorem affine_coeff (M : Mat3) (n : ℕ) :
    matCoeff n (fun t : ℝ => 1 + t • M) =
      (if n = 0 then 1 else 0) + (if n = 1 then M else 0) := by
  ext i j
  have hproduct : rayCoeff n (fun t : ℝ => t * M i j) = rayCoeff n id * M i j := by
    simpa only [id_eq, mul_comm] using rayCoeff_scale n (M i j) id
  have hlin : AnalyticAt ℝ (fun t : ℝ => t * M i j) 0 := analyticAt_id.mul analyticAt_const
  simp only [matCoeff_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [rayCoeff_add n (f := fun _ => (1 : Mat3) i j) analyticAt_const hlin, rayCoeff_const,
    hproduct, show rayCoeff n id = _ from rayCoeff_id n]
  by_cases h₀ : n = 0 <;> by_cases h₁ : n = 1 <;> simp_all

theorem inverse_series (M : Mat3) (n : ℕ) :
    matCoeff n (fun t : ℝ => (1 + t • M)⁻¹) = (-M) ^ n := by
  let A (t : ℝ) : Mat3 := 1 + t • M
  let B (t : ℝ) : Mat3 := (A t)⁻¹
  have hA : RayMat A := fun _ _ => analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have hB : RayMat B := affine_inverse_analytic M
  have hprod : (fun t => A t * B t) =ᶠ[𝓝 0] fun _ => (1 : Mat3) := by
    filter_upwards [affine_det_pos M] with t ht
    exact Matrix.mul_nonsing_inv (A t) (isUnit_iff_ne_zero.mpr ht.ne')
  have hzero (n : ℕ) : matCoeff (n + 1) (fun t => A t * B t) = 0 := by
    ext i j
    have he := hprod.mono fun _ ht => congrArg (fun N : Mat3 => N i j) ht
    rw [matCoeff_apply, rayCoeff_congr (n + 1) he, rayCoeff_const]
    simp
  have hc (n : ℕ) : matCoeff n A =
      (if n = 0 then 1 else 0) + (if n = 1 then M else 0) := affine_coeff M n
  have hrec (n : ℕ) : matCoeff (n + 1) B = -M * matCoeff n B := by
    have h := (hA.coeff_mul hB (n + 1)).symm.trans (hzero n)
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero] at h
    · simp [hc] at h
      simpa only [neg_mul] using eq_neg_of_add_eq_zero_right h
    · intro k _
      simp [hc]
  change matCoeff n B = _
  induction n with
  | zero => simp [matCoeff_zero, B, A]
  | succ n ih => rw [hrec, ih, pow_succ']

def volumeTerm (M : Mat3) (n : ℕ) : ℝ :=
  rayCoeff n (fun t : ℝ => Real.sqrt (1 + t • M).det)

theorem volumeTerm_zero (M : Mat3) : volumeTerm M 0 = 1 := by
  simp [volumeTerm, rayCoeff_zero]

private theorem affine_det_deriv (M : Mat3) (t : ℝ) (ht : (1 + t • M).det ≠ 0) :
    HasDerivAt (fun s : ℝ => (1 + s • M).det)
      ((1 + t • M).det * (((1 + t • M)⁻¹) * M).trace) t := by
  let p : Space3 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let x : Space3 := t • axis 0
  let A (y : Space3) : Mat3 := 1 + p y • M
  let d (s : ℝ) : ℝ := (1 + s • M).det
  have hp : p (axis 0) = 1 := by simp [p, axis]
  have hx : p x = t := by simp [x, hp, smul_eq_mul]
  have hA : MatSmooth 1 A := by
    intro i j
    change ContDiff ℝ 1 (fun y => (1 : Mat3) i j + p y * M i j)
    fun_prop
  have hM : matD A 0 x = M := by
    ext i j
    have hd := (p.hasFDerivAt (x := x)).mul_const (M i j) |>.const_add ((1 : Mat3) i j)
    change fderiv ℝ (fun y => (1 : Mat3) i j + p y * M i j) x (axis 0) = _
    simp only [hd.fderiv, _root_.smul_apply, smul_eq_mul, hp, mul_one]
  have hd : HasDerivAt d (deriv d (p x)) (p x) :=
    ((affine_det_differentiable M) (p x)).hasDerivAt
  have hcomp := hd.hasFDerivAt.comp x p.hasFDerivAt
  have hpartial : partialD (fun y => (A y).det) 0 x = deriv d t := by
    change fderiv ℝ (d ∘ p) x (axis 0) = _
    simp [hcomp.fderiv, hp, hx]
  have hu : IsUnit (A x).det := isUnit_iff_ne_zero.mpr (by simpa only [A, hx] using ht)
  have he := partialD_det hA 0 x hu
  rw [hpartial, hM, Matrix.trace_mul_comm M, show A x = 1 + t • M from by simp only [A, hx]] at he
  rwa [hx, he] at hd

private theorem rayCoeff_deriv (f : ℝ → ℝ) (n : ℕ) :
    rayCoeff n (deriv f) = (n + 1 : ℝ) * rayCoeff (n + 1) f := by
  rw [rayCoeff, rayCoeff, ← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hs : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem inverse_trace_coeff (M : Mat3) (k : ℕ) :
    rayCoeff k (fun t : ℝ => ((1 + t • M)⁻¹ * M).trace) =
      (-1 : ℝ) ^ k * (M ^ (k + 1)).trace := by
  let B (t : ℝ) : Mat3 := (1 + t • M)⁻¹
  let C : ℝ → Mat3 := fun _ => M
  have hB : RayMat B := affine_inverse_analytic M
  have hC : RayMat C := fun _ _ => analyticAt_const
  have hc (n : ℕ) : matCoeff n C = if n = 0 then M else 0 := by
    ext i j
    rw [matCoeff_apply, show (fun t => C t i j) = (fun _ => M i j) from rfl, rayCoeff_const]
    split <;> rfl
  have hp : matCoeff k (fun t => B t * C t) = matCoeff k B * M := by
    rw [hB.coeff_mul hC, Finset.sum_range_succ, Finset.sum_eq_zero]
    · simp [hc]
    · intro i hi
      have hki : k - i ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)
      simp [hc, hki]
  have hs : -M = (-1 : ℝ) • M := (neg_one_smul ℝ M).symm
  change rayCoeff k (fun t => (B t * C t).trace) = _
  rw [(hB.mul hC).coeff_trace, hp, show matCoeff k B = (-M)^k from inverse_series M k,
    hs, smul_pow, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← pow_succ]

theorem volumeTerm_succ (M : Mat3) (n : ℕ) :
    volumeTerm M (n + 1) =
      (∑ k ∈ Finset.range (n + 1), (-1 : ℝ)^k * (M^(k + 1)).trace *
        volumeTerm M (n - k)) / (2 * (n + 1 : ℝ)) := by
  let v (t : ℝ) := Real.sqrt (1 + t • M).det
  let g (t : ℝ) := ((1 + t • M)⁻¹ * M).trace
  have hv : AnalyticAt ℝ v 0 := affine_volume_analytic M
  have hg : AnalyticAt ℝ g 0 := ((affine_inverse_analytic M).mul
    (B := fun _ => M) (fun _ _ => analyticAt_const)).trace
  have he : deriv v =ᶠ[𝓝 0] fun t => g t * v t / 2 := by
    filter_upwards [affine_det_pos M] with t ht
    have hd := (affine_det_deriv M t ht.ne').sqrt ht.ne'
    have hs : v t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
    have hsq : v t ^ 2 = (1 + t • M).det := Real.sq_sqrt ht.le
    change deriv v t = g t * v t / 2
    rw [hd.deriv]
    change (1 + t • M).det * g t / (2 * v t) = _
    rw [← hsq]
    field_simp
  have h := rayCoeff_congr n he
  rw [rayCoeff_deriv, rayCoeff_div, rayCoeff_mul n hg hv] at h
  have htrace (k : ℕ) : rayCoeff k g = (-1 : ℝ)^k * (M^(k + 1)).trace :=
    inverse_trace_coeff M k
  simp only [htrace] at h
  change rayCoeff (n + 1) v = _
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  apply (eq_div_iff (mul_ne_zero (by norm_num) hn)).2
  change _ = ∑ k ∈ Finset.range (n + 1), (-1 : ℝ)^k * (M^(k + 1)).trace * rayCoeff (n - k) v
  linarith only [h]

def densityTerm (M : Mat3) (n : ℕ) : Mat3 :=
  ∑ k ∈ Finset.range (n + 1), volumeTerm M (n - k) • (-M)^k

theorem density_series (M : Mat3) (n : ℕ) :
    matCoeff n (fun t : ℝ => Real.sqrt (1 + t • M).det • (1 + t • M)⁻¹) = densityTerm M n := by
  rw [(affine_inverse_analytic M).coeff_smul (affine_volume_analytic M), densityTerm]
  simp only [inverse_series]
  change (∑ k ∈ Finset.range (n + 1), volumeTerm M k • (-M)^(n - k)) = _
  rw [← Finset.sum_range_reflect (fun k => volumeTerm M k • (-M)^(n - k)) (n + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  change volumeTerm M (n - k) • (-M)^(n - (n - k)) = _
  rw [Nat.sub_sub_self (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]

end QG.Geometry
