import QG.Geometry.Hamiltonian.MatrixRay
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Taylor coefficients of the metric and volume factors along a traceless metric ray. -/

noncomputable section
open Filter Matrix
open scoped Topology
namespace QG.Geometry
open ScalarModel

def metricRay (Q : Mat3) (u : ℝ → ℝ) (t : ℝ) : Mat3 :=
  (1 + u t) • 1 + t • Q

def volumeRay (Q : Mat3) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (metricRay Q u t).det

def inverseVolumeRay (Q : Mat3) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  (volumeRay Q u t)⁻¹

def volumeMetricRay (Q : Mat3) (u : ℝ → ℝ) (t : ℝ) : Mat3 :=
  volumeRay Q u t • (metricRay Q u t)⁻¹

variable {Q : Mat3} {u : ℝ → ℝ}

private theorem one_add_analytic (hu : AnalyticAt ℝ u 0) :
    AnalyticAt ℝ (fun t => 1 + u t) 0 :=
  analyticAt_const.add hu

private theorem rayCoeff_mul_const (n : ℕ) (r : ℝ) (f : ℝ → ℝ) :
    rayCoeff n (fun t => f t * r) = rayCoeff n f * r := by
  simpa only [mul_comm] using rayCoeff_scale n r f

theorem metricRay_analytic (Q : Mat3) (hu : AnalyticAt ℝ u 0) : RayMat (metricRay Q u) := by
  intro i j
  exact ((one_add_analytic hu).mul analyticAt_const).add (analyticAt_id.mul analyticAt_const)

theorem metricRay_zero (Q : Mat3) (hu₀ : u 0 = 0) : metricRay Q u 0 = 1 := by
  simp [metricRay, hu₀]

private theorem metricRay_coeff_apply (Q : Mat3) (hu : AnalyticAt ℝ u 0) (n : ℕ)
    (i j : Axis) :
    matCoeff n (metricRay Q u) i j =
      ((if n = 0 then 1 else 0) + rayCoeff n u) * (1 : Mat3) i j +
        (if n = 1 then 1 else 0) * Q i j := by
  simp only [matCoeff_apply, metricRay, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hs : AnalyticAt ℝ (fun t => (1 + u t) * (1 : Mat3) i j) 0 :=
    (one_add_analytic hu).mul analyticAt_const
  have hx : AnalyticAt ℝ (fun t => t * Q i j) 0 := analyticAt_id.mul analyticAt_const
  rw [rayCoeff_add n hs hx,
    rayCoeff_mul_const, rayCoeff_mul_const, rayCoeff_add n analyticAt_const hu,
    rayCoeff_const, rayCoeff_id]

theorem metricRay_coefficients (Q : Mat3) (hu : AnalyticAt ℝ u 0) (hu₀ : u 0 = 0)
    (hu₁ : rayCoeff 1 u = 0) :
    matCoeff 0 (metricRay Q u) = 1 ∧ matCoeff 1 (metricRay Q u) = Q ∧
      matCoeff 2 (metricRay Q u) = rayCoeff 2 u • 1 ∧
      matCoeff 3 (metricRay Q u) = rayCoeff 3 u • 1 := by
  refine ⟨by rw [matCoeff_zero, metricRay_zero Q hu₀], ?_, ?_, ?_⟩ <;>
    ext i j <;> simp [metricRay_coeff_apply Q hu, hu₁, Matrix.smul_apply]

private theorem determinant_analytic {A : ℝ → Mat3} (hA : RayMat A) :
    AnalyticAt ℝ (fun t => (A t).det) 0 := by
  simp only [Matrix.det_fin_three]
  exact (((((hA 0 0).mul (hA 1 1) |>.mul (hA 2 2)).sub
    ((hA 0 0).mul (hA 1 2) |>.mul (hA 2 1))).sub
    ((hA 0 1).mul (hA 1 0) |>.mul (hA 2 2))).add
    ((hA 0 1).mul (hA 1 2) |>.mul (hA 2 0))).add
    ((hA 0 2).mul (hA 1 0) |>.mul (hA 2 1)) |>.sub
    ((hA 0 2).mul (hA 1 1) |>.mul (hA 2 0))

private theorem determinantRay_pos (Q : Mat3) (hu : AnalyticAt ℝ u 0) (hu₀ : u 0 = 0) :
    ∀ᶠ t in 𝓝 0, 0 < (metricRay Q u t).det := by
  have h : 0 < (metricRay Q u 0).det := by simp [metricRay_zero Q hu₀]
  exact (determinant_analytic (metricRay_analytic Q hu)).continuousAt.eventually
    (lt_mem_nhds h)

theorem metricRay_inverse_analytic (Q : Mat3) (hu : AnalyticAt ℝ u 0) (hu₀ : u 0 = 0) :
    RayMat (fun t => (metricRay Q u t)⁻¹) := by
  have hdet := determinant_analytic (metricRay_analytic Q hu)
  have hd : (metricRay Q u 0).det ≠ 0 := by simp [metricRay_zero Q hu₀]
  have hadj (i j : Axis) : AnalyticAt ℝ (fun t => (metricRay Q u t).adjugate i j) 0 := by
    simp only [Matrix.adjugate_apply]
    apply determinant_analytic
    intro a b
    simp only [Matrix.updateRow_apply]
    split
    · exact analyticAt_const
    · exact metricRay_analytic Q hu a b
  intro i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact (hdet.inv hd).mul (hadj i j)

theorem volumeRay_zero (Q : Mat3) (hu₀ : u 0 = 0) : volumeRay Q u 0 = 1 := by
  simp [volumeRay, metricRay_zero Q hu₀]

theorem volumeRay_analytic (Q : Mat3) (hu : AnalyticAt ℝ u 0) (hu₀ : u 0 = 0) :
    AnalyticAt ℝ (volumeRay Q u) 0 := by
  have hd : 0 < (metricRay Q u 0).det := by simp [metricRay_zero Q hu₀]
  have hlog := (determinant_analytic (metricRay_analytic Q hu)).log hd
  have hexp : AnalyticAt ℝ (fun t => Real.exp (Real.log (metricRay Q u t).det * (1 / 2))) 0 :=
    analyticAt_rexp.comp (hlog.mul analyticAt_const)
  refine hexp.congr ?_
  filter_upwards [determinantRay_pos Q hu hu₀] with t ht
  exact ((Real.sqrt_eq_rpow _).trans (Real.rpow_def_of_pos ht _)).symm

theorem inverseVolumeRay_analytic (Q : Mat3) (hu : AnalyticAt ℝ u 0) (hu₀ : u 0 = 0) :
    AnalyticAt ℝ (inverseVolumeRay Q u) 0 :=
  (volumeRay_analytic Q hu hu₀).inv (by simp [volumeRay_zero Q hu₀])

theorem volumeMetricRay_analytic (Q : Mat3) (hu : AnalyticAt ℝ u 0) (hu₀ : u 0 = 0) :
    RayMat (volumeMetricRay Q u) :=
  (metricRay_inverse_analytic Q hu hu₀).smul (volumeRay_analytic Q hu hu₀)

theorem metricRay_determinant (hQ : Q.trace = 0) (u : ℝ → ℝ) (t : ℝ) :
    (metricRay Q u t).det =
      (1 + u t)^3 - (1 + u t) * t^2 * (Q * Q).trace / 2 + t^3 * Q.det := by
  simp [Matrix.trace, Fin.sum_univ_three] at hQ
  simp [metricRay, Matrix.det_fin_three, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_three]
  linear_combination ((1 + u t)^2 * t + (1 + u t) * t^2 *
    (Q 0 0 + Q 1 1 + Q 2 2) / 2) * hQ

private theorem determinantRay_coefficients (hQ : Q.trace = 0) (hu : AnalyticAt ℝ u 0)
    (hu₀ : u 0 = 0) (hu₁ : rayCoeff 1 u = 0) :
    let d := fun t => (metricRay Q u t).det
    rayCoeff 1 d = 0 ∧ rayCoeff 2 d = 3 * rayCoeff 2 u - (Q * Q).trace / 2 ∧
      rayCoeff 3 d = 3 * rayCoeff 3 u + Q.det := by
  let s : ℝ → ℝ := fun t => 1 + u t
  let x : ℝ → ℝ := fun t => t
  let s₂ : ℝ → ℝ := fun t => s t * s t
  let s₃ : ℝ → ℝ := fun t => s₂ t * s t
  let x₂ : ℝ → ℝ := fun t => x t * x t
  let x₃ : ℝ → ℝ := fun t => x₂ t * x t
  let sx₂ : ℝ → ℝ := fun t => s t * x₂ t
  have hs : AnalyticAt ℝ s 0 := one_add_analytic hu
  have hx : AnalyticAt ℝ x 0 := analyticAt_id
  have hs₂ : AnalyticAt ℝ s₂ 0 := hs.mul hs
  have hs₃ : AnalyticAt ℝ s₃ 0 := hs₂.mul hs
  have hx₂ : AnalyticAt ℝ x₂ 0 := hx.mul hx
  have hx₃ : AnalyticAt ℝ x₃ 0 := hx₂.mul hx
  have hsx₂ : AnalyticAt ℝ sx₂ 0 := hs.mul hx₂
  have hquad : AnalyticAt ℝ (fun t => ((Q * Q).trace / 2) * sx₂ t) 0 :=
    analyticAt_const.mul hsx₂
  have hcubic : AnalyticAt ℝ (fun t => Q.det * x₃ t) 0 := analyticAt_const.mul hx₃
  have hsub : AnalyticAt ℝ (fun t => s₃ t - ((Q * Q).trace / 2) * sx₂ t) 0 := hs₃.sub hquad
  have hdet : (fun t => (metricRay Q u t).det) =
      fun t => s₃ t - ((Q * Q).trace / 2) * sx₂ t + Q.det * x₃ t := by
    funext t
    rw [metricRay_determinant hQ]
    dsimp [s, x, s₂, s₃, x₂, x₃, sx₂]
    ring
  have hc (n : ℕ) : (rayCoeff n fun t => (metricRay Q u t).det) =
      rayCoeff n s₃ - ((Q * Q).trace / 2) * rayCoeff n sx₂ + Q.det * rayCoeff n x₃ := by
    rw [hdet, rayCoeff_add n hsub hcubic,
      rayCoeff_sub n hs₃ hquad, rayCoeff_scale, rayCoeff_scale]
  have hsC (n : ℕ) : rayCoeff n s = (if n = 0 then 1 else 0) + rayCoeff n u := by
    rw [show s = fun t => 1 + u t from rfl, rayCoeff_add n analyticAt_const hu, rayCoeff_const]
  have hs₂C (n : ℕ) : rayCoeff n s₂ = _ := rayCoeff_mul n hs hs
  have hs₃C (n : ℕ) : rayCoeff n s₃ = _ := rayCoeff_mul n hs₂ hs
  have hx₂C (n : ℕ) : rayCoeff n x₂ = _ := rayCoeff_mul n hx hx
  have hx₃C (n : ℕ) : rayCoeff n x₃ = _ := rayCoeff_mul n hx₂ hx
  have hsx₂C (n : ℕ) : rayCoeff n sx₂ = _ := rayCoeff_mul n hs hx₂
  have hxC (n : ℕ) : rayCoeff n x = _ := rayCoeff_id n
  change rayCoeff 1 _ = 0 ∧ rayCoeff 2 _ = _ ∧ rayCoeff 3 _ = _
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [hc, hs₃C, hs₂C, hx₃C, hsx₂C, hx₂C, hxC, hsC,
      Finset.sum_range_succ, rayCoeff_zero, hu₀, hu₁] <;> ring

theorem volumeRay_coefficients (hQ : Q.trace = 0) (hu : AnalyticAt ℝ u 0)
    (hu₀ : u 0 = 0) (hu₁ : rayCoeff 1 u = 0) :
    rayCoeff 0 (volumeRay Q u) = 1 ∧ rayCoeff 1 (volumeRay Q u) = 0 ∧
    rayCoeff 2 (volumeRay Q u) = 3 * rayCoeff 2 u / 2 - (Q * Q).trace / 4 ∧
    rayCoeff 3 (volumeRay Q u) = 3 * rayCoeff 3 u / 2 + Q.det / 2 := by
  let v := volumeRay Q u
  have hv : AnalyticAt ℝ v 0 := volumeRay_analytic Q hu hu₀
  have hv₀ : rayCoeff 0 v = 1 := (rayCoeff_zero v).trans (volumeRay_zero Q hu₀)
  have hsq : (fun t => v t * v t) =ᶠ[𝓝 0] fun t => (metricRay Q u t).det := by
    filter_upwards [determinantRay_pos Q hu hu₀] with t ht
    exact Real.mul_self_sqrt ht.le
  obtain ⟨hd₁, hd₂, hd₃⟩ := determinantRay_coefficients hQ hu hu₀ hu₁
  have hd (n : ℕ) := rayCoeff_congr n hsq
  have hv₁ : rayCoeff 1 v = 0 := by
    have he := (hd 1).trans hd₁
    rw [rayCoeff_mul 1 hv hv] at he
    norm_num [Finset.sum_range_succ, hv₀] at he
    linarith
  refine ⟨hv₀, hv₁, ?_, ?_⟩
  · have he := (hd 2).trans hd₂
    rw [rayCoeff_mul 2 hv hv] at he
    norm_num [Finset.sum_range_succ, hv₀, hv₁] at he
    linarith
  · have he := (hd 3).trans hd₃
    rw [rayCoeff_mul 3 hv hv] at he
    norm_num [Finset.sum_range_succ, hv₀, hv₁] at he
    linarith

theorem inverseVolumeRay_coefficients (hQ : Q.trace = 0) (hu : AnalyticAt ℝ u 0)
    (hu₀ : u 0 = 0) (hu₁ : rayCoeff 1 u = 0) :
    rayCoeff 0 (inverseVolumeRay Q u) = 1 ∧ rayCoeff 1 (inverseVolumeRay Q u) = 0 ∧
    rayCoeff 2 (inverseVolumeRay Q u) = -rayCoeff 2 (volumeRay Q u) ∧
    rayCoeff 3 (inverseVolumeRay Q u) = -rayCoeff 3 (volumeRay Q u) := by
  let v := volumeRay Q u
  let w := inverseVolumeRay Q u
  have hv : AnalyticAt ℝ v 0 := volumeRay_analytic Q hu hu₀
  have hw : AnalyticAt ℝ w 0 := inverseVolumeRay_analytic Q hu hu₀
  obtain ⟨hv₀, hv₁, _, _⟩ : rayCoeff 0 v = 1 ∧ rayCoeff 1 v = 0 ∧ _ :=
    volumeRay_coefficients hQ hu hu₀ hu₁
  have hw₀ : rayCoeff 0 w = 1 := by simp [w, rayCoeff_zero, inverseVolumeRay, volumeRay_zero Q hu₀]
  have hinv : (fun t => v t * w t) =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
    filter_upwards [determinantRay_pos Q hu hu₀] with t ht
    exact mul_inv_cancel₀ (Real.sqrt_pos.2 ht).ne'
  have he (n : ℕ) : (∑ i ∈ Finset.range (n + 1), rayCoeff i v * rayCoeff (n - i) w) =
      if n = 0 then 1 else 0 := by
    rw [← rayCoeff_mul n hv hw, rayCoeff_congr n hinv, rayCoeff_const]
  have hw₁ : rayCoeff 1 w = 0 := by
    simpa [Finset.sum_range_succ, hv₀, hv₁, hw₀] using he 1
  refine ⟨hw₀, hw₁, ?_, ?_⟩
  · have h := he 2
    norm_num [Finset.sum_range_succ, hv₀, hv₁, hw₀, hw₁] at h
    linarith
  · have h := he 3
    norm_num [Finset.sum_range_succ, hv₀, hv₁, hw₀, hw₁] at h
    linarith

theorem metricRay_inverse_coefficients (Q : Mat3) (hu : AnalyticAt ℝ u 0) (hu₀ : u 0 = 0)
    (hu₁ : rayCoeff 1 u = 0) :
    let B := fun t => (metricRay Q u t)⁻¹
    matCoeff 0 B = 1 ∧ matCoeff 1 B = -Q ∧
    matCoeff 2 B = Q * Q - rayCoeff 2 u • 1 ∧
    matCoeff 3 B = -(Q * Q * Q) + (2 * rayCoeff 2 u) • Q - rayCoeff 3 u • 1 := by
  let H := metricRay Q u
  let B := fun t => (H t)⁻¹
  let U := rayCoeff 2 u
  let V := rayCoeff 3 u
  change matCoeff 0 B = 1 ∧ matCoeff 1 B = -Q ∧ matCoeff 2 B = Q * Q - U • 1 ∧
    matCoeff 3 B = -(Q * Q * Q) + (2 * U) • Q - V • 1
  have hH : RayMat H := metricRay_analytic Q hu
  have hB : RayMat B := metricRay_inverse_analytic Q hu hu₀
  obtain ⟨hH₀, hH₁, hH₂, hH₃⟩ : matCoeff 0 H = 1 ∧ matCoeff 1 H = Q ∧
      matCoeff 2 H = U • 1 ∧ matCoeff 3 H = V • 1 := metricRay_coefficients Q hu hu₀ hu₁
  have hB₀ : matCoeff 0 B = 1 := by simp [matCoeff_zero, B, H, metricRay_zero Q hu₀]
  have hinv : (fun t => H t * B t) =ᶠ[𝓝 0] fun _ => (1 : Mat3) := by
    filter_upwards [determinantRay_pos Q hu hu₀] with t ht
    exact (H t).mul_nonsing_inv (isUnit_iff_ne_zero.mpr ht.ne')
  have he (n : ℕ) (hn : n ≠ 0) :
      (∑ i ∈ Finset.range (n + 1), matCoeff i H * matCoeff (n - i) B) = 0 := by
    rw [← hH.coeff_mul hB]
    ext i j
    have hij : (fun t => (H t * B t) i j) =ᶠ[𝓝 0] fun _ => (1 : Mat3) i j :=
      hinv.mono fun _ ht => congrArg (fun A : Mat3 => A i j) ht
    rw [matCoeff_apply, rayCoeff_congr n hij, rayCoeff_const, ite_eq_right hn, Matrix.zero_apply]
  have hB₁ : matCoeff 1 B = -Q := by
    have h := he 1 (by decide)
    norm_num [Finset.sum_range_succ, hH₀, hH₁, hB₀] at h
    exact eq_neg_of_add_eq_zero_left h
  have hB₂ : matCoeff 2 B = Q * Q - U • 1 := by
    have h := he 2 (by decide)
    norm_num [Finset.sum_range_succ, hH₀, hH₁, hH₂, hB₀, hB₁] at h
    calc
      _ = (matCoeff 2 B + -(Q * Q) + U • 1) + (Q * Q - U • 1) := by abel
      _ = _ := by rw [h, zero_add]
  refine ⟨hB₀, hB₁, hB₂, ?_⟩
  have h := he 3 (by decide)
  norm_num [Finset.sum_range_succ, hH₀, hH₁, hH₂, hH₃, hB₀, hB₁, hB₂,
    mul_sub, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc] at h
  calc
    _ = (matCoeff 3 B + (Q * Q * Q - U • Q) + -(U • Q) + V • 1) +
        (-(Q * Q * Q) + (2 * U) • Q - V • 1) := by module
    _ = _ := by rw [h, zero_add]

theorem volumeMetricRay_coefficients (hQ : Q.trace = 0) (hu : AnalyticAt ℝ u 0)
    (hu₀ : u 0 = 0) (hu₁ : rayCoeff 1 u = 0) :
    matCoeff 0 (volumeMetricRay Q u) = 1 ∧ matCoeff 1 (volumeMetricRay Q u) = -Q ∧
    matCoeff 2 (volumeMetricRay Q u) =
      Q * Q + (rayCoeff 2 u / 2 - (Q * Q).trace / 4) • 1 ∧
    matCoeff 3 (volumeMetricRay Q u) =
      -(Q * Q * Q) + (rayCoeff 2 u / 2 + (Q * Q).trace / 4) • Q +
        (rayCoeff 3 u / 2 + Q.det / 2) • 1 := by
  have hB := metricRay_inverse_analytic Q hu hu₀
  have hv := volumeRay_analytic Q hu hu₀
  obtain ⟨hB₀, hB₁, hB₂, hB₃⟩ := metricRay_inverse_coefficients Q hu hu₀ hu₁
  obtain ⟨hv₀, hv₁, hv₂, hv₃⟩ := volumeRay_coefficients hQ hu hu₀ hu₁
  have hc (n : ℕ) : matCoeff n (volumeMetricRay Q u) =
      ∑ i ∈ Finset.range (n + 1), rayCoeff i (volumeRay Q u) •
        matCoeff (n - i) (fun t => (metricRay Q u t)⁻¹) := hB.coeff_smul hv n
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [hc, Finset.sum_range_succ, hB₀, hB₁, hB₂, hB₃, hv₀, hv₁, hv₂, hv₃] <;> module

end QG.Geometry
