import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceLongitudinalNormalization

/-! Smooth Green matrices for the longitudinal operator, with estimates
uniform in the regularization radius away from the kernel pole. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Geometry
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private radiusSq radiusPower radiusSq_pos radiusPower_smooth partialD_radiusPower
  lap_regularized_radius radiusPower_shift_one from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceLongitudinalNormalization
open private partialD_coord norm_kr_le_one from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceLongitudinalKernel

def regularizedLongitudinalGreen (ε : ℝ) (i j : Axis) : Function3 :=
  fun x => (32 * Real.pi)⁻¹ * smoothLongitudinalNumerator (radiusPower ε (1 / 2)) j i x

theorem regularizedLongitudinalGreen_eq {ε : ℝ} (hε : 0 < ε) (i j : Axis) (x : Space3) :
    regularizedLongitudinalGreen ε i j x =
      ((7 * kr i j) * radiusPower ε (-1 / 2) x +
        (4 * kr i j) * ε ^ 2 * radiusPower ε (-3 / 2) x +
        x i * x j * radiusPower ε (-3 / 2) x) / (32 * Real.pi) := by
  have hc : DifferentiableAt ℝ (fun y : Space3 => y j) x :=
    (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ).differentiableAt
  have hP : DifferentiableAt ℝ (radiusPower ε (-1 / 2)) x :=
    (radiusPower_smooth hε _ (n := 1)).differentiable one_ne_zero x
  have hFirst : partialD (radiusPower ε (1 / 2)) j =
      fun y => y j * radiusPower ε (-1 / 2) y := by
    funext y
    rw [partialD_radiusPower hε]
    norm_num
  rw [regularizedLongitudinalGreen, smoothLongitudinalNumerator, lap_regularized_radius hε, hFirst,
    partialD_mul hc hP, partialD_coord, partialD_radiusPower hε]
  have hkr : kr j i = kr i j := by simp only [kr, eq_comm (a := j)]
  rw [hkr]
  norm_num
  ring

theorem regularizedLongitudinalGreen_smooth {ε : ℝ} (hε : 0 < ε)
    (i j : Axis) {n : WithTop ℕ∞} : ContDiff ℝ n (regularizedLongitudinalGreen ε i j) := by
  rw [funext (regularizedLongitudinalGreen_eq hε i j)]
  have hc (k : Axis) : ContDiff ℝ n (fun x : Space3 => x k) :=
    (EuclideanSpace.proj k : Space3 →L[ℝ] ℝ).contDiff
  exact (((contDiff_const.mul (radiusPower_smooth hε _)).add
    (contDiff_const.mul (radiusPower_smooth hε _))).add
    (((hc i).mul (hc j)).mul (radiusPower_smooth hε _))).div_const _

theorem vectorLap_regularizedLongitudinalGreen {ε : ℝ} (hε : 0 < ε) (i j : Axis) (x : Space3) :
    vectorLap (fun k => regularizedLongitudinalGreen ε k j) i x =
      -kr i j * regularizedNewtonMass ε x := by
  have hScale (ρ : Vector3) (c : ℝ) :
      vectorLap (fun k z => c * ρ k z) i x = c * vectorLap ρ i x := by
    have hdiv : divergence (fun k z => c * ρ k z) = fun z => c * divergence ρ z := by
      funext z
      simp only [divergence, partialD_scale, ← Finset.mul_sum]
    simp only [vectorLap, grad2, hdiv, partialD_scale, ← Finset.mul_sum]
    ring
  rw [show (fun k => regularizedLongitudinalGreen ε k j) =
    fun k z => (32 * Real.pi)⁻¹ * smoothLongitudinalNumerator (radiusPower ε (1 / 2)) j k z from rfl,
    hScale, vectorLap_smoothLongitudinalNumerator (radiusPower_smooth hε _),
    bilaplacian_regularized_radius hε, regularizedNewtonMass]
  ring

theorem partialD_regularizedLongitudinalGreen {ε : ℝ} (hε : 0 < ε) (i j k : Axis) (x : Space3) :
    partialD (regularizedLongitudinalGreen ε i j) k x =
      (-7 * kr i j * x k * radiusPower ε (-3 / 2) x +
        (kr i k * x j + x i * kr j k) * radiusPower ε (-3 / 2) x -
        3 * (x i * x j * x k) * radiusPower ε (-5 / 2) x -
        12 * kr i j * ε ^ 2 * x k * radiusPower ε (-5 / 2) x) / (32 * Real.pi) := by
  have hdiff (p : ℝ) : DifferentiableAt ℝ (radiusPower ε p) x :=
    (radiusPower_smooth hε _ (n := 1)).differentiable one_ne_zero x
  have hc (l : Axis) : DifferentiableAt ℝ (fun y : Space3 => y l) x :=
    (EuclideanSpace.proj l : Space3 →L[ℝ] ℝ).differentiableAt
  have h₁ := (hdiff (-1 / 2)).const_mul (7 * kr i j)
  have h₂ := (hdiff (-3 / 2)).const_mul (4 * kr i j * ε ^ 2)
  have h₃ : DifferentiableAt ℝ (fun y : Space3 => y i * y j * radiusPower ε (-3 / 2) y) x :=
    ((hc i).mul (hc j)).mul (hdiff (-3 / 2))
  rw [funext (regularizedLongitudinalGreen_eq hε i j)]
  have h12 : DifferentiableAt ℝ (fun y => 7 * kr i j * radiusPower ε (-1 / 2) y +
      4 * kr i j * ε ^ 2 * radiusPower ε (-3 / 2) y) x := h₁.add h₂
  simp only [div_eq_mul_inv (_ + _) (32 * Real.pi), mul_comm (_ + _) (32 * Real.pi)⁻¹, partialD_scale]
  rw [partialD, fderiv_fun_add h12 h₃, fderiv_fun_add h₁ h₂, add_apply, add_apply]
  change (32 * Real.pi)⁻¹ * ((partialD (fun y => (7 * kr i j) * radiusPower ε (-1 / 2) y) k x +
    partialD (fun y => (4 * kr i j * ε ^ 2) * radiusPower ε (-3 / 2) y) k x) +
    partialD (fun y => (y i * y j) * radiusPower ε (-3 / 2) y) k x) = _
  have hcoord : DifferentiableAt ℝ (fun y : Space3 => y i * y j) x := (hc i).mul (hc j)
  rw [partialD_mul hcoord (hdiff (-3 / 2)), partialD_mul (hc i) (hc j)]
  simp only [partialD_scale, partialD_coord, partialD_radiusPower hε]
  norm_num
  ring

private theorem tendsto_radiusPower (p : ℝ) {x : Space3} (hx : x ≠ 0) :
    Tendsto (fun ε : ℝ => radiusPower ε p x) (𝓝 0) (𝓝 (‖x‖ ^ (2 * p))) := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hC : Tendsto (fun ε : ℝ => ‖x‖ ^ 2 + ε ^ 2) (𝓝 0) (𝓝 (‖x‖ ^ 2)) := by
    have hc : ContinuousAt (fun ε : ℝ => ‖x‖ ^ 2 + ε ^ 2) 0 :=
      continuousAt_const.add (continuousAt_id.pow 2)
    simpa only [zero_pow two_ne_zero, add_zero] using hc.tendsto
  have h := (Real.continuousAt_rpow_const (‖x‖ ^ 2) p (Or.inl (pow_ne_zero _ hn))).tendsto.comp hC
  have he : ((‖x‖ ^ 2 : ℝ) ^ p) = ‖x‖ ^ (2 * p) := by
    rw [← Real.rpow_two ‖x‖, ← Real.rpow_mul (norm_nonneg x)]
  rw [he] at h
  exact h

private theorem tendsto_square_zero : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝 0) (𝓝 0) := by
  simpa only [zero_pow two_ne_zero] using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto

theorem tendsto_regularizedLongitudinalGreen (i j : Axis) {x : Space3} (hx : x ≠ 0) :
    Tendsto (fun ε : ℝ => regularizedLongitudinalGreen ε i j x) (𝓝[>] 0) (𝓝 (longitudinalGreen i j x)) := by
  have h₁ := tendsto_radiusPower (-1 / 2) hx
  have h₃ := tendsto_radiusPower (-3 / 2) hx
  rw [show (2 : ℝ) * (-1 / 2) = -1 by norm_num] at h₁
  rw [show (2 : ℝ) * (-3 / 2) = -3 by norm_num] at h₃
  have h := (((h₁.const_mul (7 * kr i j)).add
    ((tendsto_square_zero.const_mul (4 * kr i j)).mul h₃)).add
    (h₃.const_mul (x i * x j))).div_const (32 * Real.pi)
  simp only [mul_zero, zero_mul, add_zero] at h
  change Tendsto _ _ (𝓝 (longitudinalGreen i j x)) at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (regularizedLongitudinalGreen_eq hε i j x).symm

theorem tendsto_partialD_regularizedLongitudinalGreen (i j k : Axis) {x : Space3} (hx : x ≠ 0) :
    Tendsto (fun ε : ℝ => partialD (regularizedLongitudinalGreen ε i j) k x)
      (𝓝[>] 0) (𝓝 (longitudinalGreenGradient i j k x)) := by
  have h₃ := tendsto_radiusPower (-3 / 2) hx
  have h₅ := tendsto_radiusPower (-5 / 2) hx
  rw [show (2 : ℝ) * (-3 / 2) = -3 by norm_num] at h₃
  rw [show (2 : ℝ) * (-5 / 2) = -5 by norm_num] at h₅
  have h := ((((h₃.const_mul (-7 * kr i j * x k)).add
      (h₃.const_mul (kr i k * x j + x i * kr j k))).sub
      (h₅.const_mul (3 * (x i * x j * x k)))).sub
      ((tendsto_square_zero.const_mul (12 * kr i j)).mul (h₅.const_mul (x k)))).div_const
    (32 * Real.pi)
  simp only [mul_zero, zero_mul, sub_zero] at h
  change Tendsto _ _ (𝓝 (longitudinalGreenGradient i j k x)) at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [partialD_regularizedLongitudinalGreen hε]
  ring

private theorem radiusPower_nonneg (ε p : ℝ) (x : Space3) :
    0 ≤ radiusPower ε p x := by
  unfold radiusPower radiusSq
  positivity

private theorem radiusPower_le_radialPower (ε : ℝ) {p : ℝ} (hp : p ≤ 0)
    {x : Space3} (hx : x ≠ 0) : radiusPower ε p x ≤ ‖x‖ ^ (2 * p) := by
  have hR : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [Real.rpow_mul hR.le, Real.rpow_two]
  exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hR)
    (le_add_of_nonneg_right (sq_nonneg ε)) hp

private theorem regularized_weight_le (ε : ℝ) (n : ℕ) (b : ℝ) (hb : 0 ≤ b)
    {x : Space3} (hx : x ≠ 0) :
    ‖x‖ ^ n * radiusPower ε (-(n + b) / 2) x ≤ ‖x‖ ^ (-b) := by
  have hR : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h := radiusPower_le_radialPower ε
    (show (-(n + b) / 2 : ℝ) ≤ 0 by
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith) hx
  calc
    _ ≤ ‖x‖ ^ n * ‖x‖ ^ (2 * (-(n + b) / 2)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hR]
      congr 1
      ring

private theorem regularized_weight_sq_le {ε : ℝ} (hε : 0 < ε) (n : ℕ) (b : ℝ) (hb : 0 ≤ b)
    {x : Space3} (hx : x ≠ 0) :
    ‖x‖ ^ n * (ε ^ 2 * radiusPower ε (-(n + b) / 2 - 1) x) ≤ ‖x‖ ^ (-b) := by
  have hShift : ε ^ 2 * radiusPower ε (-(n + b) / 2 - 1) x ≤
      radiusPower ε (-(n + b) / 2) x := by
    have h := radiusPower_shift_one hε (-(n + b) / 2 - 1) x
    rw [sub_add_cancel] at h
    rw [← h]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (radiusPower_nonneg ..)
  exact (mul_le_mul_of_nonneg_left hShift (by positivity)).trans (regularized_weight_le ε n b hb hx)

theorem norm_regularizedLongitudinalGreen_le {ε : ℝ} (hε : 0 < ε) (i j : Axis)
    {x : Space3} (hx : x ≠ 0) :
    ‖regularizedLongitudinalGreen ε i j x‖ ≤ (12 / (32 * Real.pi)) * ‖x‖⁻¹ := by
  have h₀ := regularized_weight_le ε 0 1 zero_le_one hx
  have h₁ := regularized_weight_sq_le hε 0 1 zero_le_one hx
  have h₂ := regularized_weight_le ε 2 1 zero_le_one hx
  norm_num [Real.rpow_neg_one] at h₀ h₁ h₂
  rw [← neg_div] at h₀ h₁ h₂
  have hK (a : ℝ) (ha : 0 ≤ a) : ‖a * kr i j‖ ≤ a := by
    rw [norm_mul, Real.norm_of_nonneg ha]
    exact mul_le_of_le_one_right ha (norm_kr_le_one i j)
  have hc (l : Axis) : ‖x l‖ ≤ ‖x‖ := PiLp.norm_apply_le _ _
  have hA : ‖(7 * kr i j) * radiusPower ε (-1 / 2) x‖ ≤ 7 * ‖x‖⁻¹ := by
    rw [norm_mul, Real.norm_of_nonneg (radiusPower_nonneg ..)]
    exact mul_le_mul (hK _ (by norm_num)) h₀ (radiusPower_nonneg ..) (by norm_num)
  have hB : ‖(4 * kr i j) * ε ^ 2 * radiusPower ε (-3 / 2) x‖ ≤ 4 * ‖x‖⁻¹ := by
    rw [mul_assoc, norm_mul, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (radiusPower_nonneg ..))]
    exact mul_le_mul (hK _ (by norm_num)) h₁ (mul_nonneg (sq_nonneg _) (radiusPower_nonneg ..)) (by norm_num)
  have hC : ‖x i * x j * radiusPower ε (-3 / 2) x‖ ≤ ‖x‖⁻¹ := by
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (radiusPower_nonneg ..)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (hc i) (hc j) (norm_nonneg _) (norm_nonneg _))
      (radiusPower_nonneg ..)).trans (by rwa [← pow_two])
  rw [regularizedLongitudinalGreen_eq hε, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ 32 * Real.pi)]
  exact (div_le_div_of_nonneg_right
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hA hB)) hC))
    (by positivity : 0 ≤ 32 * Real.pi)).trans_eq (by ring)

theorem norm_partialD_regularizedLongitudinalGreen_le {ε : ℝ} (hε : 0 < ε) (i j k : Axis)
    {x : Space3} (hx : x ≠ 0) :
    ‖partialD (regularizedLongitudinalGreen ε i j) k x‖ ≤
      (24 / (32 * Real.pi)) * (‖x‖ ^ 2)⁻¹ := by
  let P := (‖x‖ ^ 2)⁻¹
  have h₁ := regularized_weight_le ε 1 2 (by norm_num) hx
  have h₂ := regularized_weight_le ε 3 2 (by norm_num) hx
  have h₃ := regularized_weight_sq_le hε 1 2 (by norm_num) hx
  norm_num at h₁ h₂ h₃
  rw [← neg_div] at h₁ h₂ h₃
  have hc (l : Axis) : ‖x l‖ ≤ ‖x‖ := PiLp.norm_apply_le _ _
  have hkr (l m : Axis) : ‖kr l m‖ ≤ 1 := norm_kr_le_one l m
  have hK (a : ℝ) : ‖a * kr i j‖ ≤ ‖a‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hkr i j)
  have hA : ‖-7 * kr i j * x k * radiusPower ε (-3 / 2) x‖ ≤ 7 * P := by
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (radiusPower_nonneg ..), mul_assoc]
    exact mul_le_mul (by simpa using hK (-7)) ((mul_le_mul_of_nonneg_right (hc k) (radiusPower_nonneg ..)).trans h₁)
      (mul_nonneg (norm_nonneg _) (radiusPower_nonneg ..)) (by norm_num)
  have hSum : ‖kr i k * x j + x i * kr j k‖ ≤ 2 * ‖x‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, two_mul]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hkr i k)).trans (hc j))
      ((mul_le_of_le_one_right (norm_nonneg _) (hkr j k)).trans (hc i))
  have hB : ‖(kr i k * x j + x i * kr j k) * radiusPower ε (-3 / 2) x‖ ≤ 2 * P := by
    rw [norm_mul, Real.norm_of_nonneg (radiusPower_nonneg ..)]
    exact (mul_le_mul_of_nonneg_right hSum (radiusPower_nonneg ..)).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h₁ (by norm_num))
  have hx₃ : ‖x i‖ * ‖x j‖ * ‖x k‖ ≤ ‖x‖ ^ 3 := by
    rw [pow_succ, pow_two]
    exact mul_le_mul (mul_le_mul (hc i) (hc j) (norm_nonneg _) (norm_nonneg _)) (hc k)
      (norm_nonneg _) (by positivity)
  have hC : ‖3 * (x i * x j * x k) * radiusPower ε (-5 / 2) x‖ ≤ 3 * P := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (3 : ℝ)),
      Real.norm_of_nonneg (radiusPower_nonneg ..), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hx₃ (radiusPower_nonneg ..)).trans h₂)
      (by norm_num)
  have hD : ‖12 * kr i j * ε ^ 2 * x k * radiusPower ε (-5 / 2) x‖ ≤ 12 * P := by
    rw [show 12 * kr i j * ε ^ 2 * x k * radiusPower ε (-5 / 2) x =
      (12 * kr i j) * (x k * (ε ^ 2 * radiusPower ε (-5 / 2) x)) by ring,
      norm_mul (12 * kr i j), norm_mul (x k),
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (radiusPower_nonneg ..))]
    exact mul_le_mul (by simpa using hK 12)
      ((mul_le_mul_of_nonneg_right (hc k) (mul_nonneg (sq_nonneg _) (radiusPower_nonneg ..))).trans h₃)
      (mul_nonneg (norm_nonneg _) (mul_nonneg (sq_nonneg _) (radiusPower_nonneg ..))) (by norm_num)
  rw [partialD_regularizedLongitudinalGreen hε, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ 32 * Real.pi)]
  apply (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hA hB)) hC)) hD))
      (by positivity : 0 ≤ 32 * Real.pi)).trans_eq
  dsimp [P]
  ring

end QG.Scalar.Geometry.AuxiliaryPrice
