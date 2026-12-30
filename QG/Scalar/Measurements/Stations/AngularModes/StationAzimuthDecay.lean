import QG.Scalar.Measurements.Area.Focusing.AngularGreen
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularOscDecay
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularRotation

/-! Decay in the squared-frequency gap for normalized axial eigenfunctions. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private rotationDeriv rotationDeriv_mul rotationDeriv_sq_adjoint solid_continuous_integrable
  from QG.Scalar.Measurements.Area.Focusing.AngularGreen
open private rotationDeriv_angularOsc rotationDeriv_smooth_infty rotationDeriv_support
  from QG.Scalar.Measurements.Stations.AngularModes.StationAngularOscDecay
open private osc_smooth from QG.Scalar.Measurements.Stations.AngularModes.StationAngularDifferentiate

set_option autoImplicit false

local notation "D" => rotationDeriv 0 1

private theorem azimuth_add_scale {f g : Function3} {x : Space3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (u : ℝ) :
    D (fun y => f y + u * g y) x = D f x + u * D g x := by
  simp only [rotationDeriv, partialD, fderiv_fun_add hf (hg.const_mul u), fderiv_const_mul hg,
    add_apply, smul_apply, smul_eq_mul]
  ring

private theorem azimuth_osc_product {A : Function3} (hA : ContDiff ℝ ∞ A)
    (hs : ∀ x ∈ tsupport A, x 0 ≠ 0) (l u θ : ℝ) (x : Space3) :
    D (fun y => A y * stationAngularOsc l u θ y) x =
      D A x * stationAngularOsc l u θ x + u * (A x * stationAngularOsc l u (θ + Real.pi / 2) x) := by
  by_cases hx : x ∈ tsupport A
  · have hPhase := rotationDeriv_angularOsc (hs x hx) l u (θ + Real.pi / 2)
    rw [add_sub_cancel_right] at hPhase
    rw [rotationDeriv_mul 0 1 (hA.differentiable (by simp) x)
      ((osc_smooth (hs x hx) l u θ).differentiableAt (by simp)), hPhase]
    ring
  · have hProd : x ∉ tsupport (fun y => A y * stationAngularOsc l u θ y) :=
      fun h => hx (tsupport_mul_subset_left h)
    have hZero : A x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
    simp [rotationDeriv, partialD, fderiv_of_notMem_tsupport ℝ hProd,
      fderiv_of_notMem_tsupport ℝ hx, hZero]

private theorem azimuth_osc_product_sq {A : Function3} (hA : ContDiff ℝ ∞ A)
    (hs : ∀ x ∈ tsupport A, x 0 ≠ 0) (l u θ : ℝ) (x : Space3) :
    D (D (fun y => A y * stationAngularOsc l u θ y)) x =
      D (D A) x * stationAngularOsc l u θ x +
        (2 * u) * (D A x * stationAngularOsc l u (θ + Real.pi / 2) x) -
        u^2 * (A x * stationAngularOsc l u θ x) := by
  have hDA := rotationDeriv_smooth_infty hA
  have hsDA (y : Space3) (hy : y ∈ tsupport (D A)) : y 0 ≠ 0 :=
    hs y (rotationDeriv_support A hy)
  have hFlip :
      stationAngularOsc l u (θ + Real.pi / 2 + Real.pi / 2) x = -stationAngularOsc l u θ x := by
    unfold stationAngularOsc
    rw [show l * stationAngularCoord x 1 + u * stationAngularCoord x 2 +
        (θ + Real.pi / 2 + Real.pi / 2) =
        (l * stationAngularCoord x 1 + u * stationAngularCoord x 2 + θ) + Real.pi by ring,
      Real.cos_add_pi]
  rw [funext (azimuth_osc_product hA hs l u θ)]
  rw [azimuth_add_scale
      ((stationAngularOsc_smooth hDA hsDA l u θ).differentiable (by simp) x)
      ((stationAngularOsc_smooth hA hs l u (θ + Real.pi / 2)).differentiable (by simp) x),
    azimuth_osc_product hDA hsDA l u θ, azimuth_osc_product hA hs l u (θ + Real.pi / 2), hFlip]
  ring

private theorem azimuth_gap_integral {A : Function3} (hA : ContDiff ℝ ∞ A)
    (hs : ∀ x ∈ tsupport A, x 0 ≠ 0) (l u θ m : ℝ)
    (Y : Function3) (hY : ContDiff ℝ 2 Y) (hEig : ∀ x, D (D Y) x = -(m^2) * Y x) :
    (u^2 - m^2) * (∫ n : Angle, (A n.val * stationAngularOsc l u θ n.val) * Y n.val ∂solid) =
      (∫ n : Angle, (D (D A) n.val * stationAngularOsc l u θ n.val) * Y n.val ∂solid) +
        (2 * u) * (∫ n : Angle,
          (D A n.val * stationAngularOsc l u (θ + Real.pi / 2) n.val) * Y n.val ∂solid) := by
  let F (x : Space3) := A x * stationAngularOsc l u θ x
  let G (x : Space3) := D A x * stationAngularOsc l u (θ + Real.pi / 2) x
  let K (x : Space3) := D (D A) x * stationAngularOsc l u θ x
  have hF : ContDiff ℝ ∞ F := stationAngularOsc_smooth hA hs l u θ
  have hDA := rotationDeriv_smooth_infty hA
  have hsDA (x : Space3) (hx : x ∈ tsupport (D A)) : x 0 ≠ 0 := hs x (rotationDeriv_support A hx)
  have hG : ContDiff ℝ ∞ G := stationAngularOsc_smooth hDA hsDA l u (θ + Real.pi / 2)
  have hK : ContDiff ℝ ∞ K :=
    stationAngularOsc_smooth (rotationDeriv_smooth_infty hDA)
      (fun x hx => hsDA x (rotationDeriv_support (D A) hx)) l u θ
  have hIF : Integrable (fun n : Angle => F n.val * Y n.val) solid :=
    solid_continuous_integrable (hF.continuous.mul hY.continuous)
  have hIG : Integrable (fun n : Angle => G n.val * Y n.val) solid :=
    solid_continuous_integrable (hG.continuous.mul hY.continuous)
  have hIK : Integrable (fun n : Angle => K n.val * Y n.val) solid :=
    solid_continuous_integrable (hK.continuous.mul hY.continuous)
  have hAdd : Integrable (fun n : Angle => K n.val * Y n.val + (2*u) * (G n.val * Y n.val)) solid :=
    hIK.add (hIG.const_mul (2*u))
  have hAdj := rotationDeriv_sq_adjoint (hF.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)) hY 0 1
  have hLeft (n : Angle) : F n.val * D (D Y) n.val = -(m^2) * (F n.val * Y n.val) := by
    rw [hEig, mul_left_comm]
  have hRight (n : Angle) : D (D F) n.val * Y n.val =
      K n.val * Y n.val + (2 * u) * (G n.val * Y n.val) - u^2 * (F n.val * Y n.val) := by
    change D (D (fun x => A x * stationAngularOsc l u θ x)) n.val * Y n.val = _
    rw [azimuth_osc_product_sq hA hs]
    simp only [F, G, K]
    ring
  rw [integral_congr_ae (.of_forall hLeft), integral_const_mul,
    integral_congr_ae (.of_forall hRight),
    integral_sub hAdd (hIF.const_mul (u^2)),
    integral_add hIK (hIG.const_mul (2*u)), integral_const_mul, integral_const_mul] at hAdj
  change (u^2 - m^2) * (∫ n : Angle, F n.val * Y n.val ∂solid) =
    (∫ n : Angle, K n.val * Y n.val ∂solid) + (2*u) * (∫ n : Angle, G n.val * Y n.val ∂solid)
  linear_combination hAdj

theorem stationAzimuth_decay {A : Function3} (hA : ContDiff ℝ ∞ A)
    (hs : ∀ x ∈ tsupport A, x 0 ≠ 0) (r : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (l u θ m : ℝ) (Y : Function3), ContDiff ℝ 2 Y →
      (∀ x, rotationDeriv 0 1 (rotationDeriv 0 1 Y) x = -(m^2) * Y x) →
      (∫ n : Angle, (Y n.val)^2 ∂solid) = 1 →
      |m^2-u^2|^r * |∫ n : Angle, (A n.val * stationAngularOsc l u θ n.val) * Y n.val ∂solid|
        ≤ C * (1+|u|)^r := by
  induction r generalizing A with
  | zero =>
    refine ⟨(∫ n : Angle, (A n.val)^2 ∂solid) + 1,
      add_nonneg (integral_nonneg (fun _ => sq_nonneg _)) zero_le_one, ?_⟩
    intro l u θ m Y hY _ hNorm
    rw [pow_zero, pow_zero, one_mul, mul_one]
    have hIntA : Integrable (fun n : Angle => (A n.val)^2) solid :=
      solid_continuous_integrable (hA.continuous.pow 2)
    have hIntY : Integrable (fun n : Angle => (Y n.val)^2) solid :=
      solid_continuous_integrable (hY.continuous.pow 2)
    have hInt := solid_continuous_integrable
      (((stationAngularOsc_smooth hA hs l u θ).continuous.mul hY.continuous).abs)
    calc
      _ ≤ ∫ n : Angle, |(A n.val * stationAngularOsc l u θ n.val) * Y n.val| ∂solid :=
        abs_integral_le_integral_abs
      _ ≤ ∫ n : Angle, (A n.val)^2 + (Y n.val)^2 ∂solid := by
        refine integral_mono hInt (hIntA.add hIntY) fun n => ?_
        have hOsc : |stationAngularOsc l u θ n.val| ≤ 1 :=
          abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
        calc
          _ = (|A n.val| * |Y n.val|) * |stationAngularOsc l u θ n.val| := by
            simp only [abs_mul]
            ring
          _ ≤ |A n.val| * |Y n.val| :=
            mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hOsc
          _ ≤ _ := by
            have hSq := sq_nonneg (|A n.val| - |Y n.val|)
            rw [sub_sq, sq_abs, sq_abs] at hSq
            nlinarith [sq_nonneg (A n.val), sq_nonneg (Y n.val)]
      _ = _ := by rw [integral_add hIntA hIntY, hNorm]
  | succ r ih =>
    have hDA := rotationDeriv_smooth_infty hA
    have hsDA (x : Space3) (hx : x ∈ tsupport (D A)) : x 0 ≠ 0 := hs x (rotationDeriv_support A hx)
    obtain ⟨C₁,hC₁,hB₁⟩ := ih hDA hsDA
    obtain ⟨C₂,hC₂,hB₂⟩ := ih (rotationDeriv_smooth_infty hDA)
      (fun x hx => hsDA x (rotationDeriv_support (D A) hx))
    refine ⟨C₂ + 2*C₁, add_nonneg hC₂ (mul_nonneg (by norm_num) hC₁), ?_⟩
    intro l u θ m Y hY hEig hNorm
    let I (F : Function3) (φ : ℝ) :=
      ∫ n : Angle, (F n.val * stationAngularOsc l u φ n.val) * Y n.val ∂solid
    let w := |m^2-u^2|
    have hw : 0 ≤ w := abs_nonneg _
    have hRec : (u^2-m^2) * I A θ = I (D (D A)) θ + (2*u) * I (D A) (θ + Real.pi / 2) :=
      azimuth_gap_integral hA hs l u θ m Y hY hEig
    have h₁ := hB₁ l u (θ + Real.pi / 2) m Y hY hEig hNorm
    have h₂ := hB₂ l u θ m Y hY hEig hNorm
    change w^r * |I (D A) (θ + Real.pi / 2)| ≤ _ at h₁
    change w^r * |I (D (D A)) θ| ≤ _ at h₂
    change w^(r+1) * |I A θ| ≤ _
    calc
      _ = w^r * |(u^2-m^2) * I A θ| := by
        rw [pow_succ, abs_mul, abs_sub_comm (u^2), ← mul_assoc]
      _ ≤ w^r * (|I (D (D A)) θ| + (2*|u|) * |I (D A) (θ + Real.pi / 2)|) := by
        rw [hRec]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hw _)
        simpa only [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)] using
          abs_add_le (I (D (D A)) θ) ((2*u) * I (D A) (θ + Real.pi / 2))
      _ = w^r * |I (D (D A)) θ| + (2*|u|) * (w^r * |I (D A) (θ + Real.pi / 2)|) := by ring
      _ ≤ C₂ * (1+|u|)^r + (2*|u|) * (C₁ * (1+|u|)^r) :=
        add_le_add h₂ (mul_le_mul_of_nonneg_left h₁ (mul_nonneg (by norm_num) (abs_nonneg _)))
      _ = (C₂ + 2*C₁*|u|) * (1+|u|)^r := by ring
      _ ≤ ((C₂ + 2*C₁) * (1+|u|)) * (1+|u|)^r := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by positivity) _)
        nlinarith [mul_nonneg hC₂ (abs_nonneg u)]
      _ = _ := by
        rw [pow_succ]
        ring

end QG.Scalar.Measurements.Stations
