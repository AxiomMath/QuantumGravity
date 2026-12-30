import QG.Scalar.Measurements.Survey.Rim.PilotRimNormEnvelope
import QG.Scalar.Measurements.Survey.Rim.PilotRimCarrierNonzero

/-! Uniform cubic signal and remainder on the actual unit plateau. -/

noncomputable section
open Set Metric Filter QG.ScalarModel
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory.NativePilotAdmission
open private rimPolynomial_bound from QG.Scalar.Measurements.Survey.Rim.PilotRimCarrierNonzero
open private grazingCarrierPhase_norm' from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensorBank

set_option autoImplicit false
set_option maxHeartbeats 1700000

private theorem cubic_neg (x p : Space3) (i j : Axis) :
    grazingCubicSymbol x (-p) i j = -grazingCubicSymbol x p i j := by
  have hCross : grazingCross x (-p) = -grazingCross x p := by
    ext k
    simp [grazingCross_apply, PiLp.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have hPart : grazingAngularPart x (-p) = -grazingAngularPart x p := by
    simp [grazingAngularPart,sub_eq_add_neg,add_comm]
  simp only [grazingCubicSymbol,grazingMixedSymbol,grazingTangentialSymbol,
    inner_neg_right,hCross,hPart,norm_neg,grazingSymmetricProduct,PiLp.neg_apply,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg]
  ring

private theorem sineCubic_signal (x p : Space3) (i j : Axis) :
    (∑ s : Bool, grazingPhaseCoefficient true s *
      grazingCarrierPhase (grazingSignedCarrier p s) x *
        grazingCubicSymbol x (grazingSignedCarrier p s) i j) =
      -Complex.I * (Real.cos ⟪p,x⟫_ℝ : ℂ) * grazingCubicSymbol x p i j := by
  simp only [Fintype.sum_bool,grazingPhaseCoefficient,grazingSignedCarrier,↓reduceIte,
    Bool.false_eq_true,cubic_neg,grazingCarrierPhase,inner_neg_left,Complex.ofReal_neg]
  rw [mul_comm Complex.I (⟪p,x⟫_ℝ : ℂ), mul_comm Complex.I (-(⟪p,x⟫_ℝ : ℂ)),
    Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,← Complex.ofReal_cos]
  ring

private theorem rimBump_plateau (y q : Space3) {r : ℝ} (hr : 0 < r) (hq : q ∈ ball y (r/2)) :
    (fun x => pilotRimTest (r⁻¹ • (x-y))) =ᶠ[𝓝 q] fun _ => 1 := by
  have hc : Continuous (fun x : Space3 => r⁻¹ • (x-y)) := by fun_prop
  have hSet : IsOpen ((fun x : Space3 => r⁻¹ • (x-y)) ⁻¹' ball 0 pilotRimBump.rIn) :=
    isOpen_ball.preimage hc
  have hq' : q ∈ (fun x : Space3 => r⁻¹ • (x-y)) ⁻¹' ball 0 pilotRimBump.rIn := by
    change dist (r⁻¹ • (q-y)) 0 < 1/2
    rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_eq_div]
    apply (div_lt_iff₀ hr).mpr
    have h := (mem_ball.mp hq)
    rw [dist_eq_norm] at h
    linarith
  filter_upwards [hSet.mem_nhds hq'] with q hq
  exact pilotRimBump.one_of_mem_closedBall (ball_subset_closedBall hq)

/-- On the inner half ball the size of each normalized cubic component
is controlled by the actual tensor and a uniform `K⁻¹` error. -/
theorem pilotRimTensor_plateau (χ : ContDiffBump (0 : Space3)) (Z : ℝ) :
    ∃ C ≥ 0, ∀ (y p : Space3) {r K : ℝ}, ‖p‖ = K → 1 ≤ K → (hr : 0 < r) →
      (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χ.rOut < ‖q‖) →
      ∀ q ∈ ball y (r/2), ‖q‖ ≤ Z → ∀ i j,
        |Real.cos ⟪p,q⟫_ℝ| * ‖grazingCubicSymbol q p i j‖ / K^3 ≤
          ‖(r * Real.sqrt r) * (pilotRimTensor χ y p hr K hAnn).val i j q‖ + C/K := by
  classical
  choose low hLow hProfile using fun v : Axis × Axis =>
    grazingRawRealTensorComponent_on_unit χ v.1 v.2
  choose M hM hRem using fun v =>
    rimPolynomial_bound (low v) (hLow v) (isCompact_closedBall (0 : Space3) Z)
  let C := ∑ v, M v
  refine ⟨C,Finset.sum_nonneg (fun v _ => hM v),?_⟩
  intro y p r K hp hK hr hAnn q hq hZ i j
  let v : Axis × Axis := (i,j)
  let P (s : Bool) := grazingPhaseCoefficient true s * grazingCarrierPhase (grazingSignedCarrier p s) q
  let R := ∑ s : Bool, P s * grazingPlaneWavePolynomial (low v) q (grazingSignedCarrier p s)
  let σ := -Complex.I * (Real.cos ⟪p,q⟫_ℝ : ℂ) * grazingCubicSymbol q p i j
  let f := pilotRimTensor χ y p hr K hAnn
  have hPos : 0 < K := zero_lt_one.trans_le hK
  have hZ' : q ∈ closedBall (0 : Space3) Z := by simpa only [mem_closedBall,dist_zero_right] using hZ
  have hDisk : q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r := by
    let u := r⁻¹ • (q-y)
    refine ⟨u,?_ ,?_⟩
    · rw [mem_closedBall,dist_zero_right]
      dsimp [u]
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_eq_div]
      apply (div_le_iff₀ hr).mpr
      have h := mem_ball.mp hq
      rw [dist_eq_norm] at h
      linarith
    · dsimp [u]
      rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,add_sub_cancel]
  have hMv : M v ≤ C := Finset.single_le_sum (fun j _ => hM j) (Finset.mem_univ v)
  have hP (s : Bool) : ‖P s‖ ≤ 1/2 := by
    rw [show P s = grazingPhaseCoefficient true s * _ from rfl,norm_mul,
      grazingCarrierPhase_norm',mul_one]
    cases s <;> norm_num [grazingPhaseCoefficient,norm_div,Complex.norm_I]
  have hR : ‖R‖ ≤ C * K^2 := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Bool, (1/2 : ℝ)*(M v*K^2) := by
        apply Finset.sum_le_sum
        intro s _
        have hCarrier : ‖grazingSignedCarrier p s‖ ≤ K := by
          cases s <;> simp [grazingSignedCarrier,hp]
        exact (norm_mul _ _).le.trans
          (mul_le_mul (hP s) (hRem v q hZ' _ K hK hCarrier) (norm_nonneg _) (by norm_num))
      _ = M v*K^2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hMv (sq_nonneg _)
  have hExact : ((r * Real.sqrt r * f.val i j q : ℝ) : ℂ) =
      ((K^3)⁻¹ : ℝ) * (σ + R) := by
    rw [Complex.ofReal_mul,show (f.val i j q : ℂ) =
      grazingRawRealTensorComponent χ i j pilotRimTest y p r K 1 true q from
        grazingLiteralTT_component χ pilotRimTest (isCompact_closedBall 0 1)
          (fun _ hq => pilotRimTest_zero_off hq) y p hr K 1 true hAnn i j q,
      hProfile v pilotRimTest y p q r K 1 true (hAnn q hDisk).le (rimBump_plateau y q hr hq)]
    have hInv : ((r*Real.sqrt r : ℝ) : ℂ) * (((r*Real.sqrt r)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul,mul_inv_cancel₀ (mul_pos hr (Real.sqrt_pos.mpr hr)).ne',Complex.ofReal_one]
    simp only [inv_one,Complex.ofReal_one,mul_one]
    rw [← mul_assoc,← mul_assoc,hInv,one_mul]
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib,sineCubic_signal]
    simp only [σ,R,P,v,mul_add]
  have hNorm : ‖σ‖ = |Real.cos ⟪p,q⟫_ℝ| * ‖grazingCubicSymbol q p i j‖ := by
    dsimp only [σ]
    rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  have hExact' : ‖(r * Real.sqrt r) * f.val i j q‖ = ‖σ+R‖ / K^3 := by
    rw [← Complex.norm_real,hExact,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hPos.le _)),inv_mul_eq_div]
  rw [← hNorm, hExact']
  have hTriangle : ‖σ‖ ≤ ‖σ+R‖ + ‖R‖ := by
    have h := norm_sub_le (σ+R) R
    rwa [add_sub_cancel_right] at h
  calc
    _ ≤ (‖σ+R‖+‖R‖)/K^3 := div_le_div_of_nonneg_right hTriangle (by positivity)
    _ ≤ (‖σ+R‖+C*K^2)/K^3 :=
      div_le_div_of_nonneg_right (add_le_add_right hR _) (by positivity)
    _ = _ := by field_simp

end QG.Scalar.Measurements.Stations
