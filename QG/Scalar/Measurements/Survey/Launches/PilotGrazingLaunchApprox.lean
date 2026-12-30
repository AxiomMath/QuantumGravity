import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchPoly
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The compact tensor launch has a finite hierarchy with a uniform
squared-integrable remainder at every truncation order. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission MeasureTheory
open scoped ContDiff Matrix

open private launchWave_smooth from QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchForm
open private grazingGaussian_norm_bound grazingGaussian_weight_bound
  from QG.Scalar.Measurements.Survey.Launches.PilotGrazingGaussianDecay
open private grazingGaussianImag_initial from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingGaussianRiccati
open private phase_norm from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredEnvelope

set_option autoImplicit false
set_option maxHeartbeats 1200000

private def launchApproxWeight (m : ℕ) (X : Space3) : ℝ :=
  ((1 + ‖X‖)^m * Real.exp (-(‖X‖^2 / 4)))^2

private theorem launchApproxWeight_integrable (m : ℕ) : Integrable (launchApproxWeight m) volume := by
  let w (X : Space3) := ((1 + ‖X‖)^6)⁻¹
  have hDim : Module.finrank ℝ Space3 = 3 := finrank_euclideanSpace_fin
  have hw : Integrable w volume := by
    have hPow (X : Space3) : (1 + ‖X‖) ^ (-(6 : ℝ)) = w X := by
      rw [Real.rpow_neg (by positivity)]
      exact congrArg Inv.inv (Real.rpow_natCast _ 6)
    simpa only [hPow] using
      (integrable_one_add_norm (μ := (volume : Measure Space3)) (r := 6) (by rw [hDim]; norm_num))
  let C : ℝ := (2 : ℝ)^(m+3) + (8 : ℝ)^(m+3) * (m+3).factorial
  have hContinuous : Continuous (launchApproxWeight m) := by
    unfold launchApproxWeight
    fun_prop
  refine (hw.const_mul (C^2)).mono' hContinuous.aestronglyMeasurable (ae_of_all _ fun X => ?_)
  let u := 1 + ‖X‖
  have hu : 0 < u := by dsimp [u]; positivity
  have hG : u^m * Real.exp (-(‖X‖^2 / 4)) ≤ C / u^3 := by
    apply (le_div_iff₀ (pow_pos hu _)).mpr
    have h := grazingGaussian_weight_bound ‖X‖ (norm_nonneg _) (m+3)
    change u^(m+3) * Real.exp (-(‖X‖^2 / 4)) ≤ C at h
    rwa [pow_add, mul_right_comm] at h
  rw [launchApproxWeight, Real.norm_of_nonneg (sq_nonneg _)]
  change (u^m * Real.exp (-(‖X‖^2 / 4)))^2 ≤ C^2 * (u^6)⁻¹
  refine (pow_le_pow_left₀ (by positivity) hG _).trans_eq ?_
  rw [div_pow, ← pow_mul]
  rfl

/-- The order-zero launch polynomial is the annular cubic symbol
times the initial amplitude. At each truncation order the remainder bound
is uniform in the centre, carrier and launch scale. -/
theorem pilotGrazingLaunchApprox (χ : ContDiffBump (0 : Space3)) (i j : Axis)
    (a : Space3 → ℂ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (b : ℂ) (k : ℕ) {V : ℝ} (hV : 0 ≤ V) :
    let Z := Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)
    ∃ (m : ℕ) (K : ℝ), 1 ≤ K ∧
      ∀ y p : Space3, χ.rOut ≤ ‖y‖ → ‖p‖ ≤ V →
        ∃ P : ℕ → MvPolynomial (Fin 3) ℂ,
          P 0 = MvPolynomial.C (a y * grazingCubicSymbol y p i j * b) ∧
          (∀ t ≤ k, (P t).totalDegree ≤ m ∧
            ∀ h, ‖AddMonoidAlgebra.coeff (P t) h‖ ≤ K) ∧
          ∀ l : ℝ, 1 ≤ l →
            let wave := fun q => pilotGrazingWave l y (l^2 • p) (pilotGrazingEval Z q)
            let R := fun z => ((l⁻¹:ℝ):ℂ)^6 *
              grazingCartesianTensor χ i j (fun x => a x * wave (MvPolynomial.C b) x) z -
              ∑ t ∈ Finset.range (k+1), ((l⁻¹:ℝ):ℂ)^t * wave (P t) z
            Integrable (fun z => ‖R z‖^2) volume ∧
              (∫ z, ‖R z‖^2) ≤ (K * (l⁻¹)^(k+1))^2 := by
  intro Z
  obtain ⟨s, hPoly, hSymbol, hTensor⟩ := pilotGrazingLaunchForm χ i j a ha hc b
  obtain ⟨m, K₀, hK₀, hApprox⟩ := pilotGrazingLaunchPoly s k hV
  let w := launchApproxWeight m
  have hw : Integrable w volume := launchApproxWeight_integrable m
  let I := ∫ X, w X
  have hI : 0 ≤ I := integral_nonneg fun X => sq_nonneg _
  let C := max 1 (Real.sqrt I)
  have hC : 1 ≤ C := le_max_left _ _
  have hIC : I ≤ C^2 := by
    rw [← Real.sq_sqrt hI]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right 1 (Real.sqrt I)) _
  let K := K₀ * C
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hK₀ hC
  have hK₀K : K₀ ≤ K := le_mul_of_one_le_right (zero_le_one.trans hK₀) hC
  have hImag (X : Space3) : (1/2 : ℝ)*‖X‖^2 ≤ grazingGaussianImag Z X := by
    change (1/2 : ℝ)*‖X‖^2 ≤
      grazingGaussianImag (Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)) X
    rw [grazingGaussianImag_initial]
    exact mul_le_of_le_one_left (sq_nonneg _) (by norm_num)
  refine ⟨m, K, hK, fun y p hy hp => ?_⟩
  obtain ⟨P, hP₀, hP, hRem⟩ := hApprox y p hp
  refine ⟨P, ?_, ?_, ?_⟩
  · rw [hP₀]
    have hMap : ((s.filter (fun t => t.order == 0)).map fun t => t.value y p • t.poly) =
        ((s.filter (fun t => t.order == 0)).map fun t =>
          MvPolynomial.C (t.value y p * b)) := by
      apply List.map_congr_left
      intro t ht
      obtain ⟨hm, ho⟩ := List.mem_filter.mp ht
      rw [hPoly t hm (beq_iff_eq.mp ho), ← MvPolynomial.C_mul', ← MvPolynomial.C_mul]
    rw [hMap]
    change ((s.filter (fun t => t.order == 0)).map
      ((MvPolynomial.C : ℂ →+* MvPolynomial (Fin 3) ℂ) ∘ fun t => t.value y p * b)).sum = _
    rw [← List.map_map, ← map_list_sum, List.sum_map_mul_right, hSymbol y p hy]
  · intro t ht
    exact ⟨(hP t ht).1, fun h => ((hP t ht).2 h).trans hK₀K⟩
  · intro l hl₁ wave R
    have hl : 0 < l := zero_lt_one.trans_le hl₁
    let d := l⁻¹
    have hd : 0 ≤ d := inv_nonneg.mpr hl.le
    have hd₁ : d ≤ 1 := inv_le_one_of_one_le₀ hl₁
    let B := K₀ * d^(k+1)
    let G (X : Space3) := Complex.exp (Complex.I *
      MvPolynomial.eval (fun r => (X r : ℂ)) (pilotGrazingQuadratic Z 1))
    let S (z : Space3) := ((l * Real.sqrt l : ℝ) : ℂ) * grazingCarrierPhase (l^2 • p) (z-y) *
      G (l • (z-y))
    have hWave (q : MvPolynomial (Fin 3) ℂ) (z : Space3) :
        wave q z = S z * MvPolynomial.eval (fun r => ((l • (z-y)) r : ℂ)) q := by
      change (((l * Real.sqrt l : ℝ) : ℂ) * grazingCarrierPhase (l^2 • p) (z-y)) *
          (G (l • (z-y)) * MvPolynomial.eval (fun r => ((l • (z-y)) r : ℂ)) q) = _
      exact (mul_assoc _ _ _).symm
    have hScaled (z : Space3) :
        (d : ℂ)^6 * grazingCartesianTensor χ i j (fun x => a x * wave (MvPolynomial.C b) x) z =
          (s.map fun t => (d : ℂ)^t.order * t.value z p * wave t.poly z).sum := by
      rw [hTensor l hl y p z]
      rw [← mul_assoc, show (d : ℂ) = (l : ℂ)⁻¹ from Complex.ofReal_inv l,
        ← mul_pow, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hl.ne'), one_pow, one_mul]
    have hR : Continuous R := by
      have hWaveSmooth (q : MvPolynomial (Fin 3) ℂ) : ContDiff ℝ ∞ (wave q) :=
        launchWave_smooth Z l y p q
      have hTensorSmooth := grazingCartesianTensor_smooth χ i j (ha.mul (hWaveSmooth (MvPolynomial.C b)))
      exact (continuous_const.mul hTensorSmooth.continuous).sub
        (continuous_finsetSum _ (fun t _ => continuous_const.mul (hWaveSmooth (P t)).continuous))
    have hSquare (z : Space3) : ‖R z‖^2 ≤ l^3 * B^2 * w (l • (z-y)) := by
      let X := l • (z-y)
      let E := MvPolynomial.eval (fun r => (X r : ℂ))
      let D := (s.map fun t => (d : ℂ)^t.order * t.value z p * E t.poly).sum -
        ∑ t ∈ Finset.range (k+1), (d : ℂ)^t * E (P t)
      have hFactor : R z = S z * D := by
        change (d : ℂ)^6 * grazingCartesianTensor χ i j
            (fun x => a x * wave (MvPolynomial.C b) x) z -
              (∑ t ∈ Finset.range (k+1), (d : ℂ)^t * wave (P t) z) = _
        rw [hScaled]
        dsimp only [D]
        rw [mul_sub]
        congr 1
        · rw [← List.sum_map_mul_left]
          congr 1
          apply List.map_congr_left
          intro t _
          rw [hWave t.poly z]
          change (d : ℂ)^t.order * t.value z p * (S z * E t.poly) = _
          ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hWave (P t) z]
          change (d : ℂ)^t * (S z * E (P t)) = _
          ring
      have hPoint : y + d • X = z := by
        dsimp only [d, X]
        rw [smul_smul, inv_mul_cancel₀ hl.ne', one_smul, add_comm y, sub_add_cancel]
      have hD : ‖D‖ ≤ B * (1+‖X‖)^m := by
        have h := hRem X d hd hd₁
        simpa only [D, E, B, hPoint, mul_assoc] using h
      have hL : 0 ≤ l * Real.sqrt l := mul_nonneg hl.le (Real.sqrt_nonneg _)
      have hS : ‖S z‖ ≤ (l * Real.sqrt l) * Real.exp (-(‖X‖^2 / 4)) := by
        dsimp only [S]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL, phase_norm, mul_one]
        exact mul_le_mul_of_nonneg_left (grazingGaussian_norm_bound Z X (hImag X)) hL
      rw [hFactor, norm_mul]
      calc
        _ ≤ (((l * Real.sqrt l) * Real.exp (-(‖X‖^2 / 4))) * (B * (1+‖X‖)^m))^2 :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul hS hD (norm_nonneg _) (by positivity)) _
        _ = ((l * Real.sqrt l) * B * ((1+‖X‖)^m * Real.exp (-(‖X‖^2 / 4))))^2 := by ring
        _ = _ := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hl.le]
          change l^2 * l * B^2 * w X = _
          rw [← pow_succ l 2]
    have hMajorant : Integrable (fun z => l^3 * B^2 * w (l • (z-y))) volume :=
      ((hw.comp_smul hl.ne').comp_sub_right y).const_mul _
    have hInt : Integrable (fun z => ‖R z‖^2) volume := by
      refine hMajorant.mono' (hR.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun z => ?_)
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hSquare z
    refine ⟨hInt, ?_⟩
    have hScale : (∫ z, l^3 * B^2 * w (l • (z-y))) = B^2 * I := by
      rw [integral_const_mul, integral_sub_right_eq_self (fun z => w (l • z)) y,
        Measure.integral_comp_smul_of_nonneg volume w l (hR := hl.le),
        finrank_euclideanSpace_fin, smul_eq_mul]
      change l^3 * B^2 * ((l^3)⁻¹ * I) = _
      rw [mul_comm (l^3) (B^2), mul_assoc, ← mul_assoc (l^3),
        mul_inv_cancel₀ (pow_ne_zero _ hl.ne'), one_mul]
    calc
      _ ≤ ∫ z, l^3 * B^2 * w (l • (z-y)) := integral_mono hInt hMajorant hSquare
      _ = B^2 * I := hScale
      _ ≤ B^2 * C^2 := mul_le_mul_of_nonneg_left hIC (sq_nonneg _)
      _ = _ := by dsimp only [B, K, d]; ring

end QG.Scalar.Measurements.Stations
