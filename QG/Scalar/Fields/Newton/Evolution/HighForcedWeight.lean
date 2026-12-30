import QG.Scalar.Fields.Newton.Evolution.HighForcedFlight
import QG.Scalar.Fields.Operators.MomentumFlights
import QG.Scalar.Geometry.Flow.Composition
import QG.Scalar.Geometry.Dirichlet.VariationQuotient
import QG.Scalar.Geometry.Flow.WordNorm
import QG.Scalar.Laboratory.Newton.Shear.NewtonLabelRecovery
import QG.Scalar.Laboratory.Newton.Shear.NewtonWeightedIncrements
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The first-label error of a solved curve relative to free flight. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory Canonical.BH.RegularFlow Geometry.Dirichlet
open QG.Scalar.Geometry (norm_eq_zero_ae x_smul xNorm_nonneg xNorm_smul)
open private amplitude_congr norm_congr from QG.Scalar.Geometry.Flow.Composition
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private forced_flight_sub from QG.Scalar.Fields.Newton.Evolution.HighForcedFlight
open private first_weight_toAmp from QG.Scalar.Laboratory.Newton.Shear.NewtonLabelRecovery
open private normAmp_real_smul from QG.Scalar.Geometry.Dirichlet.VariationQuotient

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem weighted_free_flight (w : Space3 → ℝ) (s : ℝ) (g : Amp) :
    weightAmp w (freeFlight s g) = freeFlight s (weightAmp w g) := by
  funext k i
  simp only [weightAmp, freeFlight, Pi.smul_apply, smul_eq_mul]
  ring

private theorem weighted_velocity_smul (w : Space3 → ℝ) (a : ℝ) (g : Amp) :
    weightAmp w (vectorField (a • g)) = a • weightAmp w (vectorField g) := by
  funext k i
  simp only [weightAmp, vectorField, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

private theorem free_flight_normAmp (s : ℝ) (g : Amp) :
    normAmp (freeFlight s g) = normAmp g := by
  simpa only [xNorm_zero_eq_normAmp] using newton_free_flight_xNorm 0 s g

/-- On a signed segment, uniform order-two and low-ball bounds on the gradient
residual control the first physical label of the difference from free flight. -/
theorem high_forced_weight (c : Constants) :
    ∃ M ≥ (0 : ℝ), ∀ {ρ T t U : ℝ} {grad : Amp → Amp} {z : Amp} {y : ℝ → Amp},
      solves ρ grad z y T → |t| ≤ T →
      (∀ s ∈ uIcc 0 t, SmoothEnergy (grad (y s)) ∧
        xNorm 2 (grad (y s) - y s) ≤ U ∧
        ∀ u ∈ Ioc (0 : ℝ) 1,
          normAmp ((Metric.ball (0 : Space3) u).indicator (grad (y s) - y s)) ≤ U * Real.sqrt u) →
      Amplitude (weightAmp (labelWeight 1) (toAmp c (y t - freeFlight t z))) ∧
        normAmp (weightAmp (labelWeight 1) (toAmp c (y t - freeFlight t z))) ≤ M * |t| * U := by
  obtain ⟨M, hM, hUniform⟩ := newton_weighted_velocity c (B := 1) zero_le_one
  obtain ⟨_, _, hUnit⟩ := hUniform 1 zero_lt_one
  refine ⟨M, hM, ?_⟩
  intro ρ T t U grad z y hSolve ht hForce
  let w := newtonFirstWeight c
  have hVelocity {g : Amp} (hg : X 2 g) (hCost : xNorm 2 g ≤ U)
      (hLow : ∀ u ∈ Ioc (0 : ℝ) 1,
        normAmp ((Metric.ball (0 : Space3) u).indicator g) ≤ U * Real.sqrt u) :
      Amplitude (weightAmp w (vectorField g)) ∧ normAmp (weightAmp w (vectorField g)) ≤ M * U := by
    obtain ⟨hgAmp, hgNorm⟩ := amplitude_norm_of_order hg
    by_cases hU : 0 < U
    · have hScale : U⁻¹ * U = 1 := inv_mul_cancel₀ hU.ne'
      have hCost' : xNorm 2 (U⁻¹ • g) ≤ 1 := by
        rw [xNorm_smul _ hg, abs_of_nonneg (inv_nonneg.mpr hU.le), ← hScale]
        exact mul_le_mul_of_nonneg_left hCost (inv_nonneg.mpr hU.le)
      have hLow' (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) :
          normAmp ((Metric.ball (0 : Space3) u).indicator (U⁻¹ • g)) ≤ 1 * Real.sqrt u := by
        have hBall := amplitude_indicator hgAmp (Metric.isOpen_ball (x := (0 : Space3))
          (ε := u)).measurableSet
        have hInd : (Metric.ball (0 : Space3) u).indicator (U⁻¹ • g) =
            U⁻¹ • (Metric.ball (0 : Space3) u).indicator g :=
          Set.indicator_const_smul (Metric.ball (0 : Space3) u) (U⁻¹ : ℝ) g
        rw [hInd, normAmp_real_smul _ hBall, abs_of_nonneg (inv_nonneg.mpr hU.le)]
        calc
          _ ≤ U⁻¹ * (U * Real.sqrt u) := mul_le_mul_of_nonneg_left (hLow u hu) (inv_nonneg.mpr hU.le)
          _ = _ := by rw [← mul_assoc, hScale]
      obtain ⟨hAmp, hNorm, _⟩ := hUnit (x_smul U⁻¹ hg) hCost' hLow'
      have hOriginal : g = U • (U⁻¹ • g) := by
        rw [smul_smul, mul_inv_cancel₀ hU.ne', one_smul]
      rw [hOriginal, weighted_velocity_smul]
      refine ⟨?_, ?_⟩
      · exact amplitude_smul (U : ℂ) hAmp
      · rw [normAmp_real_smul _ hAmp, abs_of_nonneg hU.le, mul_comm M U]
        exact mul_le_mul_of_nonneg_left hNorm hU.le
    · have hg₀ : normAmp g = 0 :=
        le_antisymm (hgNorm.trans (hCost.trans (le_of_not_gt hU))) (Real.sqrt_nonneg _)
      have hU₀ : U = 0 := le_antisymm (le_of_not_gt hU) (hg₀ ▸ hgNorm.trans hCost)
      have hZero : weightAmp w (vectorField g) =ᵐ[volume] (0 : Amp) := by
        filter_upwards [norm_eq_zero_ae hgAmp hg₀] with k hk
        funext i
        simp [weightAmp, vectorField, hk]
      refine ⟨amplitude_congr hZero.symm zero_amplitude, ?_⟩
      rw [norm_congr hZero, normAmp_zero, hU₀, mul_zero]
  have hArc : uIcc 0 t ⊆ Icc (-T) T :=
    uIcc_subset_Icc (abs_le.mp (by simpa only [abs_zero] using (abs_nonneg t).trans ht))
      (abs_le.mp ht)
  let F (s : ℝ) := freeFlight (-s) (y s)
  let V (s : ℝ) := freeFlight (-s) (vectorField (grad (y s) - y s))
  have hX (s : ℝ) (hs : s ∈ uIcc 0 t) : X 2 (grad (y s) - y s) :=
    x_sub ((hForce s hs).1 2) ((hSolve.2 s (hArc hs)).2.1 2)
  have hBound (s : ℝ) (hs : s ∈ uIcc 0 t) :
      Amplitude (weightAmp w (V s)) ∧ normAmp (weightAmp w (V s)) ≤ M * U := by
    obtain ⟨hAmp, hNorm⟩ := hVelocity (hX s hs) (hForce s hs).2.1 (hForce s hs).2.2
    dsimp only [V]
    rw [weighted_free_flight, free_flight_normAmp]
    exact ⟨freeFlight_valid _ hAmp, hNorm⟩
  -- Center the signed segment so the increment theorem applies with radius |t| / 2.
  have hShift (s : ℝ) (hs : |s| ≤ |t| / 2) : s + t / 2 ∈ uIcc 0 t := by
    obtain ⟨hLeft, hRight⟩ := abs_le.mp hs
    by_cases ht₀ : 0 ≤ t
    · rw [abs_of_nonneg ht₀] at hLeft hRight
      rw [uIcc_of_le ht₀]
      exact ⟨by linarith, by linarith⟩
    · have ht₀' := le_of_not_ge ht₀
      rw [abs_of_nonpos ht₀'] at hLeft hRight
      rw [uIcc_of_ge ht₀']
      exact ⟨by linarith, by linarith⟩
  have hU : 0 ≤ U := (xNorm_nonneg _ _).trans (hForce t right_mem_uIcc).2.1
  have hInc := newton_weighted_increments (newtonFirstWeight_measurable c)
    (newtonFirstWeight_nonneg c) (mul_nonneg hM hU)
    (y := fun s => F (s + t / 2)) (v := fun s => V (s + t / 2))
    (fun s hs => freeFlight_X _ ((hSolve.2 _ (hArc (hShift s hs))).2.1 0))
    (fun s hs => freeFlight_X _ (vectorField_X0 (hX _ (hShift s hs))))
    (fun s hs => (high_forced_flight_hasDerivAt hSolve 0 (abs_le.mpr (hArc (hShift s hs)))
      (hForce _ (hShift s hs)).1).comp_add_const s (t / 2))
    (fun s hs => hBound _ (hShift s hs))
    (t / 2) (by rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)])
    (-(t / 2)) (by rw [abs_neg, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)])
  have hEnds : t / 2 + t / 2 = t := by ring
  rw [hEnds, neg_add_cancel, sub_neg_eq_add, hEnds] at hInc
  have hEq : freeFlight t (weightAmp w (F t - F 0)) =ᵐ[volume]
      weightAmp w (y t - freeFlight t z) := by
    rw [← weighted_free_flight, forced_flight_sub]
    dsimp only [F]
    rw [← freeFlight_add_time, neg_add_cancel, freeFlight_zero, neg_zero, freeFlight_zero]
    filter_upwards [hSolve.1] with k hk
    funext i
    simp only [weightAmp, Pi.smul_apply, Pi.sub_apply, freeFlight, hk]
  rw [first_weight_toAmp]
  refine ⟨amplitude_congr hEq (freeFlight_valid t hInc.1), ?_⟩
  rw [← norm_congr hEq, free_flight_normAmp, mul_right_comm M]
  exact hInc.2

end QG.Scalar.Fields
