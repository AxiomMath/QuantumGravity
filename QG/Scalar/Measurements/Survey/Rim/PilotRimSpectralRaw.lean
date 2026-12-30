import QG.Scalar.Measurements.Survey.Rim.PilotRimNormEnvelope
import QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalExterior

/-! Exterior and infrared estimates for each literal Cartesian component. -/

noncomputable section
open Set Metric MeasureTheory QG.ScalarModel

namespace QG.Scalar.Measurements.Stations

open QG.Boson.Labels
open QG.Scalar.Laboratory.NativePilotAdmission Canonical.StationSources

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Both frequency signs have rapid weighted leakage from the exact
paired carrier balls. The low-ball estimate uses the original Fourier
representatives and remains pointwise down to zero. -/
theorem pilotRimTensor_fourier_bounds (χ : ContDiffBump (0 : Space3)) (Z : ℝ) (m : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (y p : Space3) {r K : ℝ},
      ‖y‖ ≤ Z → ‖p‖ = K → (hr : 0 < r) → r ≤ 1 → 0 < K → 1 ≤ K*r →
      (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χ.rOut < ‖q‖) →
      let f := fourierSlice ((pilotRimTensor χ y p hr K hAnn,0) : Slice)
      let U := (pairedCarriers p (K/4))ᶜ
      (∀ i : Component,
        IntegrableOn (fun k => ((1+‖k‖/K) * ‖f k i‖)^2) U ∧
        (∫ k in U, ((1+‖k‖/K) * ‖f k i‖)^2) ≤ (A/(r*(K*r)^m))^2) ∧
      (∀ k : Space3, ‖k‖ < K/4 → ∀ i : Component,
        ‖f k i‖ ≤ B*Real.sqrt r/((K*r)^3*(K*r)^m)) := by
  obtain ⟨S,hS,hEnv⟩ := pilotRimTensor_envelopes χ Z
  obtain ⟨A,hA,hExt⟩ := grazingProfile_exterior_sq S hS (V := 1) zero_le_one 1 m
  obtain ⟨B,hB,hLow⟩ := grazingProfile_lowPointwise S hS (η := 1/4) (by norm_num) m
  refine ⟨4^m*A,B,mul_nonneg (by positivity) hA,hB,?_⟩
  intro y p r K hy hp hr hr₁ hK hKr hAnn f U
  obtain ⟨ePlus,eMinus,hPlus,hMinus,hProfile⟩ := hEnv y p hy hp hr hr₁ hK hKr hAnn
  have hPower : A/(r*(K*r/4)^m) = 4^m*A/(r*(K*r)^m) := by
    rw [div_pow]
    field_simp
  have hSep (k : Space3) (hk : k ∈ U) :
      K*r/4 ≤ r * ‖k-p‖ ∧ K*r/4 ≤ r * ‖k+p‖ := by
    have hPair : ¬ (k ∈ ball p (K/4) ∨ k ∈ ball (-p) (K/4)) := hk
    obtain ⟨h₀,h₁⟩ := not_or.mp hPair
    have h₀' : K/4 ≤ ‖k-p‖ := by simpa only [mem_ball,dist_eq_norm,not_lt] using h₀
    have h₁' : K/4 ≤ ‖k+p‖ := by simpa only [mem_ball,dist_eq_norm,sub_neg_eq_add,not_lt] using h₁
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left h₀' hr.le,
      mul_le_mul_of_nonneg_left h₁' hr.le]
  have hKp : ‖p‖ ≤ 1*K := by simp [hp]
  constructor
  · intro i
    cases i with
    | inl ab =>
      obtain ⟨a,b⟩ := ab
      have h := hExt hr hK hKr (by positivity : 0 < K*r/4)
        ((pilotRimTensor χ y p hr K hAnn).val a b) (ePlus a b) (eMinus a b) y p
        hKp (fun q => (hPlus a b q).trans ((le_div_iff₀ hr).mpr (mul_le_of_le_one_right (hS q) hr₁)))
        (fun q => (hMinus a b q).trans ((le_div_iff₀ hr).mpr (mul_le_of_le_one_right (hS q) hr₁)))
        (hProfile a b) U (measurableSet_ball.union measurableSet_ball).compl hSep
      simpa only [pow_one,hPower, f, fourierSlice,Sum.elim_inl,← transformSchwartz_apply] using h
    | inr a =>
      change IntegrableOn (fun k => ((1+‖k‖/K) * ‖transform (0 : Test) k‖)^2) U ∧
        (∫ k in U, ((1+‖k‖/K) * ‖transform (0 : Test) k‖)^2) ≤ _
      simp only [← transformSchwartz_apply,map_zero,zero_apply,norm_zero,mul_zero,
        zero_pow (by decide : 2 ≠ 0),integrableOn_zero,integral_zero,true_and,sq_nonneg]
  · intro k hk i
    cases i with
    | inl ab =>
      obtain ⟨a,b⟩ := ab
      have hCarrier : 2*(1/4 : ℝ)*K ≤ ‖p‖ := by rw [hp]; linarith
      have h := hLow hr hK ((pilotRimTensor χ y p hr K hAnn).val a b)
        (ePlus a b) (eMinus a b) y p hCarrier
        (fun q => (hPlus a b q).trans ((le_div_iff₀ hr).mpr (mul_le_of_le_one_right (hS q) hr₁)))
        (fun q => (hMinus a b q).trans ((le_div_iff₀ hr).mpr (mul_le_of_le_one_right (hS q) hr₁)))
        (hProfile a b) k (by simpa only [div_eq_mul_inv,one_mul,mul_comm] using hk)
      simpa only [f,fourierSlice,Sum.elim_inl,← transformSchwartz_apply] using h
    | inr a =>
      change ‖transform (0 : Test) k‖ ≤ _
      rw [← transformSchwartz_apply,map_zero,zero_apply,norm_zero]
      positivity

end QG.Scalar.Measurements.Stations
