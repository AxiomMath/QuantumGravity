import QG.Scalar.Measurements.Survey.Rim.PilotRimSpectralRaw

/-! Exterior graph bounds at an arbitrary positive fraction of the carrier. -/

noncomputable section
open Set Metric MeasureTheory QG.ScalarModel

namespace QG.Scalar.Measurements.Stations

open QG.Boson.Labels QG.Scalar.Laboratory.NativePilotAdmission Canonical.StationSources

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The two signed carrier envelopes control every fixed scaled graph
weight outside the pair of balls of radius `η*K`. -/
theorem pilotRimGridEnergy_exterior (χ : ContDiffBump (0 : Space3)) (Z : ℝ) (j m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ A ≥ 0, ∀ (y p : Space3) {r K : ℝ},
      ‖y‖ ≤ Z → ‖p‖ = K → (hr : 0 < r) → r ≤ 1 → 0 < K → 1 ≤ K*r →
      (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χ.rOut < ‖q‖) →
      let f := fourierSlice ((pilotRimTensor χ y p hr K hAnn,0) : Slice)
      let U := (pairedCarriers p (η*K))ᶜ
      let F := fun k : Space3 => (1+‖k‖/K)^(2*j) * ScalarModel.sq f k
      IntegrableOn F U ∧ (∫ k in U, F k) ≤ (Fintype.card Component : ℝ)*(A/(r*(K*r)^m))^2 := by
  obtain ⟨S,hS,hEnv⟩ := pilotRimTensor_envelopes χ Z
  obtain ⟨A,hA,hExt⟩ := grazingProfile_exterior_sq S hS (V := 1) zero_le_one j m
  refine ⟨η⁻¹^m*A,mul_nonneg (by positivity) hA,?_⟩
  intro y p r K hy hp hr hr₁ hK hKr hAnn f U F
  obtain ⟨ePlus,eMinus,hPlus,hMinus,hProfile⟩ := hEnv y p hy hp hr hr₁ hK hKr hAnn
  have hPower : A/(r*(η*(K*r))^m) = η⁻¹^m*A/(r*(K*r)^m) := by
    rw [mul_pow, inv_pow]
    field_simp
  have hSep (k : Space3) (hk : k ∈ U) :
      η*(K*r) ≤ r * ‖k-p‖ ∧ η*(K*r) ≤ r * ‖k+p‖ := by
    have hPair : ¬ (k ∈ ball p (η*K) ∨ k ∈ ball (-p) (η*K)) := hk
    obtain ⟨h₀,h₁⟩ := not_or.mp hPair
    have h₀' : η*K ≤ ‖k-p‖ := by simpa only [mem_ball,dist_eq_norm,not_lt] using h₀
    have h₁' : η*K ≤ ‖k+p‖ := by simpa only [mem_ball,dist_eq_norm,sub_neg_eq_add,not_lt] using h₁
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left h₀' hr.le,
      mul_le_mul_of_nonneg_left h₁' hr.le]
  let G (i : Component) (k : Space3) := ((1+‖k‖/K)^j * ‖f k i‖)^2
  have hG (i : Component) : IntegrableOn (G i) U ∧
      (∫ k in U, G i k) ≤ (η⁻¹^m*A/(r*(K*r)^m))^2 := by
    cases i with
    | inl ab =>
      obtain ⟨a,b⟩ := ab
      have h := hExt hr hK hKr (by positivity : 0 < η*(K*r))
        ((pilotRimTensor χ y p hr K hAnn).val a b) (ePlus a b) (eMinus a b) y p
        (by simp [hp])
        (fun q => (hPlus a b q).trans ((le_div_iff₀ hr).mpr (mul_le_of_le_one_right (hS q) hr₁)))
        (fun q => (hMinus a b q).trans ((le_div_iff₀ hr).mpr (mul_le_of_le_one_right (hS q) hr₁)))
        (hProfile a b) U (measurableSet_ball.union measurableSet_ball).compl hSep
      simpa only [G,hPower,f,fourierSlice,Sum.elim_inl,← transformSchwartz_apply] using h
    | inr a =>
      change IntegrableOn (fun k => ((1+‖k‖/K)^j * ‖transform (0 : Test) k‖)^2) U ∧
        (∫ k in U, ((1+‖k‖/K)^j * ‖transform (0 : Test) k‖)^2) ≤ _
      simp only [← transformSchwartz_apply,map_zero,zero_apply,norm_zero,mul_zero,
        zero_pow (by decide : 2 ≠ 0),integrableOn_zero,integral_zero,true_and,sq_nonneg]
  have hF : F = fun k => ∑ i : Component, G i k := by
    funext k
    simp only [F,G,ScalarModel.sq,Finset.mul_sum,mul_pow,← pow_mul,Nat.mul_comm j 2]
  rw [hF]
  refine ⟨integrable_finsetSum _ (fun i _ => (hG i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (hG i).1)]
  exact (Finset.sum_le_sum (fun i _ => (hG i).2)).trans_eq (by simp [nsmul_eq_mul])

end QG.Scalar.Measurements.Stations
