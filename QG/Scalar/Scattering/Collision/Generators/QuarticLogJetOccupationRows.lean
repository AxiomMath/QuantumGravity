import QG.Scalar.Scattering.Collision.Angular.ScalarPairChargeLogJet
import QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticActiveCut

/-! Uniform logarithmic Schur rows for all spins below the full collision scale. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

open private dilatedPairKernel from QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticChargeLogJet
open private angular_rows_to_occupation_rows from QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticActiveCut
open private invariantMass_le_lab_energy from QG.Scalar.Scattering.Collision.Occupation.PairEnergySmallSchur

/-- The order-`k` log collision derivative of the original unadjusted quartic
pair kernel at two arguments in unit-full-mass coordinates. -/
def unadjustedQuarticLogJet (A : CollisionData) (c : Constants) (k : ℕ) (x : ℝ)
    (i j : Spins 2) (p q : Shell 2) : ℂ :=
  iteratedDeriv k (dilatedPairKernel A c p q i j) x

private theorem exp_log_weight_shift_le (N : ℕ) (x b : ℝ) (hb : b ≤ 0) :
    Real.exp (x+b) * (1+|x+b|)^N ≤
      (N.factorial * Real.exp 1) * (Real.exp x * (1+|x|)^N) := by
  have habs : 1+|x+b| ≤ (1+|x|)*(1+|b|) := by
    have h := abs_add_le x b
    nlinarith only [h, mul_nonneg (abs_nonneg x) (abs_nonneg b)]
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|x+b|) habs N
  rw [mul_pow] at hpow
  have hfac : 0 < (N.factorial : ℝ) := by positivity
  have hpoly : (1+|b|)^N ≤ N.factorial * Real.exp (1+|b|) := by
    have h := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (1+|b|) (by positivity) N)
    exact h.trans_eq (mul_comm _ _)
  have hbound : Real.exp b * (1+|b|)^N ≤ N.factorial * Real.exp 1 := by
    refine (mul_le_mul_of_nonneg_left hpoly (Real.exp_nonneg b)).trans_eq ?_
    rw [← mul_left_comm, ← Real.exp_add, abs_of_nonpos hb, show b+(1+-b) = 1 by ring]
  calc
    _ ≤ Real.exp (x+b) * ((1+|x|)^N * (1+|b|)^N) :=
      mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)
    _ = (Real.exp b * (1+|b|)^N) * (Real.exp x * (1+|x|)^N) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound (by positivity)

private theorem logAngular_weight_le (k : ℕ) (z : ℝ) :
    (1+|z|)^(k+5) * (1+(Real.log (2/Real.exp z))^2) ≤
      (1+(1+|Real.log 2|)^2) * (1+|z|)^(k+7) := by
  let L := 1 + |Real.log 2|
  let J := 1 + |z|
  have hJ : 1 ≤ J := le_add_of_nonneg_right (abs_nonneg _)
  have hlog : |Real.log (2/Real.exp z)| ≤ L*J := by
    rw [Real.log_div (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    refine (abs_sub _ _).trans ?_
    dsimp only [L, J]
    nlinarith only [mul_nonneg (abs_nonneg (Real.log 2)) (abs_nonneg z), abs_nonneg z]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hlog 2
  rw [sq_abs, mul_pow] at hsq
  have hPrice : 1 + (Real.log (2/Real.exp z))^2 ≤ (1+L^2)*J^2 := by
    nlinarith only [hsq, one_le_pow₀ hJ (n := 2)]
  calc
    _ ≤ J^(k+5) * ((1+L^2)*J^2) := mul_le_mul_of_nonneg_left hPrice (by positivity)
    _ = _ := by change _ = (1+L^2)*J^(k+5+2); rw [pow_add]; ring

/-- A single threshold and a single constant control the two original pair
angular rows for every spin pair, including arbitrary positive active
invariant submasses bounded by the unit full energy. -/
theorem unadjustedQuarticLogJet_uniform_angular_rows
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A) (k : ℕ) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (0 : ℝ), ∀ (Q : Four), Q ∈ futureCone → Q.1 ≤ 1 →
      ∀ (x : ℝ), Real.exp x ≤ a → ∀ (i j : Spins 2) (p : Angle),
      let K (v w : Angle) := unadjustedQuarticLogJet A c k x i j (boostedRestPair Q v) (boostedRestPair Q w)
      let B := ENNReal.ofReal (C * (Real.exp x * (1+|x|)^(k+7)))
      (∫⁻ q, ‖K p q‖ₑ ∂phaseTwo) ≤ B ∧ (∫⁻ q, ‖K q p‖ₑ ∂phaseTwo) ≤ B := by
  obtain ⟨aS, haS, CS, hCS, hScalar⟩ := exists_dilatedPairKernel_scalar_logJet_schur A c k
  obtain ⟨aN, haN, CN, hCN, hOther⟩ := exists_dilatedPairKernel_nonscalar_logJet_schur A c hCharge k
  let L := 1 + (1+|Real.log 2|)^2
  let F : ℝ := (k+7).factorial * Real.exp 1
  let C := (CS+CN)*L*F
  refine ⟨min aS aN, ⟨lt_min haS.1 haN.1, (min_le_left _ _).trans haS.2⟩,
    C, by positivity, ?_⟩
  intro Q hQ hQ₁ x hx i j p K B
  let b := Real.log (invariantMass Q^2)
  let z := x+b
  let t := Real.exp z
  have hm : 0 < invariantMass Q := invariantMass_pos_of_future _ hQ
  have hm₁ : invariantMass Q ≤ 1 := (invariantMass_le_lab_energy hQ).trans hQ₁
  have hb : b ≤ 0 :=
    Real.log_nonpos (sq_nonneg _) (by simpa using pow_le_pow_left₀ hm.le hm₁ 2)
  have ht : t ≤ min aS aN := (Real.exp_le_exp.mpr (add_le_of_nonpos_right hb)).trans hx
  have hScale : (CS+CN) * (t*(1+|z|)^(k+5)) * (1+(Real.log (2/t))^2) ≤
      C * (Real.exp x * (1+|x|)^(k+7)) := by
    calc
      _ = ((CS+CN)*t) * ((1+|z|)^(k+5)*(1+(Real.log (2/t))^2)) := by ring
      _ ≤ ((CS+CN)*t) * (L*(1+|z|)^(k+7)) :=
        mul_le_mul_of_nonneg_left (logAngular_weight_le k z) (by positivity)
      _ = ((CS+CN)*L) * (t*(1+|z|)^(k+7)) := by ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (exp_log_weight_shift_le (k+7) x b hb)
          (show 0 ≤ (CS+CN)*L by positivity)
        exact h.trans_eq (by unfold C F; ring)
  have hS : CS * (t*(1+|z|)^(k+5)) * (1+(Real.log (2/t))^2) ≤
      (CS+CN) * (t*(1+|z|)^(k+5)) * (1+(Real.log (2/t))^2) := by gcongr; exact le_add_of_nonneg_right hCN
  have hN : CN * (t*(1+|z|)^k) * (1+(Real.log (2/t))^2) ≤
      (CS+CN) * (t*(1+|z|)^(k+5)) * (1+(Real.log (2/t))^2) := by
    have hpow : (1+|z|)^k ≤ (1+|z|)^(k+5) :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (by omega)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_left hCS)
        (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity) (by positivity))
      (by positivity)
  by_cases h : allScalar i ∧ allScalar j
  · obtain ⟨hleft, hright⟩ := hScalar Q hQ i j h.1 h.2 x (ht.trans (min_le_left _ _)) p
    have hB := ENNReal.ofReal_le_ofReal (hS.trans hScale)
    exact ⟨hleft.trans hB, hright.trans hB⟩
  · obtain ⟨hleft, hright⟩ := hOther Q hQ i j h x (ht.trans (min_le_right _ _)) p
    have hB := ENNReal.ofReal_le_ofReal (hN.trans hScale)
    exact ⟨hleft.trans hB, hright.trans hB⟩

/-- The original occupation measures inherit both uniform rows from their
angular phase measure. A measurable representative of the jet is supplied
for the disintegration. -/
theorem unadjustedQuarticLogJet_uniform_occupation_rows
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A) (k : ℕ) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (0 : ℝ), ∀ (Q : Four), Q.1 ≤ 1 →
      ∀ (x : ℝ), Real.exp x ≤ a → ∀ (i j : Spins 2),
      let K (p q : Shell 2) := unadjustedQuarticLogJet A c k x i j p q
      let B := ENNReal.ofReal (C * (Real.exp x * (1+|x|)^(k+7)))
      Measurable (fun z : Shell 2 × Shell 2 => K z.1 z.2) →
      (∀ᵐ p ∂occupationFibreMeasure 0 Q, (∫⁻ q, ‖K p q‖ₑ ∂occupationFibreMeasure 0 Q) ≤ B) ∧
      (∀ᵐ q ∂occupationFibreMeasure 0 Q, (∫⁻ p, ‖K p q‖ₑ ∂occupationFibreMeasure 0 Q) ≤ B) := by
  obtain ⟨a, ha, C, hC, hRows⟩ := unadjustedQuarticLogJet_uniform_angular_rows A c hCharge k
  refine ⟨a, ha, C, hC, ?_⟩
  intro Q hQ x hx i j K B hK
  exact angular_rows_to_occupation_rows hK.enorm B
    (fun hFuture p => hRows Q hFuture hQ x hx i j p)

end QG.Scalar.Scattering
