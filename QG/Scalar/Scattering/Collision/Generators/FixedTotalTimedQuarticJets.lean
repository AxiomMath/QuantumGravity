import QG.Scalar.Scattering.Collision.Generators.FixedTotalTimedQuarticPairRows
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalAdjustedQuarticLogDerivative

/-! Integrating the exact adjusted quartic jets on one geometric chart. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private extendedCorrectionProfile activeScale_dilated_mem adjustedAngularRows_of_bound
  from QG.Scalar.Scattering.Collision.Generators.AdjustedQuarticLogJet
open private future_smul from QG.Scalar.Scattering.Trees.Vertices.FourScalarHardBound
open private angular_rows_to_occupation_rows from QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticActiveCut
open private fixedTotalQuartic_entry_lintegral_bound_of_schur
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalAdjustedQuarticIntegralSupport
open private ae_hasDerivAt_fixedTotalAdjustedQuarticJetEntry finite_quartic_restSpectatorMeasure
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalAdjustedQuarticLogDerivative
attribute [local instance] finite_quartic_restSpectatorMeasure

local notation "Fibre" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "μ" n => fixedTotalSpectatorMeasure 0 0 n (1,0)

/-- The corrected order-`k` angular price uses only profile derivatives through `k`.
It bounds both integrability of the individual spin entries and the full Wick lift. -/
theorem exists_fixedTotalTimedQuarticJetEntry_integrable (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (k : ℕ) (B : ℝ) (hB₀ : 0 ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ (β : ℝ → ℝ) {X : ℝ},
      ContDiffOn ℝ k (fun y => β (Real.exp y)) (Iio X) →
      (∀ j ≤ k, ∀ x < X, ‖iteratedDeriv j (fun y => β (Real.exp y)) x‖ ≤ B) →
      ∀ x : ℝ, Real.exp x ≤ fixedTotalTimedQuarticCap A → x < X →
      ∀ n (u v : Fibre),
        let M := pairOnlyBlock (fun p q i j => measuredAdjustedQuarticLogJet A c β k X x i j p q)
        let D := C * (Real.exp x * (1+|x|)^(k+7))
        (∀ i j : Spins 2,
          let F := fixedTotalAdjustedQuarticJetEntry A c β k X x n u v i j
          Integrable F (μ n) ∧ (∫ z, ‖F z‖ ∂μ n) ≤ D * ‖u (0+n)‖ * ‖v (0+n)‖) ∧
        ‖fixedTotalLifted M (1,0) 0 0 n (fixedTotalOccupationSumWave u)
          (fixedTotalOccupationSumWave v)‖ ≤
          (Fintype.card (Spins 2) : ℝ)^2 *
            ((Fintype.card (Fin 2 ↪ Fin (2+n)) : ℝ)/2) * D * ‖u (0+n)‖ * ‖v (0+n)‖ := by
  obtain ⟨C,hC,hRows⟩ := unadjustedQuarticLogJet_uniform_angular_rows_allOrders A c hCharge k
  obtain ⟨K,hK,hPoint⟩ := trialPairCorrection_pointwise A c
  let J : ℝ := K * (2^k * B)
  have hJ : 0 ≤ J := by positivity
  let C' := C + J * phaseTwo.real univ
  have hC' : 0 ≤ C' := add_nonneg hC (mul_nonneg hJ ENNReal.toReal_nonneg)
  refine ⟨C',hC',?_⟩
  intro β X hβ hB x hx hxX n u v M D
  have hg (Q : Four) (hQ : Q ∈ futureCone) (hE : Q.1 ≤ 1) (s t : Angle) (i j : Spins 2) :
      let m := Real.exp (logMassOfLogCollision c x)
      ‖trialPairCorrection A c (extendedCorrectionProfile β k X) (m • boostedRestPair Q s)
        (m • boostedRestPair Q t) i j‖ₑ ≤ ENNReal.ofReal (J * Real.exp x) := by
    intro m
    let γ := extendedCorrectionProfile β k X
    let a := c.G * invariantMass (m • Q)^2 / c.hbar
    have hm : 0 < m := Real.exp_pos _
    have ha := activeScale_dilated_mem c hxX Q hQ hE
    have hγ : |γ a| ≤ 2^k * B := by
      dsimp only [γ, extendedCorrectionProfile]
      rw [indicator_of_mem ha.1, ← Real.norm_eq_abs]
      exact norm_trialCorrectionLogProfile_le β k hβ hB ha.1
    rw [← ofReal_norm, ← boostedRestPair_smul hm Q hQ, ← boostedRestPair_smul hm Q hQ]
    apply ENNReal.ofReal_le_ofReal
    refine (hPoint γ (m • Q) (future_smul hQ hm) s t i j).trans ?_
    calc
      K * (a * |γ a|) ≤ K * (Real.exp x * (2^k * B)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul ha.2 hγ (abs_nonneg _) (Real.exp_pos _).le) hK
      _ = J * Real.exp x := by dsimp only [J]; ring
  have hxE : Real.exp x < min 1 (A.edge/2) := hx.trans_lt (fixedTotalTimedQuarticCap_lt_edge A)
  have hD : 0 ≤ D := mul_nonneg hC' (mul_nonneg (Real.exp_nonneg _) (by positivity))
  have hm (i j : Spins 2) : Measurable (fun z : Shell 2 × Shell 2 => M 2 2 z.1 z.2 i j) := by
    simpa only [M, pairOnlyBlock_two_two] using
      measurable_measuredAdjustedQuarticLogJet A c hCharge β k hβ x i j
  have hSchur (i j : Spins 2) (Q : Four) (hE : Q.1 ≤ 1) :
      (∀ᵐ p ∂occupationFibreMeasure 0 Q,
        (∫⁻ q, ‖M 2 2 p q i j‖ₑ ∂occupationFibreMeasure 0 Q) ≤ ENNReal.ofReal D) ∧
      (∀ᵐ q ∂occupationFibreMeasure 0 Q,
        (∫⁻ p, ‖M 2 2 p q i j‖ₑ ∂occupationFibreMeasure 0 Q) ≤ ENNReal.ofReal D) :=
    angular_rows_to_occupation_rows (Q := Q) (hm i j).enorm (ENNReal.ofReal D) (fun hQ p => by
      have he := adjustedAngularRows_of_bound A c hCharge β k (X := X) hxE hC hJ Q hQ hE i j p
        (hRows Q hQ hE x hx i j p) (fun s t => hg Q hQ hE s t i j)
      simpa only [M, pairOnlyBlock_two_two, D, C'] using he)
  refine ⟨?_, fixedTotalLifted_quartic_bound_of_schur M hD hm hSchur unitOccupationTotal_future
    le_rfl n u v⟩
  intro i j F
  have hEn := fixedTotalQuartic_entry_lintegral_bound_of_schur M hD n u v i j
    (hm i j) (hSchur i j)
  change (∫⁻ z, ‖F z‖ₑ ∂μ n) ≤ ENNReal.ofReal (D * ‖u (0+n)‖ * ‖v (0+n)‖) at hEn
  have hMf : Measurable F :=
    (measurable_fixedTotalAdjustedQuarticJetEntry A c hCharge β k hβ n u v i j).of_uncurry_left
  have hInt : Integrable F (μ n) :=
    ⟨hMf.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr (hEn.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hInt,?_⟩
  rw [integral_norm_eq_lintegral_enorm hMf.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hEn).trans_eq (ENNReal.toReal_ofReal (by positivity))

/-- The exact lifted quartic derivative is valid on the same chart at every order.
Higher local derivatives justify the integral exchange, while the order-`k`
price is the independent bound above. -/
theorem hasDerivAt_fixedTotalTimedQuarticLiftLogJet
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A)
    (β : ℝ → ℝ) (k : ℕ) {X B : ℝ}
    (hβ : ContDiffOn ℝ (k+2 : ℕ) (fun y => β (Real.exp y)) (Iio X)) (hB₀ : 0 ≤ B)
    (hB : ∀ j ≤ k+2, ∀ x < X, ‖iteratedDeriv j (fun y => β (Real.exp y)) x‖ ≤ B)
    {x : ℝ} (hx : Real.exp x < fixedTotalTimedQuarticCap A) (hxX : x < X)
    (n : ℕ) (u v : Fibre) :
    let L (j : ℕ) (y : ℝ) := fixedTotalLifted
      (pairOnlyBlock (fun p q i l => measuredAdjustedQuarticLogJet A c β j X y i l p q))
      (1,0) 0 0 n (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)
    HasDerivAt (L k) (L (k+1) x) x := by
  intro L
  have hk : k ≤ k+2 := by omega
  have hk' : k+1 ≤ k+2 := by omega
  have hβ₀ : ContDiffOn ℝ k (fun y => β (Real.exp y)) (Iio X) :=
    hβ.of_le (by exact_mod_cast hk)
  have hβ₁ : ContDiffOn ℝ (k+1 : ℕ) (fun y => β (Real.exp y)) (Iio X) :=
    hβ.of_le (by exact_mod_cast hk')
  obtain ⟨_,_,hJet₀⟩ := exists_fixedTotalTimedQuarticJetEntry_integrable A c hCharge k B hB₀
  obtain ⟨_,_,hJet₁⟩ := exists_fixedTotalTimedQuarticJetEntry_integrable A c hCharge (k+1) B hB₀
  obtain ⟨C₂,_,hJet₂⟩ := exists_fixedTotalTimedQuarticJetEntry_integrable A c hCharge (k+2) B hB₀
  have h₀ := hJet₀ β hβ₀ (fun j hj => hB j (hj.trans hk))
  have h₁ := hJet₁ β hβ₁ (fun j hj => hB j (hj.trans hk'))
  have h₂ := hJet₂ β hβ hB
  let b := fixedTotalTimedQuarticCap A
  have hbE : b ≤ min 1 (A.edge/2) := (fixedTotalTimedQuarticCap_lt_edge A).le
  have hNear : {y : ℝ | y < X ∧ Real.exp y < b} ∈ 𝓝 x :=
    inter_mem (isOpen_Iio.mem_nhds hxX)
      (Real.continuous_exp.continuousAt.eventually_lt continuousAt_const hx)
  obtain ⟨l,r,hxI,hr,hSub⟩ := exists_Icc_mem_subset_of_mem_nhds hNear
  have hxOpen : x ∈ Ioo l r := by
    rw [← interior_Icc, mem_interior_iff_mem_nhds]
    exact hr
  let D (y : ℝ) := C₂ * (Real.exp y * (1 + |y|)^((k+2)+7)) * ‖u (0+n)‖ * ‖v (0+n)‖
  have hD : Continuous D := by unfold D; fun_prop
  obtain ⟨w, _, hMax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hxI⟩ hD.continuousOn
  have hIntegral (i j : Spins 2) :
      HasDerivAt (fun y => ∫ z, fixedTotalAdjustedQuarticJetEntry A c β k X y n u v i j z ∂μ n)
        (∫ z, fixedTotalAdjustedQuarticJetEntry A c β (k+1) X x n u v i j z ∂μ n) x := by
    refine hasDerivAt_integral_of_two_integrable_logJets
      (fun y => fixedTotalAdjustedQuarticJetEntry A c β k X y n u v i j)
      (fun y => fixedTotalAdjustedQuarticJetEntry A c β (k+1) X y n u v i j)
      (fun y => fixedTotalAdjustedQuarticJetEntry A c β (k+2) X y n u v i j)
      (C := D w) hxOpen.1 hxOpen.2 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro y _
      exact (measurable_fixedTotalAdjustedQuarticJetEntry A c hCharge β k hβ₀ n u v i j).of_uncurry_left.aestronglyMeasurable
    · exact ((h₀ x hx.le hxX n u v).1 i j).1
    · exact ((h₁ x hx.le hxX n u v).1 i j).1
    · exact measurable_fixedTotalAdjustedQuarticJetEntry A c hCharge β (k+2) hβ n u v i j
    · intro y hy
      have hy' := hSub hy
      obtain ⟨hi, hbnd⟩ := (h₂ y hy'.2.le hy'.1 n u v).1 i j
      exact ⟨hi, hbnd.trans (hMax (show y ∈ Icc l r from hy))⟩
    · filter_upwards [ae_hasDerivAt_fixedTotalAdjustedQuarticJetEntry A c hCharge β k hβ₁ n u v i j]
        with z hz y hy
      exact hz y (hSub hy).1 ((hSub hy).2.trans_le hbE)
    · filter_upwards [ae_hasDerivAt_fixedTotalAdjustedQuarticJetEntry A c hCharge β (k+1) hβ n u v i j]
        with z hz y hy
      exact hz y (hSub hy).1 ((hSub hy).2.trans_le hbE)
  simp only [L, fixedTotalLifted]
  exact HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    hIntegral i j)

end QG.Scalar.Scattering
