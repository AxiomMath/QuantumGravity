import QG.Scalar.Scattering.Collision.Generators.QuarticLogJetMeasurable
import QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticCorrectionLogCoeff
import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialIntegrability

/-! The adjusted quartic derivative on the original fixed-total carrier. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private dilatedPairKernel from QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticChargeLogJet
open private quarticJetDomain contDiffAt_dilatedPairKernel_on_domain
  from QG.Scalar.Scattering.Collision.Generators.QuarticLogJetMeasurable
open private future_smul from QG.Scalar.Scattering.Trees.Vertices.FourScalarHardBound
open private invariantMass_le_lab_energy from QG.Scalar.Scattering.Collision.Occupation.PairEnergySmallSchur
open private norm_lintegral_add_le_of_uniform_bound
  from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialIntegrability
open private angular_rows_to_occupation_rows from QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticActiveCut

private def extendedCorrectionProfile (β : ℝ → ℝ) (k : ℕ) (X : ℝ) : ℝ → ℝ :=
  (Ioo 0 (Real.exp X)).indicator (trialCorrectionLogProfile β k)

private theorem measurable_extendedCorrectionProfile (β : ℝ → ℝ) (k : ℕ) {X : ℝ}
    (hβ : ContDiffOn ℝ k (fun y => β (Real.exp y)) (Iio X)) :
    Measurable (extendedCorrectionProfile β k X) := by
  classical
  rw [extendedCorrectionProfile, ← Set.piecewise_eq_indicator]
  exact (continuousOn_trialCorrectionLogProfile β k hβ).measurable_piecewise continuousOn_const
    measurableSet_Ioo

/-- The derivative of the free-profile trial quartic in unit full rest
coordinates. The correction is evaluated at the physical active scale. -/
def measuredAdjustedQuarticLogJet (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (k : ℕ) (X x : ℝ) (i j : Spins 2) (p q : Shell 2) : ℂ :=
  let m := Real.exp (logMassOfLogCollision c x)
  measuredUnadjustedQuarticLogJet A c k x i j p q +
    trialPairCorrection A c (extendedCorrectionProfile β k X) (m • p) (m • q) i j

private theorem measurable_trialPairCorrection_of_measurable (A : CollisionData) (c : Constants)
    (γ : ℝ → ℝ) (hγ : Measurable γ) (i j : Spins 2) :
    Measurable (fun z : Shell 2 × Shell 2 => trialPairCorrection A c γ z.1 z.2 i j) := by
  by_cases h : mixedPair i ∧ mixedPair j
  · have hScale : Measurable (fun z : Shell 2 × Shell 2 =>
        c.G * invariantMass (total z.1) ^ 2 / c.hbar) := by
      unfold invariantMass minkowski total nullVec
      fun_prop
    have hb := ((A.adjustment.1 0).1.continuous.measurable.comp (measurable_pairCos i j))
    simp only [trialPairCorrection, ite_eq_left h]
    exact ((measurable_treeEntry c i j).div_const 2).mul
      (Complex.continuous_ofReal.measurable.comp ((hγ.comp hScale).mul hb))
  · simp [trialPairCorrection, h]

theorem measurable_measuredAdjustedQuarticLogJet (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (β : ℝ → ℝ) (k : ℕ) {X : ℝ}
    (hβ : ContDiffOn ℝ k (fun y => β (Real.exp y)) (Iio X)) (x : ℝ) (i j : Spins 2) :
    Measurable (fun z : Shell 2 × Shell 2 =>
      measuredAdjustedQuarticLogJet A c β k X x i j z.1 z.2) := by
  unfold measuredAdjustedQuarticLogJet
  apply Measurable.add
  · exact (measurable_measuredUnadjustedQuarticLogJet A c hCharge k i j).comp
      (measurable_const.prodMk measurable_id)
  · let m := Real.exp (logMassOfLogCollision c x)
    have hp : Measurable (fun z : Shell 2 × Shell 2 => m • z.1) := by fun_prop
    have hq : Measurable (fun z : Shell 2 × Shell 2 => m • z.2) := by fun_prop
    have h : Measurable (fun z : Shell 2 × Shell 2 =>
        trialPairCorrection A c (extendedCorrectionProfile β k X) z.1 z.2 i j) :=
      measurable_trialPairCorrection_of_measurable A c (extendedCorrectionProfile β k X)
        (measurable_extendedCorrectionProfile β k hβ) i j
    change Measurable ((fun z : Shell 2 × Shell 2 =>
      trialPairCorrection A c (extendedCorrectionProfile β k X) z.1 z.2 i j) ∘
      (fun z : Shell 2 × Shell 2 => (m • z.1,m • z.2)))
    exact h.comp (hp.prodMk hq)

private theorem activeScale_dilated_mem (c : Constants) {X x : ℝ} (hx : x < X)
    (Q : Four) (hQ : Q ∈ futureCone) (hE : Q.1 ≤ 1) :
    let m := Real.exp (logMassOfLogCollision c x)
    let t := c.G * invariantMass (m • Q) ^ 2 / c.hbar
    t ∈ Ioo 0 (Real.exp X) ∧ t ≤ Real.exp x := by
  intro m t
  have hm := invariantMass_pos_of_future Q hQ
  have hle : invariantMass Q ≤ 1 := (invariantMass_le_lab_energy hQ).trans hE
  have heq : t = Real.exp x * invariantMass Q ^ 2 := by
    dsimp only [t]
    rw [invariantMass_smul m (Real.exp_pos _).le, mul_pow]
    calc
      _ = (c.G * m ^ 2 / c.hbar) * invariantMass Q ^ 2 := by ring
      _ = _ := by rw [logCollision_exp_logMass]
  have ht : t ≤ Real.exp x := by
    rw [heq]
    exact mul_le_of_le_one_right (Real.exp_pos x).le (pow_le_one₀ hm.le hle)
  exact ⟨⟨by rw [heq]; positivity, ht.trans_lt (Real.exp_lt_exp.mpr hx)⟩, ht⟩

/-- The measurable representative equals the literal order-k trial
derivative on each timelike angular fibre in the small full-scale region. -/
theorem measuredAdjustedQuarticLogJet_eq (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (β : ℝ → ℝ) (k : ℕ) {X x : ℝ}
    (hβ : ContDiffOn ℝ k (fun y => β (Real.exp y)) (Iio X))
    (hx : x < X) (hxE : Real.exp x < min 1 (A.edge/2))
    (i j : Spins 2) (Q : Four) (hQ : Q ∈ futureCone) (hE : Q.1 ≤ 1) (a b : Angle) :
    let p := boostedRestPair Q a
    let q := boostedRestPair Q b
    measuredAdjustedQuarticLogJet A c β k X x i j p q =
      iteratedDeriv k (fun y =>
        let m := Real.exp (logMassOfLogCollision c y)
        trialPrescribedBlock A c β 2 2 (m • p) (m • q) i j) x := by
  intro p q
  have hp : total p = Q := total_boostedRestPair Q hQ a
  have hq : total q = Q := total_boostedRestPair Q hQ b
  have hpF : total p ∈ futureCone := hp ▸ hQ
  have he : total p = total q := hp.trans hq.symm
  have hd : (x,(p,q)) ∈ quarticJetDomain A := ⟨hxE,hpF,he,hp ▸ hE⟩
  have hBase := contDiffAt_dilatedPairKernel_on_domain A c hCharge k i j x p q hd
  let s := Real.log (invariantMass (total p)^2)
  have hm : 0 < invariantMass Q := invariantMass_pos_of_future _ hQ
  have hm₁ : invariantMass Q ≤ 1 := (invariantMass_le_lab_energy hQ).trans hE
  have hs : s ≤ 0 := by
    dsimp only [s]
    rw [hp]
    exact Real.log_nonpos (sq_nonneg _) (pow_le_one₀ hm.le hm₁)
  have hβ' := hβ.contDiffAt (isOpen_Iio.mem_nhds ((add_le_of_nonpos_right hs).trans_lt hx))
  let F (y : ℝ) := Real.exp y * β (Real.exp y)
  let g (y : ℝ) := trialPairCorrection A c β (Real.exp (logMassOfLogCollision c y) • p)
    (Real.exp (logMassOfLogCollision c y) • q) i j
  have hg := trialPairCorrection_logMass_dilation A c β p q hpF he i j
  have hG : ContDiffAt ℝ k g x := by
    have hFA : ContDiffAt ℝ k F (x+s) := Real.contDiff_exp.contDiffAt.mul hβ'
    have hShift : ContDiffAt ℝ k (fun y => F (y+s)) x :=
      hFA.comp x (contDiffAt_id.add contDiffAt_const)
    have hReal : ContDiffAt ℝ k (fun y => (F (y+s) : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x hShift
    simp_rw [g, hg]
    by_cases h : mixedPair i ∧ mixedPair j
    · simp only [ite_eq_left h]
      exact contDiffAt_const.mul hReal
    · simp only [ite_eq_right h]
      exact contDiffAt_const
  change _ = iteratedDeriv k (fun y => dilatedPairKernel A c p q i j y + g y) x
  rw [iteratedDeriv_fun_add hBase hG, iteratedDeriv_trialPairCorrection_logMass A c β p q hpF he
    i j k x hβ']
  rw [measuredAdjustedQuarticLogJet, measuredUnadjustedQuarticLogJet_eq A c k x hxE i j Q hQ hE,
    unadjustedQuarticLogJet]
  congr 1
  let m := Real.exp (logMassOfLogCollision c x)
  have ht : c.G * invariantMass (m • Q)^2 / c.hbar ∈ Ioo 0 (Real.exp X) :=
    (activeScale_dilated_mem c hx Q hQ hE).1
  change trialPairCorrection A c (extendedCorrectionProfile β k X) (m • p) (m • q) i j =
    trialPairCorrection A c (trialCorrectionLogProfile β k) (m • p) (m • q) i j
  simp only [trialPairCorrection, total_smul m (Real.exp_pos _).le, hp,
    extendedCorrectionProfile, indicator_of_mem ht]

private theorem correctionAngularLogJet_bound (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (k : ℕ) {X B : ℝ}
    (hβ : ContDiffOn ℝ k (fun y => β (Real.exp y)) (Iio X)) (hB₀ : 0 ≤ B)
    (hB : ∀ j ≤ k, ∀ x < X, ‖iteratedDeriv j (fun y => β (Real.exp y)) x‖ ≤ B) :
    ∃ J ≥ (0 : ℝ), ∀ x < X, ∀ (Q : Four), Q ∈ futureCone → Q.1 ≤ 1 →
      ∀ (a b : Angle) (i j : Spins 2),
      let m := Real.exp (logMassOfLogCollision c x)
      ‖trialPairCorrection A c (extendedCorrectionProfile β k X) (m • boostedRestPair Q a)
        (m • boostedRestPair Q b) i j‖ₑ ≤ ENNReal.ofReal (J * Real.exp x) := by
  obtain ⟨K,hK,hPoint⟩ := trialPairCorrection_pointwise A c
  let J : ℝ := K * (2^k * B)
  have hJ : 0 ≤ J := by positivity
  refine ⟨J,hJ,?_⟩
  intro x hx Q hQ hE a b i j m
  let γ := extendedCorrectionProfile β k X
  let t := c.G * invariantMass (m • Q)^2 / c.hbar
  have hmf : 0 < m := Real.exp_pos _
  have ht := activeScale_dilated_mem c hx Q hQ hE
  have ht₀ : t ∈ Ioo 0 (Real.exp X) := ht.1
  have hγ : |γ t| ≤ 2^k * B := by
    dsimp only [γ, extendedCorrectionProfile]
    rw [indicator_of_mem ht₀, ← Real.norm_eq_abs]
    exact norm_trialCorrectionLogProfile_le β k hβ hB ht₀
  rw [← ofReal_norm, ← boostedRestPair_smul hmf Q hQ, ← boostedRestPair_smul hmf Q hQ]
  apply ENNReal.ofReal_le_ofReal
  refine (hPoint γ (m • Q) (future_smul hQ hmf) a b i j).trans ?_
  calc
    K * (t * |γ t|) ≤ K * (Real.exp x * (2^k * B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul ht.2 hγ (abs_nonneg _) (Real.exp_pos _).le) hK
    _ = J * Real.exp x := by dsimp only [J]; ring

private theorem adjustedAngularRows_of_bound (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (β : ℝ → ℝ) (k : ℕ) {X x C J : ℝ}
    (hxE : Real.exp x < min 1 (A.edge/2)) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (Q : Four) (hQ : Q ∈ futureCone) (hE : Q.1 ≤ 1) (i j : Spins 2) (p : Angle)
    (hRows :
      let f (a b : Angle) := unadjustedQuarticLogJet A c k x i j
        (boostedRestPair Q a) (boostedRestPair Q b)
      let D := Real.exp x * (1+|x|)^(k+7)
      (∫⁻ b, ‖f p b‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal (C*D) ∧
      (∫⁻ b, ‖f b p‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal (C*D))
    (hg : ∀ a b : Angle, let m := Real.exp (logMassOfLogCollision c x)
      ‖trialPairCorrection A c (extendedCorrectionProfile β k X) (m • boostedRestPair Q a)
        (m • boostedRestPair Q b) i j‖ₑ ≤ ENNReal.ofReal (J * Real.exp x)) :
    let f (a b : Angle) := measuredAdjustedQuarticLogJet A c β k X x i j
      (boostedRestPair Q a) (boostedRestPair Q b)
    let D := Real.exp x * (1+|x|)^(k+7)
    let B := ENNReal.ofReal ((C+J*phaseTwo.real univ)*D)
    (∫⁻ b, ‖f p b‖ₑ ∂phaseTwo) ≤ B ∧ (∫⁻ b, ‖f b p‖ₑ ∂phaseTwo) ≤ B := by
  intro f D B
  dsimp only at hRows
  have hBaseMeas : Measurable (fun z : Shell 2 × Shell 2 =>
      measuredUnadjustedQuarticLogJet A c k x i j z.1 z.2) :=
    (measurable_measuredUnadjustedQuarticLogJet A c hCharge k i j).comp
      (measurable_const.prodMk measurable_id)
  have hBoost : Measurable (boostedRestPair Q) := measurable_boostedRestPair.of_uncurry_left
  let f₀ (a b : Angle) := measuredUnadjustedQuarticLogJet A c k x i j
    (boostedRestPair Q a) (boostedRestPair Q b)
  let g (a b : Angle) := trialPairCorrection A c (extendedCorrectionProfile β k X)
    (Real.exp (logMassOfLogCollision c x) • boostedRestPair Q a)
    (Real.exp (logMassOfLogCollision c x) • boostedRestPair Q b) i j
  have hD₀ : 0 ≤ D := by dsimp only [D]; positivity
  have hC' : 0 ≤ C*D := mul_nonneg hC hD₀
  have hD' : 0 ≤ J * Real.exp x := mul_nonneg hJ (Real.exp_nonneg _)
  have hPhase : 0 ≤ phaseTwo.real univ := ENNReal.toReal_nonneg
  have hRows₀ : (∫⁻ b, ‖f₀ p b‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal (C*D) ∧
      (∫⁻ b, ‖f₀ b p‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal (C*D) := by
    simpa only [f₀, D, measuredUnadjustedQuarticLogJet_eq A c k x hxE i j Q hQ hE] using hRows
  have hCost : C*D + (J * Real.exp x) * phaseTwo.real univ ≤ (C+J*phaseTwo.real univ)*D := by
    have h := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg x)) (n := k+7)
    have hxD : Real.exp x ≤ D := by dsimp only [D]; exact le_mul_of_one_le_right (Real.exp_nonneg _) h
    calc
      _ ≤ C*D + (J*D)*phaseTwo.real univ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxD hJ) hPhase)
      _ = _ := by ring
  have hf : Measurable (f₀ p) := by
    change Measurable ((fun z : Shell 2 × Shell 2 =>
      measuredUnadjustedQuarticLogJet A c k x i j z.1 z.2) ∘
      (fun b : Angle => (boostedRestPair Q p, boostedRestPair Q b)))
    exact hBaseMeas.comp (measurable_const.prodMk hBoost)
  have hf' : Measurable (fun b => f₀ b p) := by
    change Measurable ((fun z : Shell 2 × Shell 2 =>
      measuredUnadjustedQuarticLogJet A c k x i j z.1 z.2) ∘
      (fun b : Angle => (boostedRestPair Q b, boostedRestPair Q p)))
    exact hBaseMeas.comp (hBoost.prodMk measurable_const)
  have hg' (a b : Angle) : ‖g a b‖ₑ ≤ ENNReal.ofReal (J * Real.exp x) := hg a b
  have hLeft :=
    norm_lintegral_add_le_of_uniform_bound (f₀ p) (g p) hf hC' hD' hRows₀.1 (hg' p)
  have hRight :=
    norm_lintegral_add_le_of_uniform_bound (fun b => f₀ b p) (fun b => g b p)
      hf' hC' hD' hRows₀.2 (fun b => hg' b p)
  have hfg (a b : Angle) : f a b = f₀ a b + g a b := rfl
  simp_rw [hfg]
  constructor
  · exact hLeft.trans (ENNReal.ofReal_le_ofReal hCost)
  · exact hRight.trans (ENNReal.ofReal_le_ofReal hCost)

/-- Uniform small-scale angular control of the corrected derivative
lifts with the exact Wick multiplicity to every occupation sector. -/
theorem measuredAdjustedQuarticLogJet_spectator_bound (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (β : ℝ → ℝ) (k : ℕ) {X B : ℝ}
    (hβ : ContDiffOn ℝ k (fun y => β (Real.exp y)) (Iio X)) (hB₀ : 0 ≤ B)
    (hB : ∀ j ≤ k, ∀ x < X, ‖iteratedDeriv j (fun y => β (Real.exp y)) x‖ ≤ B) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (0 : ℝ), ∀ (x : ℝ), Real.exp x ≤ a → x < X →
      ∀ (n : ℕ) (u v : FixedTotalOccupationSum (1,0) unitOccupationTotal_future),
        let M := pairOnlyBlock (fun p q i j => measuredAdjustedQuarticLogJet A c β k X x i j p q)
        let d := Fintype.card (Fin 2 ↪ Fin (2+n))
        ‖fixedTotalLifted M (1,0) 0 0 n
            (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)‖ ≤
          (Fintype.card (Spins 2) : ℝ)^2 * ((d : ℝ)/2) *
            (C * (Real.exp x * (1+|x|)^(k+7))) * ‖u (0+n)‖ * ‖v (0+n)‖ := by
  obtain ⟨a, ha, C, hC, hRows⟩ := unadjustedQuarticLogJet_uniform_angular_rows A c hCharge k
  obtain ⟨J,hJ,hg⟩ := correctionAngularLogJet_bound A c β k hβ hB₀ hB
  let a' := min a (min 1 (A.edge/2) / 2)
  have hPhase : 0 ≤ phaseTwo.real univ := ENNReal.toReal_nonneg
  have hEdge : 0 < min 1 (A.edge/2) := lt_min one_pos (half_pos A.small.2.1)
  let C' := C + J*phaseTwo.real univ
  have hC' : 0 ≤ C' := add_nonneg hC (mul_nonneg hJ hPhase)
  refine ⟨a', ⟨lt_min ha.1 (half_pos hEdge), (min_le_left _ _).trans ha.2⟩, C', hC', ?_⟩
  intro x hx hxX n u v M d
  have hxE : Real.exp x < min 1 (A.edge/2) :=
    (hx.trans (min_le_right _ _)).trans_lt (by linarith)
  have hm (i j : Spins 2) : Measurable (fun z : Shell 2 × Shell 2 => M 2 2 z.1 z.2 i j) := by
    simpa only [M, pairOnlyBlock_two_two] using
      measurable_measuredAdjustedQuarticLogJet A c hCharge β k hβ x i j
  let price := C' * (Real.exp x * (1+|x|)^(k+7))
  have hp₀ : 0 ≤ price := mul_nonneg hC' (mul_nonneg (Real.exp_nonneg _) (by positivity))
  refine fixedTotalLifted_quartic_bound_of_schur M (E := 1) (C := price)
    hp₀ hm (fun i j Q hE => ?_) unitOccupationTotal_future le_rfl n u v
  refine angular_rows_to_occupation_rows (Q := Q) (hm i j).enorm (ENNReal.ofReal price) ?_
  intro hQ p
  have h := adjustedAngularRows_of_bound A c hCharge β k (X := X) hxE hC hJ Q hQ hE i j p
    (hRows Q hQ hE x (hx.trans (min_le_left _ _)) i j p)
    (fun a b => hg x hxX Q hQ hE a b i j)
  simpa only [M, pairOnlyBlock_two_two, price, C'] using h

end QG.Scalar.Scattering
