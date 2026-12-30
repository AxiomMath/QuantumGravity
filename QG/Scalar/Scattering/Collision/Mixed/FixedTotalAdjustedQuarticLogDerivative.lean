import QG.Scalar.Scattering.Collision.Mixed.FixedTotalAdjustedQuarticIntegralSupport
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalQuarticJetZero
import QG.Scalar.Scattering.Collision.Mixed.IntegratedLogDerivative

/-! Log-mass differentiation on the original fixed-total quartic spectator
measure, followed by the physical rest transport at order zero. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private dilatedPairKernel from QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticChargeLogJet
open private quarticJetDomain contDiffAt_dilatedPairKernel_on_domain
  from QG.Scalar.Scattering.Collision.Generators.QuarticLogJetMeasurable
open private invariantMass_le_lab_energy from QG.Scalar.Scattering.Collision.Occupation.PairEnergySmallSchur
open private spectatorActiveShell_energy_le from QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticLargeCut
open private finite_phaseTwo from QG.Scalar.Scattering.Radial.OccupationRestMeasure

local notation "Fibre" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "μ" n => fixedTotalSpectatorMeasure 0 0 n (1,0)

private theorem hasDerivAt_measuredAdjustedQuarticLogJet (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (β : ℝ → ℝ) (k : ℕ) {X x : ℝ}
    (hβ : ContDiffOn ℝ (k+1 : ℕ) (fun y => β (Real.exp y)) (Iio X))
    (hx : x < X) (hxE : Real.exp x < min 1 (A.edge/2))
    (i j : Spins 2) (Q : Four) (hQ : Q ∈ futureCone) (hE : Q.1 ≤ 1) (s t : Angle) :
    let p := boostedRestPair Q s
    let q := boostedRestPair Q t
    HasDerivAt (fun y => measuredAdjustedQuarticLogJet A c β k X y i j p q)
      (measuredAdjustedQuarticLogJet A c β (k+1) X x i j p q) x := by
  intro p q
  have hp : total p = Q := total_boostedRestPair Q hQ s
  have hq : total q = Q := total_boostedRestPair Q hQ t
  have hpF : total p ∈ futureCone := hp ▸ hQ
  have he : total p = total q := hp.trans hq.symm
  have hd : (x,(p,q)) ∈ quarticJetDomain A := ⟨hxE,hpF,he,hp ▸ hE⟩
  have hBase := contDiffAt_dilatedPairKernel_on_domain A c hCharge (k+1) i j x p q hd
  let M (y : ℝ) := Real.exp (logMassOfLogCollision c y)
  let f (y : ℝ) := trialPrescribedBlock A c β 2 2 (M y • p) (M y • q) i j
  let g (y : ℝ) := trialPairCorrection A c β (M y • p) (M y • q) i j
  let v := Real.log (invariantMass (total p)^2)
  have hm : 0 < invariantMass Q := invariantMass_pos_of_future _ hQ
  have hm₁ : invariantMass Q ≤ 1 := (invariantMass_le_lab_energy hQ).trans hE
  have hv : v ≤ 0 := by
    dsimp only [v]
    rw [hp]
    exact Real.log_nonpos (sq_nonneg _) (pow_le_one₀ hm.le hm₁)
  have hβ' := hβ.contDiffAt (isOpen_Iio.mem_nhds ((add_le_of_nonpos_right hv).trans_lt hx))
  have hg : ContDiffAt ℝ (k+1 : ℕ) g x := by
    let F (y : ℝ) := Real.exp y * β (Real.exp y)
    have hF : ContDiffAt ℝ (k+1 : ℕ) F (x+v) := Real.contDiff_exp.contDiffAt.mul hβ'
    have hShift : ContDiffAt ℝ (k+1 : ℕ) (fun y => F (y+v)) x :=
      hF.comp x (contDiffAt_id.add contDiffAt_const)
    have hReal : ContDiffAt ℝ (k+1 : ℕ) (fun y => (F (y+v) : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x hShift
    simp_rw [g, M, trialPairCorrection_logMass_dilation A c β p q hpF he i j]
    by_cases h : mixedPair i ∧ mixedPair j
    · simp only [ite_eq_left h]
      exact contDiffAt_const.mul hReal
    · simp only [ite_eq_right h]
      exact contDiffAt_const
  have hf : ContDiffAt ℝ (k+1 : ℕ) f x := hBase.add hg
  have hdiff : DifferentiableAt ℝ (iteratedDeriv k f) x := by
    apply differentiableWithinAt_univ.mp
    rw [← iteratedDerivWithin_univ]
    apply (hf.contDiffWithinAt (s := univ)).differentiableWithinAt_iteratedDerivWithin
    · exact_mod_cast Nat.lt_succ_self k
    · rw [insert_eq_of_mem (mem_univ x)]
      exact uniqueDiffOn_univ
  have hDeriv : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f x) x := by
    rw [iteratedDeriv_succ]
    exact hdiff.hasDerivAt
  rw [measuredAdjustedQuarticLogJet_eq A c hCharge β (k+1) hβ hx hxE i j Q hQ hE s t]
  apply hDeriv.congr_of_eventuallyEq
  have hk : ContDiffOn ℝ k (fun y => β (Real.exp y)) (Iio X) :=
    hβ.of_le (by exact_mod_cast Nat.le_succ k)
  filter_upwards [isOpen_Iio.mem_nhds hx, Real.continuous_exp.continuousAt.eventually_lt
    continuousAt_const hxE] with y hy hyE
  exact measuredAdjustedQuarticLogJet_eq A c hCharge β k hk hy hyE i j Q hQ hE s t

set_option maxHeartbeats 550000 in
private theorem ae_hasDerivAt_fixedTotalAdjustedQuarticJetEntry
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A)
    (β : ℝ → ℝ) (k : ℕ) {X : ℝ}
    (hβ : ContDiffOn ℝ (k+1 : ℕ) (fun y => β (Real.exp y)) (Iio X))
    (n : ℕ) (u v : Fibre) (i j : Spins 2) :
    ∀ᵐ z ∂μ n, ∀ x < X, Real.exp x < min 1 (A.edge/2) →
      HasDerivAt (fun y => fixedTotalAdjustedQuarticJetEntry A c β k X y n u v i j z)
        (fixedTotalAdjustedQuarticJetEntry A c β (k+1) X x n u v i j z) x := by
  filter_upwards [ae_fixedTotalSpectatorMeasure_active_future 0 0 n (1,0),
    ae_fixedTotalSpectatorMeasure_active_total 0 0 n (1,0),
    ae_fixedTotalSpectatorMeasure_total 0 0 n (1,0)] with z hp he hz
  let p := spectatorActiveShell 0 n z.1
  let q := spectatorActiveShell 0 n z.2
  let Q := total p
  have hpE : Q.1 ≤ 1 := (spectatorActiveShell_energy_le 0 n z.1).trans_eq (congrArg Prod.fst hz.1)
  obtain ⟨s,hs⟩ := pair_has_restAngle p hp
  obtain ⟨t,ht⟩ := pair_has_restAngle q (he ▸ hp)
  have heP : p = boostedRestPair Q s := hs
  have heQ : q = boostedRestPair Q t := ht.trans (congrArg (fun T => boostedRestPair T t) he.symm)
  intro x hx hxE
  have hK : HasDerivAt (fun y => measuredAdjustedQuarticLogJet A c β k X y i j p q)
      (measuredAdjustedQuarticLogJet A c β (k+1) X x i j p q) x := by
    rw [heP, heQ]
    exact hasDerivAt_measuredAdjustedQuarticLogJet A c hCharge β k hβ hx hxE i j Q hp hpE s t
  simp only [fixedTotalAdjustedQuarticJetEntry, fixedTotalEntry]
  exact HasDerivAt.fun_sum fun l _ => (hK.const_mul _).mul_const _

private instance finite_quartic_restSpectatorMeasure (n : ℕ) : IsFiniteMeasure (μ n) := by
  rw [fixedTotalSpectatorMeasure_quartic_eq]
  unfold pairSpectatorFibreMeasure
  let : IsFiniteMeasure (occupationFibreMeasure (0+n) (1,0)) := finite_occupationRestMeasure (0+n)
  let : IsFiniteMeasure phaseTwo := finite_phaseTwo
  infer_instance

/-- The same two next orders that control the local integral majorant
give the derivative of the full spin-summed Wick pairing for every
spectator count. The small-mass threshold is independent of the count. -/
theorem exists_hasDerivAt_fixedTotalAdjustedQuarticLiftLogJet
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A)
    (β : ℝ → ℝ) (k : ℕ) {X B : ℝ}
    (hβ : ContDiffOn ℝ (k+2 : ℕ) (fun y => β (Real.exp y)) (Iio X)) (hB₀ : 0 ≤ B)
    (hB : ∀ j ≤ k+2, ∀ x < X, ‖iteratedDeriv j (fun y => β (Real.exp y)) x‖ ≤ B) :
    ∃ a ∈ Ioc (0 : ℝ) 1, a ≤ min 1 (A.edge/2) ∧
      ∀ x : ℝ, Real.exp x < a → x < X → ∀ n (u v : Fibre),
        let L (j : ℕ) (y : ℝ) := fixedTotalLifted
          (pairOnlyBlock (fun p q i l => measuredAdjustedQuarticLogJet A c β j X y i l p q))
          (1,0) 0 0 n (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)
        HasDerivAt (L k) (L (k+1) x) x := by
  have hk : k ≤ k+2 := by omega
  have hk' : k+1 ≤ k+2 := by omega
  have hβ₀ : ContDiffOn ℝ k (fun y => β (Real.exp y)) (Iio X) :=
    hβ.of_le (by exact_mod_cast hk)
  have hβ₁ : ContDiffOn ℝ (k+1 : ℕ) (fun y => β (Real.exp y)) (Iio X) :=
    hβ.of_le (by exact_mod_cast hk')
  obtain ⟨a₀, ha₀, _, _, h₀⟩ := exists_fixedTotalAdjustedQuarticJetEntry_integrable
    A c hCharge β k hβ₀ hB₀ (fun j hj => hB j (hj.trans hk))
  obtain ⟨a₁, ha₁, _, _, h₁⟩ := exists_fixedTotalAdjustedQuarticJetEntry_integrable
    A c hCharge β (k+1) hβ₁ hB₀ (fun j hj => hB j (hj.trans hk'))
  obtain ⟨a₂, ha₂, C₂, _, h₂⟩ := exists_fixedTotalAdjustedQuarticJetEntry_integrable
    A c hCharge β (k+2) hβ hB₀ hB
  let b := min (min a₀ a₁) (min a₂ (min 1 (A.edge/2)))
  have hb₀ : b ≤ a₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hb₁ : b ≤ a₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hb₂ : b ≤ a₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hbE : b ≤ min 1 (A.edge/2) := (min_le_right _ _).trans (min_le_right _ _)
  have hb : 0 < b := lt_min (lt_min ha₀.1 ha₁.1)
    (lt_min ha₂.1 (lt_min one_pos (half_pos A.small.2.1)))
  refine ⟨b, ⟨hb, hb₀.trans ha₀.2⟩, hbE, ?_⟩
  intro x hx hxX n u v L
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
    · exact (h₀ x (hx.le.trans hb₀) hxX n u v i j).1
    · exact (h₁ x (hx.le.trans hb₁) hxX n u v i j).1
    · exact measurable_fixedTotalAdjustedQuarticJetEntry A c hCharge β (k+2) hβ n u v i j
    · intro y hy
      have hy' := hSub hy
      obtain ⟨hi, hbnd⟩ := h₂ y (hy'.2.le.trans hb₂) hy'.1 n u v i j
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

/-- First derivative of the physical quartic, with the logarithmic mass
coordinate and the same unitary transport as in the encoded generator. -/
theorem exists_hasDerivAt_fixedTotalPhysicalQuartic
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A)
    (β : ℝ → ℝ) (hmβ : Measurable β) {X B : ℝ}
    (hβ : ContDiffOn ℝ 2 (fun y => β (Real.exp y)) (Iio X)) (hB₀ : 0 ≤ B)
    (hB : ∀ j ≤ 2, ∀ x < X, ‖iteratedDeriv j (fun y => β (Real.exp y)) x‖ ≤ B) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∀ x : ℝ, Real.exp x < a → x < X → ∀ n (u v : Fibre),
      let P (y : ℝ) : Four := (Real.exp (logMassOfLogCollision c y),0)
      let hP (y : ℝ) : P y ∈ futureCone := by
        simpa [P, futureCone] using Real.exp_pos (logMassOfLogCollision c y)
      let U (y : ℝ) := fixedTotalOccupationSumUnitary (P y) (hP y)
      let U₀ := fixedTotalOccupationSumUnitary (1,0) unitOccupationTotal_future
      let J := pairOnlyBlock (fun p q i j => measuredAdjustedQuarticLogJet A c β 1 X x i j p q)
      HasDerivAt
        (fun y => fixedTotalLifted (trialPrescribedBlock A c β) (P y) 0 0 n
          (fixedTotalOccupationSumWave (U y u)) (fixedTotalOccupationSumWave (U y v)))
        (fixedTotalLifted J (1,0) 0 0 n
          (fixedTotalOccupationSumWave (U₀ u)) (fixedTotalOccupationSumWave (U₀ v))) x := by
  obtain ⟨a, ha, haE, h⟩ := exists_hasDerivAt_fixedTotalAdjustedQuarticLiftLogJet
    A c hCharge β 0 (X := X) hβ hB₀ hB
  refine ⟨a, ha, ?_⟩
  intro x hx hxX n u v P hP U U₀ J
  apply (h x hx hxX n (U₀ u) (U₀ v)).congr_of_eventuallyEq
  have hβ₀ : ContDiffOn ℝ 0 (fun y => β (Real.exp y)) (Iio X) := hβ.of_le (by norm_num)
  filter_upwards [isOpen_Iio.mem_nhds hxX, Real.continuous_exp.continuousAt.eventually_lt
      continuousAt_const hx] with y hyX hy
  exact fixedTotalLifted_quartic_rest_eq_measuredJet_zero A c β hmβ hCharge hβ₀ hyX
    (hy.trans_le haE) n u v (hP y)

end QG.Scalar.Scattering
