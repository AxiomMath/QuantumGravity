import QG.Scalar.Scattering.Collision.Generators.QuarticLogJetOccupationRows
import QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticRestSchurLift
import QG.Scalar.Scattering.Collision.Occupation.PairEnergyCountBound

/-! The measurable low-scale quartic derivative and its spectator bound. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private dilatedPairKernel from QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticChargeLogJet
open private abs_pairCos_le_one from QG.Scalar.Scattering.PhaseSpace.PairMeasurable
open private dilatedPairKernel_scalar_local scalar_angle_mem
  from QG.Scalar.Scattering.Collision.Angular.ScalarPairChargeLogJet
open private angular_rows_to_occupation_rows from QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticActiveCut
open private invariantMass_le_lab_energy from QG.Scalar.Scattering.Collision.Occupation.PairEnergySmallSchur

private theorem measurable_iteratedDeriv_on_time_sections {Y : Type*} [MeasurableSpace Y]
    (F : ℝ → Y → ℂ) (D : Set (ℝ × Y)) (hD : MeasurableSet D)
    (hTime : ∀ z ∈ D, ∀ᶠ t in 𝓝 z.1, (t,z.2) ∈ D)
    (hF : Measurable (fun z : ℝ × Y => F z.1 z.2))
    (hSmooth : ∀ (n : ℕ) (z : ℝ × Y), z ∈ D → ContDiffAt ℝ n (fun y => F y z.2) z.1)
    (k : ℕ) :
    Measurable (D.indicator (fun z : ℝ × Y => iteratedDeriv k (fun y => F y z.2) z.1)) := by
  classical
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hF.indicator hD
  | succ k ih =>
    let G := D.indicator (fun z : ℝ × Y => iteratedDeriv k (fun y => F y z.2) z.1)
    have hG : Measurable G := ih
    refine measurable_of_tendsto_metrizable' (𝓝[>] (0 : ℝ))
      (f := fun h => D.indicator (fun z => h⁻¹ • (G (z.1+h,z.2) - G z))) ?_ ?_
    · intro h
      have hm : Measurable (fun z : ℝ × Y => (z.1+h,z.2)) :=
        (measurable_fst.add_const h).prodMk measurable_snd
      have hh : Measurable (fun _ : ℝ × Y => h⁻¹) := measurable_const
      have hdiff : Measurable (fun z : ℝ × Y => G (z.1+h,z.2) - G z) :=
        (hG.comp hm).sub hG
      exact (hh.smul hdiff).indicator hD
    · rw [tendsto_pi_nhds]
      intro z
      by_cases hz : z ∈ D
      · simp only [indicator_of_mem hz, iteratedDeriv_succ]
        have hD' : DifferentiableAt ℝ (iteratedDeriv k (fun y => F y z.2)) z.1 := by
          exact ((hSmooth (k+1) z hz).differentiableAt_iteratedFDeriv
            (Nat.cast_lt.mpr k.lt_succ_self)).continuousMultilinear_apply_const (fun _ => 1)
        have he : (fun y => G (y,z.2)) =ᶠ[𝓝 z.1] iteratedDeriv k (fun y => F y z.2) := by
          filter_upwards [hTime z hz] with y hy
          exact indicator_of_mem hy _
        exact (hD'.hasDerivAt.congr_of_eventuallyEq he).tendsto_slope_zero_right
      · simpa only [indicator_of_notMem hz] using
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0))

private def quarticJetDomain (A : CollisionData) : Set (ℝ × (Shell 2 × Shell 2)) :=
  {z | Real.exp z.1 < min 1 (A.edge/2) ∧ total z.2.1 ∈ futureCone ∧
    total z.2.1 = total z.2.2 ∧ (total z.2.1).1 ≤ 1}

private theorem measurableSet_quarticJetDomain (A : CollisionData) :
    MeasurableSet (quarticJetDomain A) := by
  have hp : Measurable (fun z : ℝ × (Shell 2 × Shell 2) => total z.2.1) := by
    unfold total nullVec
    fun_prop
  have hq : Measurable (fun z : ℝ × (Shell 2 × Shell 2) => total z.2.2) := by
    unfold total nullVec
    fun_prop
  exact (measurableSet_lt (Real.continuous_exp.measurable.comp measurable_fst) measurable_const).inter
    ((measurableSet_lt hp.snd.norm hp.fst).inter
      ((measurableSet_eq_fun hp hq).inter (measurableSet_le hp.fst measurable_const)))

private theorem quarticJetDomain_time (A : CollisionData) (z : ℝ × (Shell 2 × Shell 2))
    (hz : z ∈ quarticJetDomain A) : ∀ᶠ y in 𝓝 z.1, (y,z.2) ∈ quarticJetDomain A := by
  filter_upwards [Real.continuous_exp.continuousAt.eventually_lt continuousAt_const hz.1] with y hy
  exact ⟨hy, hz.2⟩

private theorem contDiffAt_dilatedPairKernel_on_domain (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (n : ℕ) (i j : Spins 2)
    (x : ℝ) (p q : Shell 2) (h : (x,(p,q)) ∈ quarticJetDomain A) :
    ContDiffAt ℝ n (dilatedPairKernel A c p q i j) x := by
  obtain ⟨hx, hp, hc, hE⟩ := h
  by_cases hs : allScalar i ∧ allScalar j
  · obtain ⟨v,hv⟩ := pair_has_restAngle p hp
    obtain ⟨w,hw⟩ := pair_has_restAngle q (hc ▸ hp)
    let P := total p
    have hq : q = boostedRestPair P w := hw.trans (congrArg (fun R => boostedRestPair R w) hc.symm)
    have hpm : 0 < invariantMass P := invariantMass_pos_of_future P hp
    have hpm₁ : invariantMass P ≤ 1 := (invariantMass_le_lab_energy hp).trans hE
    let b := Real.log (invariantMass P^2)
    have hb : b ≤ 0 :=
      Real.log_nonpos (sq_nonneg _) (by simpa using pow_le_pow_left₀ hpm.le hpm₁ 2)
    have ht : Real.exp (x+b) < min 1 (A.edge/2) :=
      (Real.exp_le_exp.mpr (add_le_of_nonpos_right hb)).trans_lt hx
    have hE' := ht.trans_le (min_le_right _ _)
    have h₁ := ht.le.trans (min_le_left _ _)
    have hlocal := dilatedPairKernel_scalar_local A c P hp v w i j hs.1 hs.2 x hE'
    let r := (1 - ⟪v.val, w.val⟫_ℝ) / 2
    let f (y : ℝ) := scalarEdgePairValue A (Real.exp y) r
    have hF : ContDiffAt ℝ n f (b+x) := by
      rw [add_comm b x]
      exact contDiffAt_scalarEdgePairValue_exp A n (scalar_angle_mem v w) hE' h₁
    have hlinear : ContDiffAt ℝ n (fun y : ℝ => b+y) x :=
      (contDiff_const.add contDiff_id).contDiffAt
    have hf : ContDiffAt ℝ n (fun y => f (b+y)) x := hF.comp x hlinear
    have hfC : ContDiffAt ℝ n (fun y => (f (b+y) : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x hf
    rw [show p = boostedRestPair P v from hv, hq]
    exact hfC.congr_of_eventuallyEq hlocal
  · exact (contDiff_dilatedPairKernel_nonscalar A c hCharge n p q hp hc i j hs
      (abs_pairCos_le_one p q i j)).contDiffAt

/-- A measurable representative of the unadjusted derivative on timelike
active pairs of energy at most one and at strictly small full scale. -/
def measuredUnadjustedQuarticLogJet (A : CollisionData) (c : Constants) (k : ℕ) (x : ℝ)
    (i j : Spins 2) (p q : Shell 2) : ℂ :=
  (quarticJetDomain A).indicator (fun z =>
    unadjustedQuarticLogJet A c k z.1 i j z.2.1 z.2.2) (x,(p,q))

private theorem measurable_dilatedPairKernel (A : CollisionData) (c : Constants) (i j : Spins 2) :
    Measurable (fun z : ℝ × (Shell 2 × Shell 2) => dilatedPairKernel A c z.2.1 z.2.2 i j z.1) := by
  let f (z : ℝ × (Shell 2 × Shell 2)) := Real.exp (logMassOfLogCollision c z.1)
  have hf : Measurable f :=
    Real.continuous_exp.measurable.comp
      ((measurable_fst.div_const 2).sub_const (Real.log (c.G/c.hbar)/2))
  have hp : Measurable (fun z : ℝ × (Shell 2 × Shell 2) => f z • z.2.1) :=
    hf.smul (measurable_fst.comp measurable_snd)
  have hq : Measurable (fun z : ℝ × (Shell 2 × Shell 2) => f z • z.2.2) :=
    hf.smul (measurable_snd.comp measurable_snd)
  change Measurable ((fun z : Shell 2 × Shell 2 => pairKernel A c false z.1 z.2 i j) ∘
    fun z : ℝ × (Shell 2 × Shell 2) => (f z • z.2.1, f z • z.2.2))
  exact (measurable_pairKernel A c false i j).comp (hp.prodMk hq)

theorem measurable_measuredUnadjustedQuarticLogJet (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (k : ℕ) (i j : Spins 2) :
    Measurable (fun z : ℝ × (Shell 2 × Shell 2) =>
      measuredUnadjustedQuarticLogJet A c k z.1 i j z.2.1 z.2.2) := by
  let F (y : ℝ) (z : Shell 2 × Shell 2) := dilatedPairKernel A c z.1 z.2 i j y
  change Measurable ((quarticJetDomain A).indicator (fun z : ℝ × (Shell 2 × Shell 2) =>
    iteratedDeriv k (fun y => F y z.2) z.1))
  exact measurable_iteratedDeriv_on_time_sections F (quarticJetDomain A)
    (measurableSet_quarticJetDomain A) (quarticJetDomain_time A) (measurable_dilatedPairKernel A c i j)
    (fun n z h => contDiffAt_dilatedPairKernel_on_domain A c hCharge n i j z.1 z.2.1 z.2.2 h) k

/-- The representative agrees with the original logarithmic derivative at
all pairs on the prescribed angular fibre when full scale is small. -/
theorem measuredUnadjustedQuarticLogJet_eq (A : CollisionData) (c : Constants) (k : ℕ)
    (x : ℝ) (hx : Real.exp x < min 1 (A.edge/2)) (i j : Spins 2)
    (Q : Four) (hQ : Q ∈ futureCone) (hE : Q.1 ≤ 1) (p q : Angle) :
    measuredUnadjustedQuarticLogJet A c k x i j (boostedRestPair Q p) (boostedRestPair Q q) =
      unadjustedQuarticLogJet A c k x i j (boostedRestPair Q p) (boostedRestPair Q q) := by
  apply indicator_of_mem
  change Real.exp x < min 1 (A.edge/2) ∧ _
  simp only [total_boostedRestPair Q hQ, hQ, hE, hx, and_self]

/-- The absolute angular rows of the literal derivative bound the full-spin
quartic form on every unit-rest spectator count, with its Wick multiplicity. -/
theorem measuredUnadjustedQuarticLogJet_spectator_bound
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A) (k : ℕ) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (0 : ℝ), ∀ (x : ℝ), Real.exp x ≤ a → ∀ (n : ℕ)
      (u v : FixedTotalOccupationSum (1,0) unitOccupationTotal_future),
      let M := pairOnlyBlock (fun p q i j => measuredUnadjustedQuarticLogJet A c k x i j p q)
      let d := Fintype.card (Fin 2 ↪ Fin (2+n))
      ‖fixedTotalLifted M (1,0) 0 0 n
          (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)‖ ≤
        (Fintype.card (Spins 2) : ℝ)^2 * ((d : ℝ)/2) *
          (C * (Real.exp x * (1+|x|)^(k+7))) * ‖u (0+n)‖ * ‖v (0+n)‖ := by
  obtain ⟨a, ha, C, hC, hRows⟩ := unadjustedQuarticLogJet_uniform_angular_rows A c hCharge k
  let b := min a (min 1 (A.edge/2) / 2)
  refine ⟨b, ⟨lt_min ha.1 (half_pos (lt_min one_pos (half_pos A.small.2.1))),
    (min_le_left _ _).trans ha.2⟩, C, hC, ?_⟩
  intro x hx n u v M d
  have hEdge : 0 < min 1 (A.edge/2) := lt_min one_pos (half_pos A.small.2.1)
  have hxE : Real.exp x < min 1 (A.edge/2) :=
    (hx.trans (min_le_right _ _)).trans_lt (by linarith)
  have hm (i j : Spins 2) : Measurable (fun z : Shell 2 × Shell 2 => M 2 2 z.1 z.2 i j) := by
    dsimp only [M]
    rw [pairOnlyBlock_two_two]
    change Measurable ((fun z : ℝ × (Shell 2 × Shell 2) =>
      measuredUnadjustedQuarticLogJet A c k z.1 i j z.2.1 z.2.2) ∘ fun z => (x,z))
    exact (measurable_measuredUnadjustedQuarticLogJet A c hCharge k i j).comp
      (measurable_const.prodMk measurable_id)
  refine fixedTotalLifted_quartic_bound_of_schur M (E := 1)
    (by positivity) hm (fun i j Q hE => ?_) unitOccupationTotal_future le_rfl n u v
  exact angular_rows_to_occupation_rows (hm i j).enorm _ (fun hQ p => by
    have h := hRows Q hQ hE x (hx.trans (min_le_left _ _)) i j p
    simpa only [M, pairOnlyBlock_two_two,
      measuredUnadjustedQuarticLogJet_eq A c k x hxE i j Q hQ hE] using h)

end QG.Scalar.Scattering
