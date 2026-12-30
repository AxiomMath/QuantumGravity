import QG.Scalar.Scattering.Collision.Angular.ScalarPairLogSchur
import QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticChargeLogJet

/-! All-scalar logarithmic dilation on the original two-body phase measure. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private future_smul from QG.Scalar.Scattering.Trees.Vertices.FourScalarHardBound
open private dilatedPairKernel from QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticChargeLogJet
open private scalarPair_rest_angle scalarChargePairEntry_eq_zero_of_small_scale
  from QG.Scalar.Scattering.Collision.Angular.ScalarPairFibreSchur

private theorem dilatedPairKernel_scalar_local (A : CollisionData) (c : Constants)
    (P : Four) (hP : P ∈ futureCone) (u v : Angle) (i j : Spins 2)
    (hi : allScalar i) (hj : allScalar j) (x : ℝ)
    (hx : Real.exp (x + Real.log (invariantMass P ^ 2)) < A.edge / 2) :
    let a := Real.log (invariantMass P ^ 2)
    let r := (1 - ⟪u.val, v.val⟫_ℝ) / 2
    dilatedPairKernel A c (boostedRestPair P u) (boostedRestPair P v) i j =ᶠ[𝓝 x]
      fun y => (scalarEdgePairValue A (Real.exp (a + y)) r : ℂ) := by
  intro a r
  have hcont : Continuous (fun y : ℝ => Real.exp (y + a)) :=
    Real.continuous_exp.comp (continuous_id.add continuous_const)
  filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const hx] with y hy
  let m := Real.exp (logMassOfLogCollision c y)
  have hm : 0 < m := Real.exp_pos _
  have ha : 0 < invariantMass P ^ 2 := sq_pos_of_pos (invariantMass_pos_of_future P hP)
  have hscale : c.G * invariantMass (m • P) ^ 2 / c.hbar = Real.exp (y + a) := by
    rw [invariantMass_smul m hm.le, mul_pow, Real.exp_add, Real.exp_log ha,
      ← logCollision_exp_logMass c y]
    change c.G * (m ^ 2 * invariantMass P ^ 2) / c.hbar =
      c.G * m ^ 2 / c.hbar * invariantMass P ^ 2
    ring
  let hQ : m • P ∈ futureCone := future_smul hP hm
  have hsmall : c.G * invariantMass (m • P) ^ 2 / c.hbar ≤ A.edge / 2 := by
    rw [hscale]
    exact hy.le
  change pairKernel A c false (m • boostedRestPair P u) (m • boostedRestPair P v) i j = _
  rw [← boostedRestPair_smul hm P hP, ← boostedRestPair_smul hm P hP,
    pairKernel_split_scalarCharge A c false _ _ i j hi hj,
    total_boostedRestPair (m • P) hQ u, scalarPair_rest_angle hQ u v i j hi hj,
    scalarChargePairEntry_eq_zero_of_small_scale A c hQ u v i j hi hj hsmall, add_zero]
  change (scalarEdgePairValue A (c.G * invariantMass (m • P) ^ 2 / c.hbar) r : ℂ) = _
  rw [hscale, add_comm y a]

private theorem scalar_angle_mem (u v : Angle) : (1 - ⟪u.val, v.val⟫_ℝ) / 2 ∈ Icc (0 : ℝ) 1 := by
  have h := abs_le.mp (angle_fraction u v).1
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- The two angular rows and columns of every logarithmic derivative of the
literal all-scalar pair entry obey a common bound on the two-body phase measure. -/
theorem exists_dilatedPairKernel_scalar_logJet_schur
    (A : CollisionData) (c : Constants) (k : ℕ) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (0 : ℝ), ∀ (P : Four) (_hP : P ∈ futureCone)
      (i j : Spins 2) (_hi : allScalar i) (_hj : allScalar j) (x : ℝ),
      let z := x + Real.log (invariantMass P ^ 2)
      let t := Real.exp z
      t ≤ a → ∀ p : Angle,
      let J (v w : Angle) := iteratedDeriv k (dilatedPairKernel A c (boostedRestPair P v)
        (boostedRestPair P w) i j) x
      let Cₜ := C * (t * (1+|z|)^(k+5)) * (1+(Real.log (2/t))^2)
      (∫⁻ q, ‖J p q‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal Cₜ ∧
      (∫⁻ q, ‖J q p‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal Cₜ := by
  obtain ⟨C, hC, hedge⟩ := exists_iteratedDeriv_scalarEdgePairValue_exp_le A k
  let a := min 1 (A.edge/4)
  let L := |Real.log fractionPower + chiConstant A.χ|
  let K := 1 + 288*(2+L)
  let M := phaseTwo.real univ
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  refine ⟨a, ⟨lt_min one_pos (div_pos A.small.2.1 (by norm_num)), min_le_left _ _⟩,
    C*M*K, by positivity, ?_⟩
  intro P hP i j hi hj x z t ht p J Cₜ
  let η := edgeFloor A t
  let B := t * (1+|z|)^(k+5)
  have hB : 0 ≤ B := by unfold B t; positivity
  have hη : 0 < η := edgeFloor_pos A t
  have hη₁ : η ≤ 1 := min_le_left _ _
  have ht₁ : t ≤ 1 := ht.trans (min_le_left _ _)
  have htE : t < A.edge / 2 :=
    (ht.trans (min_le_right _ _)).trans_lt (by linarith [A.small.2.1])
  have hpoint (v w : Angle) : ‖J v w‖ ≤ (C * B) * truncatedPole v η w := by
    let b := Real.log (invariantMass P ^ 2)
    let r := (1 - ⟪v.val, w.val⟫_ℝ) / 2
    let f (y : ℝ) := scalarEdgePairValue A (Real.exp y) r
    have hs := contDiffAt_scalarEdgePairValue_exp A k (scalar_angle_mem v w) htE ht₁
    have hs' : ContDiffAt ℝ k f (b+x) := by
      simpa only [f, add_comm b x] using hs
    have hlinear : ContDiffAt ℝ k (fun y : ℝ => b+y) x :=
      (contDiff_const.add contDiff_id).contDiffAt
    have hshift : ContDiffAt ℝ k (fun y => f (b+y)) x := hs'.comp x hlinear
    have hlocal := dilatedPairKernel_scalar_local A c P hP v w i j hi hj x htE
    have hderiv :
        iteratedDeriv k (fun y => (f (b+y) : ℂ)) x =
          ((iteratedDeriv k f z : ℝ) : ℂ) := by
      have h := Complex.ofRealCLM.iteratedFDeriv_comp_left hshift (i := k) le_rfl
      change (iteratedFDeriv ℝ k (Complex.ofRealCLM ∘ fun y => f (b+y)) x) (fun _ => 1) = _
      rw [h]
      change ((iteratedDeriv k (fun y => f (b+y)) x : ℝ) : ℂ) = _
      rw [iteratedDeriv_comp_const_add]
      exact congrArg (fun y : ℝ => Complex.ofReal (iteratedDeriv k f y)) (add_comm b x)
    change ‖iteratedDeriv k (dilatedPairKernel A c (boostedRestPair P v)
      (boostedRestPair P w) i j) x‖ ≤ _
    rw [hlocal.iteratedDeriv_eq k, hderiv, Complex.norm_real, Real.norm_eq_abs]
    have h := hedge r (scalar_angle_mem v w) z htE ht₁
    simpa [f, η, B, truncatedPole, pairFraction, r, apply_ite ((C*B) * ·)] using h
  have hlog : 1 + 288 * Real.log η⁻¹ ≤ K * (1+(Real.log (2/t))^2) := by
    have hL : 0 ≤ L := abs_nonneg _
    have he := edgeFloor_log_le A t
    change Real.log η⁻¹ ≤ 2 * Real.log (2/t)^2 + L at he
    dsimp only [K]
    nlinarith [mul_nonneg hL (sq_nonneg (Real.log (2/t)))]
  have hdom : (∫⁻ q, ENNReal.ofReal ((C*B)*truncatedPole p η q) ∂phaseTwo) ≤ ENNReal.ofReal Cₜ := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrable_truncatedPole p hη).const_mul (C*B))
      (Eventually.of_forall fun q => mul_nonneg (mul_nonneg hC hB) (truncatedPole_nonneg p hη q))]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_const_mul]
    calc
      _ ≤ (C*B) * (M * (1+288*Real.log η⁻¹)) :=
        mul_le_mul_of_nonneg_left (integral_truncatedPole_le p hη hη₁) (mul_nonneg hC hB)
      _ ≤ (C*B) * (M * (K * (1+(Real.log (2/t))^2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hM) (mul_nonneg hC hB)
      _ = _ := by dsimp only [Cₜ,B]; ring
  constructor
  · refine (lintegral_mono fun q => ?_).trans hdom
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hpoint p q)
  · refine (lintegral_mono fun q => ?_).trans hdom
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    simpa only [truncatedPole, pairFraction_comm q p] using hpoint q p

end QG.Scalar.Scattering
