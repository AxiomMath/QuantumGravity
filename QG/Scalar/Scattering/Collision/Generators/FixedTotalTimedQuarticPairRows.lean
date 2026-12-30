import QG.Scalar.Scattering.Collision.Generators.QuarticLogJetOccupationRows
import QG.Scalar.Scattering.Collision.Mixed.TrialAngularAllOrders

/-! Both angular Schur estimates on the same geometric chart at every order. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private angularAllOrdersCap angularAllOrdersCap_mem
  from QG.Scalar.Scattering.Collision.Mixed.TrialAngularAllOrders
open private exp_log_weight_shift_le logAngular_weight_le
  from QG.Scalar.Scattering.Collision.Generators.QuarticLogJetOccupationRows
open private contDiff_pairChargeMultiplier_exp from QG.Scalar.Scattering.Collision.Angular.MixedAngularSmooth
open private invariantMass_le_lab_energy from QG.Scalar.Scattering.Collision.Occupation.PairEnergySmallSchur
open private dilatedPairKernel_scalar_local scalar_angle_mem
  from QG.Scalar.Scattering.Collision.Angular.ScalarPairChargeLogJet
open private dilatedPairKernel dilatedPairKernel_nonscalar
  from QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticChargeLogJet
open private smallAngularMultiplier exists_iteratedDeriv_exp_smallAngularMultiplier_le
  smallAngularMultiplier_local smallAngularMultiplier_zero_local
  from QG.Scalar.Scattering.Collision.Angular.MixedAngularLogBounds

private theorem fixedChart_dilatedPairKernel_scalar_logJet_schur
    (A : CollisionData) (c : Constants) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (P : Four) (_hP : P ∈ futureCone)
      (i j : Spins 2) (_hi : allScalar i) (_hj : allScalar j) (x : ℝ),
      let z := x + Real.log (invariantMass P ^ 2)
      let t := Real.exp z
      t ≤ angularAllOrdersCap A → ∀ p : Angle,
      let J (v w : Angle) := iteratedDeriv k (dilatedPairKernel A c (boostedRestPair P v)
        (boostedRestPair P w) i j) x
      let Cₜ := C * (t * (1+|z|)^(k+5)) * (1+(Real.log (2/t))^2)
      (∫⁻ q, ‖J p q‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal Cₜ ∧
      (∫⁻ q, ‖J q p‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal Cₜ := by
  obtain ⟨C, hC, hedge⟩ := exists_iteratedDeriv_scalarEdgePairValue_exp_le A k
  let L := |Real.log fractionPower + chiConstant A.χ|
  let K := 1 + 288*(2+L)
  let M := phaseTwo.real univ
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  refine ⟨C*M*K, by positivity, ?_⟩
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

private theorem fixedChart_pairChargeMultiplier_exp_logJet
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ x b, Real.exp x ≤ angularAllOrdersCap A → |b| ≤ 1 →
      |iteratedDeriv k (fun y => Real.exp y * pairChargeMultiplier A (Real.exp y) b) x| ≤
        if edgeFloor A (Real.exp x) ≤ ((1-b)/2)*(1-(1-b)/2)
        then C * (Real.exp x * (1+|x|)^k) else 0 := by
  obtain ⟨C,hC,h⟩ := exists_iteratedDeriv_exp_smallAngularMultiplier_le A c hCharge k
  refine ⟨C, hC, fun x b hx hb => ?_⟩
  have hxE : Real.exp x < A.edge/2 :=
    (hx.trans (min_le_right _ _)).trans_lt (by linarith [A.small.2.1])
  let F (y : ℝ) := Real.exp y * smallAngularMultiplier A b y
  have hF : (fun y => Real.exp y * pairChargeMultiplier A (Real.exp y) b) =ᶠ[𝓝 x] F := by
    filter_upwards [smallAngularMultiplier_local A hb hxE] with y hy
    exact congrArg (Real.exp y * ·) hy
  rw [hF.iteratedDeriv_eq k]
  split_ifs with hd
  · simpa only [F,mul_assoc] using h b x hb
  · have hZ : F =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [smallAngularMultiplier_zero_local A hb hxE (hx.trans (min_le_left _ _))
        (lt_of_not_ge hd)] with y hy
      change smallAngularMultiplier A b y = 0 at hy
      simp [F,hy]
    rw [hZ.iteratedDeriv_eq k]
    simp

private theorem fixedChart_dilatedPairKernel_nonscalar_logJet_pointwise
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (P : Four) (_hP : P ∈ futureCone)
      (p q : Angle) (i j : Spins 2) (_hn : ¬ (allScalar i ∧ allScalar j)) (x : ℝ),
      let z := x + Real.log (invariantMass P ^ 2)
      Real.exp z ≤ angularAllOrdersCap A →
      ‖iteratedDeriv k (dilatedPairKernel A c (boostedRestPair P p)
        (boostedRestPair P q) i j) x‖ ≤
        C * (Real.exp z * (1+|z|)^k) * truncatedPole p (edgeFloor A (Real.exp z)) q := by
  obtain ⟨S,hS,hCap⟩ := fixedChart_pairChargeMultiplier_exp_logJet A c hCharge k
  obtain ⟨K,hK,hTree⟩ := pair_tree_boosted_pole c (canonical_fourLegTreeWard c)
  refine ⟨S*(K/2),by positivity,?_⟩
  intro P hP p q i j hn x z hz
  let b := pairCos (boostedRestPair P p) (boostedRestPair P q) i j
  let aP := invariantMass P ^ 2
  let d := pairFraction p q
  let η := edgeFloor A (Real.exp z)
  let B := Real.exp z * (1+|z|)^k
  let F (y : ℝ) := Real.exp y * pairChargeMultiplier A (Real.exp y) b
  let T := treeEntry c (boostedRestPair P p) (boostedRestPair P q) i j
  let w := c.G / c.hbar * aP
  have hw : 0 < w := mul_pos (div_pos c.gravity c.quantum)
    (sq_pos_of_pos (invariantMass_pos_of_future P hP))
  have hB : 0 ≤ B := by unfold B; positivity
  have hb : |b| ≤ 1 :=
    (abs_pairCos_boostedRestPair P hP p q i j).trans_le (angle_fraction p q).1
  have hFrac : ((1-b)/2)*(1-(1-b)/2) = d := pairFraction_boostedRestPair P hP p q i j
  have hKern (y : ℝ) :
      dilatedPairKernel A c (boostedRestPair P p) (boostedRestPair P q) i j y =
        F (y + Real.log aP) • (T / (2 * w : ℂ)) := by
    rw [dilatedPairKernel_nonscalar A c _ _ (by rwa [total_boostedRestPair P hP])
      (by rw [total_boostedRestPair P hP, total_boostedRestPair P hP]) i j hn,
      total_boostedRestPair P hP]
  have hs : ContDiff ℝ k F := (Real.contDiff_exp.of_le le_top).mul
    (contDiff_pairChargeMultiplier_exp A c hCharge k hb)
  have hCap' : |iteratedDeriv k F z| ≤ if η ≤ d then S * B else 0 := by
    simpa only [F,B,η,← hFrac] using hCap z b hz hb
  rw [funext hKern]
  have hShift : (fun y => F (y + Real.log aP)) = fun y => F (Real.log aP + y) :=
    funext fun y => congrArg F (add_comm y _)
  have hs' : ContDiff ℝ k (fun y => F (y + Real.log aP)) := hs.comp (contDiff_id.add contDiff_const)
  rw [iteratedDeriv_smul_const hs'.contDiffAt, hShift, iteratedDeriv_comp_const_add k F,
    norm_smul, Real.norm_eq_abs]
  change |iteratedDeriv k F (Real.log aP + x)| * ‖T / (2 * w : ℂ)‖ ≤ _
  rw [add_comm (Real.log aP) x]
  change |iteratedDeriv k F z| * ‖T / (2 * w : ℂ)‖ ≤ _
  apply (mul_le_mul_of_nonneg_right hCap' (norm_nonneg _)).trans
  change (if η ≤ d then S * B else 0) * _ ≤
    S * (K/2) * B * (if η ≤ d then d⁻¹ else 0)
  by_cases hη : η ≤ d
  · simp only [ite_eq_left hη]
    have hd : 0 < d := (edgeFloor_pos A _).trans_le hη
    have hT : d * ‖T‖ ≤ K * w := by
      have h := hTree P hP p q i j
      change d * ‖T‖ ≤ K * (c.G * aP / c.hbar) at h
      convert h using 1
      dsimp [w]
      ring
    have hnorm : ‖T / (2 * w : ℂ)‖ ≤ (K/2) * d⁻¹ := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw.le,
        show ‖(2 : ℂ)‖ = 2 by norm_num]
      apply (div_le_iff₀ (by positivity : 0 < 2*w)).mpr
      have hT' : ‖T‖ ≤ K * w / d := (le_div_iff₀ hd).mpr (by simpa only [mul_comm ‖T‖ d] using hT)
      convert hT' using 1
      field_simp [hd.ne']
    exact (mul_le_mul_of_nonneg_left hnorm (mul_nonneg hS hB)).trans_eq (by ring)
  · simp [hη]

set_option maxHeartbeats 500000 in
private theorem fixedChart_dilatedPairKernel_nonscalar_logJet_schur
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (P : Four) (_hP : P ∈ futureCone)
      (i j : Spins 2) (_hn : ¬ (allScalar i ∧ allScalar j)) (x : ℝ),
      let z := x + Real.log (invariantMass P ^ 2)
      let t := Real.exp z
      t ≤ angularAllOrdersCap A → ∀ p : Angle,
      let J (v w : Angle) := iteratedDeriv k (dilatedPairKernel A c (boostedRestPair P v)
        (boostedRestPair P w) i j) x
      let Cₜ := C * (t * (1+|z|)^k) * (1+(Real.log (2/t))^2)
      (∫⁻ q, ‖J p q‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal Cₜ ∧
      (∫⁻ q, ‖J q p‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal Cₜ := by
  obtain ⟨C,hC,hCap⟩ := fixedChart_dilatedPairKernel_nonscalar_logJet_pointwise A c hCharge k
  let L := |Real.log fractionPower + chiConstant A.χ|
  let K := 1 + 288*(2+L)
  let M := phaseTwo.real univ
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  refine ⟨C*M*K,by positivity,?_⟩
  intro P hP i j hn x z t hz p J Cₜ
  let η := edgeFloor A t
  let B := t * (1+|z|)^k
  have hB : 0 ≤ B := by unfold B t; positivity
  have hη : 0 < η := edgeFloor_pos A t
  have hη₁ : η ≤ 1 := min_le_left _ _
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
      _ ≤ (C*B) * (M * (1+288*Real.log η⁻¹)) := mul_le_mul_of_nonneg_left
        (integral_truncatedPole_le p hη hη₁) (mul_nonneg hC hB)
      _ ≤ (C*B) * (M * (K * (1+(Real.log (2/t))^2))) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog hM) (mul_nonneg hC hB)
      _ = _ := by dsimp only [Cₜ,B]; ring
  constructor
  · refine (lintegral_mono fun q => ?_).trans hdom
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hCap P hP p q i j hn x hz)
  · refine (lintegral_mono fun q => ?_).trans hdom
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    simpa only [truncatedPole, pairFraction_comm q p] using hCap P hP q p i j hn x hz

/-- An interior part of the geometric angular chart, fixed before derivative order. -/
def fixedTotalTimedQuarticCap (A : CollisionData) : ℝ := angularAllOrdersCap A / 2

theorem fixedTotalTimedQuarticCap_pos (A : CollisionData) : 0 < fixedTotalTimedQuarticCap A :=
  half_pos (angularAllOrdersCap_mem A).1

theorem fixedTotalTimedQuarticCap_lt_edge (A : CollisionData) :
    fixedTotalTimedQuarticCap A < min 1 (A.edge/2) := by
  have h : fixedTotalTimedQuarticCap A < angularAllOrdersCap A := by
    have ha := (angularAllOrdersCap_mem A).1
    unfold fixedTotalTimedQuarticCap
    linarith
  exact h.trans_le (le_min (min_le_left _ _)
    ((min_le_right _ _).trans (by linarith [A.small.2.1])))

/-- The angular chart precedes derivative order, uniformly over the active submass and spin indices. -/
theorem unadjustedQuarticLogJet_uniform_angular_rows_allOrders
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A) :
    ∀ k : ℕ, ∃ C ≥ (0 : ℝ), ∀ (Q : Four), Q ∈ futureCone → Q.1 ≤ 1 →
      ∀ (x : ℝ), Real.exp x ≤ fixedTotalTimedQuarticCap A → ∀ (i j : Spins 2) (p : Angle),
      let K (v w : Angle) := unadjustedQuarticLogJet A c k x i j (boostedRestPair Q v) (boostedRestPair Q w)
      let B := ENNReal.ofReal (C * (Real.exp x * (1+|x|)^(k+7)))
      (∫⁻ q, ‖K p q‖ₑ ∂phaseTwo) ≤ B ∧ (∫⁻ q, ‖K q p‖ₑ ∂phaseTwo) ≤ B := by
  intro k
  obtain ⟨CS,hCS,hScalar⟩ := fixedChart_dilatedPairKernel_scalar_logJet_schur A c k
  obtain ⟨CN,hCN,hOther⟩ := fixedChart_dilatedPairKernel_nonscalar_logJet_schur A c hCharge k
  let L := 1 + (1+|Real.log 2|)^2
  let F : ℝ := (k+7).factorial * Real.exp 1
  let C := (CS+CN)*L*F
  refine ⟨C, by positivity, ?_⟩
  intro Q hQ hQ₁ x hx i j p K B
  let b := Real.log (invariantMass Q^2)
  let z := x+b
  let t := Real.exp z
  have hm : 0 < invariantMass Q := invariantMass_pos_of_future _ hQ
  have hm₁ : invariantMass Q ≤ 1 := (invariantMass_le_lab_energy hQ).trans hQ₁
  have hb : b ≤ 0 :=
    Real.log_nonpos (sq_nonneg _) (by simpa using pow_le_pow_left₀ hm.le hm₁ 2)
  have hCap : fixedTotalTimedQuarticCap A ≤ angularAllOrdersCap A := by
    unfold fixedTotalTimedQuarticCap
    linarith [(angularAllOrdersCap_mem A).1]
  have ht : t ≤ angularAllOrdersCap A :=
    (Real.exp_le_exp.mpr (add_le_of_nonpos_right hb)).trans (hx.trans hCap)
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
  · obtain ⟨hleft, hright⟩ := hScalar Q hQ i j h.1 h.2 x ht p
    have hB := ENNReal.ofReal_le_ofReal (hS.trans hScale)
    exact ⟨hleft.trans hB, hright.trans hB⟩
  · obtain ⟨hleft, hright⟩ := hOther Q hQ i j h x ht p
    have hB := ENNReal.ofReal_le_ofReal (hN.trans hScale)
    exact ⟨hleft.trans hB, hright.trans hB⟩

end QG.Scalar.Scattering
