import QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticCorrectionLogCoeff
import QG.Scalar.Scattering.Collision.Angular.MixedAngularLogBounds
import QG.Scalar.Scattering.PhaseSpace.PairBoostedPole
import QG.Scalar.Scattering.Trees.Vertices.WardQuarticTree

/-! The mass derivatives of the unadjusted nonscalar pair charge term. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private contDiff_pairChargeMultiplier_exp from QG.Scalar.Scattering.Collision.Angular.MixedAngularSmooth
open private smallAngularMultiplier exists_iteratedDeriv_exp_smallAngularMultiplier_le
  smallAngularMultiplier_local smallAngularMultiplier_zero_local
  from QG.Scalar.Scattering.Collision.Angular.MixedAngularLogBounds

private def dilatedPairKernel (A : CollisionData) (c : Constants)
    (p q : Shell 2) (i j : Spins 2) (x : ℝ) : ℂ :=
  let m := Real.exp (logMassOfLogCollision c x)
  pairKernel A c false (m • p) (m • q) i j

private theorem dilatedPairKernel_nonscalar (A : CollisionData) (c : Constants)
    (p q : Shell 2) (hp : total p ∈ futureCone) (he : total p = total q)
    (i j : Spins 2) (hn : ¬ (allScalar i ∧ allScalar j)) (x : ℝ) :
    let a := invariantMass (total p)^2
    let t := x + Real.log a
    let b := pairCos p q i j
    dilatedPairKernel A c p q i j x =
      (Real.exp t * pairChargeMultiplier A (Real.exp t) b) •
        (treeEntry c p q i j / (2 * (c.G / c.hbar * a : ℝ) : ℂ)) := by
  intro a t b
  let m := Real.exp (logMassOfLogCollision c x)
  have hm : 0 < m := Real.exp_pos _
  have ha : 0 < a := sq_pos_of_pos (invariantMass_pos_of_future _ hp)
  have hscale : Real.exp x = c.G / c.hbar * m^2 := by
    rw [← logCollision_exp_logMass c x]
    change c.G * m^2 / c.hbar = _
    ring
  have ht : c.G * invariantMass (total (m • p))^2 / c.hbar = Real.exp t := by
    rw [total_smul m hm.le, invariantMass_smul m hm.le, mul_pow, Real.exp_add,
      Real.exp_log ha, hscale]
    change c.G * (m^2 * a) / c.hbar = _
    ring
  have hpair :
      pairKernel A c false (m • p) (m • q) i j =
        treeEntry c (m • p) (m • q) i j / 2 *
          (pairChargeMultiplier A (c.G * invariantMass (total (m • p))^2 / c.hbar)
            (pairCos (m • p) (m • q) i j) : ℂ) := by
    simp only [pairKernel, ite_eq_right hn, Bool.false_eq_true, false_and, ite_false,
      add_zero, pairChargeMultiplier]
  change pairKernel A c false (m • p) (m • q) i j = _
  rw [hpair, ht, treeEntry_dilate c m hm, pairCos_hard_dilate hp he.symm i j hm]
  simp only [t, b, Real.exp_add, Real.exp_log ha, hscale, Complex.real_smul, Complex.ofReal_mul]
  push_cast
  field_simp [c.gravity.ne', c.quantum.ne', ha.ne']


/-- The exact unadjusted nonscalar kernel on a timelike active pair has smooth
logarithmic dilation jets for every spin assignment in this branch. -/
theorem contDiff_dilatedPairKernel_nonscalar (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (k : ℕ)
    (p q : Shell 2) (hp : total p ∈ futureCone) (he : total p = total q)
    (i j : Spins 2) (hn : ¬ (allScalar i ∧ allScalar j)) (hb : |pairCos p q i j| ≤ 1) :
    ContDiff ℝ k (dilatedPairKernel A c p q i j) := by
  let a := invariantMass (total p)^2
  let F (y : ℝ) := Real.exp y * pairChargeMultiplier A (Real.exp y) (pairCos p q i j)
  have heq : dilatedPairKernel A c p q i j =
      fun x => F (x + Real.log a) • (treeEntry c p q i j / (2 * (c.G / c.hbar * a : ℝ) : ℂ)) :=
    funext (dilatedPairKernel_nonscalar A c p q hp he i j hn)
  rw [heq]
  exact (((Real.contDiff_exp.of_le le_top).mul
    (contDiff_pairChargeMultiplier_exp A c hCharge k hb)).comp
    (contDiff_id.add contDiff_const)).smul contDiff_const

private theorem exists_pairChargeMultiplier_exp_logJet_cap
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A) (k : ℕ) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (0 : ℝ), ∀ x b, Real.exp x ≤ a → |b| ≤ 1 →
      |iteratedDeriv k (fun y => Real.exp y * pairChargeMultiplier A (Real.exp y) b) x| ≤
        if edgeFloor A (Real.exp x) ≤ ((1-b)/2)*(1-(1-b)/2)
        then C * (Real.exp x * (1+|x|)^k) else 0 := by
  obtain ⟨C,hC,h⟩ := exists_iteratedDeriv_exp_smallAngularMultiplier_le A c hCharge k
  let a := min 1 (A.edge/4)
  refine ⟨a, ⟨lt_min one_pos (div_pos A.small.2.1 (by norm_num)), min_le_left _ _⟩,
    C, hC, fun x b hx hb => ?_⟩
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

/-- Every unadjusted nonscalar spin row has the same truncated-pole majorant
after differentiating logarithmic dilation, at its actual active scale. -/
theorem exists_dilatedPairKernel_nonscalar_logJet_pointwise
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A) (k : ℕ) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (0 : ℝ), ∀ (P : Four) (_hP : P ∈ futureCone)
      (p q : Angle) (i j : Spins 2) (_hn : ¬ (allScalar i ∧ allScalar j)) (x : ℝ),
      let z := x + Real.log (invariantMass P ^ 2)
      Real.exp z ≤ a →
      ‖iteratedDeriv k (dilatedPairKernel A c (boostedRestPair P p)
        (boostedRestPair P q) i j) x‖ ≤
        C * (Real.exp z * (1+|z|)^k) * truncatedPole p (edgeFloor A (Real.exp z)) q := by
  obtain ⟨a,ha,S,hS,hCap⟩ := exists_pairChargeMultiplier_exp_logJet_cap A c hCharge k
  obtain ⟨K,hK,hTree⟩ := pair_tree_boosted_pole c (canonical_fourLegTreeWard c)
  refine ⟨a,ha,S*(K/2),by positivity,?_⟩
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
/-- Both Schur integrals of the exact nonscalar derivative use the original
two-body angular phase measure, uniformly in boosts and spin slots. -/
theorem exists_dilatedPairKernel_nonscalar_logJet_schur
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A) (k : ℕ) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (0 : ℝ), ∀ (P : Four) (_hP : P ∈ futureCone)
      (i j : Spins 2) (_hn : ¬ (allScalar i ∧ allScalar j)) (x : ℝ),
      let z := x + Real.log (invariantMass P ^ 2)
      let t := Real.exp z
      t ≤ a → ∀ p : Angle,
      let J (v w : Angle) := iteratedDeriv k (dilatedPairKernel A c (boostedRestPair P v)
        (boostedRestPair P w) i j) x
      let Cₜ := C * (t * (1+|z|)^k) * (1+(Real.log (2/t))^2)
      (∫⁻ q, ‖J p q‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal Cₜ ∧
      (∫⁻ q, ‖J q p‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal Cₜ := by
  obtain ⟨a,ha,C,hC,hCap⟩ := exists_dilatedPairKernel_nonscalar_logJet_pointwise A c hCharge k
  let L := |Real.log fractionPower + chiConstant A.χ|
  let K := 1 + 288*(2+L)
  let M := phaseTwo.real univ
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  refine ⟨a,ha,C*M*K,by positivity,?_⟩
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

end QG.Scalar.Scattering
