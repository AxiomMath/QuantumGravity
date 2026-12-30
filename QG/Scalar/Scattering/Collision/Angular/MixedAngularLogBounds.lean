import QG.Scalar.Scattering.Collision.Angular.MixedAngularSmooth
import QG.Scalar.Scattering.Collision.Generators.SolvedChargeLogJets
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornL2

/-! Uniform small-mass majorants for the exact isolated angular jets. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private charge_hStar_pos from QG.Scalar.Scattering.Collision.Angular.ChargeFixedPoint
open private pairShape_bounds contDiff_dividedCharge_scaled_exp contDiff_pairChargeMultiplier_exp from
  QG.Scalar.Scattering.Collision.Angular.MixedAngularSmooth
open private mixedRestBorn_bound from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornL2

private theorem dividedCharge_le_one (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) {z : ℝ} (hz : 0 < z) :
    A.u z / z ≤ 1 := by
  have hu := A.positive.2.2.1 z hz
  have hI : 0 ≤ ∫ t in Ioi 0, deflection (orderedExponential c A t) t / (t + z / hStar) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact div_nonneg (deflection_nonneg (orderedExponential c A t) t)
      (add_pos ht (div_pos hz charge_hStar_pos)).le
  have hle : z⁻¹ ≤ (A.u z)⁻¹ := by
    rw [(hCharge z hz).2]
    linarith [inv_nonneg.mpr A.positive.1.le, mul_nonneg A.positive.2.1.le hI]
  exact (div_le_one hz).mpr ((inv_le_inv₀ hz hu).mp hle)

private theorem exists_iteratedDeriv_dividedCharge_scaled_exp_le (A : CollisionData)
    (c : Constants) (hCharge : OrderedChargeEquation c A) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ a > 0, ∀ x,
      |iteratedDeriv k (fun y => A.u (a*Real.exp y) / (a*Real.exp y)) x| ≤ C := by
  obtain ⟨C,hC,h⟩ := exists_bound_iteratedDeriv_solvedCharge_exp A c hCharge 1 k
  simp only [pow_one] at h
  refine ⟨C,hC,fun a ha x => ?_⟩
  let F (y : ℝ) := A.u (Real.exp y) / Real.exp y
  have heq : (fun y => A.u (a*Real.exp y)/(a*Real.exp y)) = fun y => F (Real.log a + y) :=
    funext fun y => by simp [F, Real.exp_add, Real.exp_log ha]
  rw [heq, iteratedDeriv_comp_const_add]
  exact (h (Real.log a+x)).trans
    (mul_le_of_le_one_right hC (dividedCharge_le_one A c hCharge (Real.exp_pos _)))

private theorem exists_iteratedDeriv_mul_le {ι : Type*} (f g : ι → ℝ → ℝ)
    (W U : ι → ℝ → ℝ) (hW : ∀ a x, 0 ≤ W a x) (_hU : ∀ a x, 0 ≤ U a x)
    (hf : ∀ a (k : ℕ), ContDiff ℝ k (f a)) (hg : ∀ a (k : ℕ), ContDiff ℝ k (g a))
    (bf : ∀ k : ℕ, ∃ C ≥ (0 : ℝ), ∀ a x,
      |iteratedDeriv k (f a) x| ≤ C * W a x * (1+|x|)^k)
    (bg : ∀ k : ℕ, ∃ C ≥ (0 : ℝ), ∀ a x,
      |iteratedDeriv k (g a) x| ≤ C * U a x * (1+|x|)^k)
    (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ a x,
      |iteratedDeriv k (fun y => f a y * g a y) x| ≤ C * (W a x * U a x) * (1+|x|)^k := by
  choose F hF bF using bf
  choose G hG bG using bg
  let C (j : ℕ) : ℝ := (k.choose j : ℝ) * F j * G (k-j)
  have hC (j : ℕ) : 0 ≤ C j := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hF j)) (hG _)
  refine ⟨∑ j ∈ Finset.range (k+1), C j, Finset.sum_nonneg fun j _ => hC j, fun a x => ?_⟩
  rw [iteratedDeriv_fun_mul (hf a k).contDiffAt (hg a k).contDiffAt,
    Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ ≤ (k.choose j : ℝ) * (F j * W a x * (1+|x|)^j) *
        (G (k-j) * U a x * (1+|x|)^(k-j)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (bF j a x) (Nat.cast_nonneg _))
        (bG (k-j) a x) (abs_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (hF _) (hW _ _)) (by positivity)))
    _ = _ := by
      rw [← Nat.add_sub_of_le hjk, pow_add]
      simp only [Nat.add_sub_of_le hjk]
      unfold C
      ring

private def smallAngularMultiplier (A : CollisionData) (b x : ℝ) : ℝ :=
  let r := (1-b)/2
  let d := r*(1-r)
  let ℓ := Real.sqrt (1-d)
  let w := ℓ * Real.exp x
  let v := d / (1-d)^(3/2 : ℝ)
  edgeQ A.χ w v * (A.u ((hStar*ℓ) * Real.exp x) / ((hStar*ℓ) * Real.exp x))

private theorem exists_iteratedDeriv_exp_smallAngularMultiplier_le
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ b x, |b| ≤ 1 →
      |iteratedDeriv k (fun y => Real.exp y * smallAngularMultiplier A b y) x| ≤
        C * Real.exp x * (1+|x|)^k := by
  let I := {b : ℝ // |b| ≤ 1}
  let d (b : I) := ((1-b.val)/2)*(1-(1-b.val)/2)
  let ℓ (b : I) := Real.sqrt (1-d b)
  let v (b : I) := d b / (1-d b)^(3/2 : ℝ)
  let edge (b : I) (x : ℝ) := edgeQ A.χ (ℓ b * Real.exp x) (v b)
  let charge (b : I) (x : ℝ) := A.u ((hStar*ℓ b)*Real.exp x) / ((hStar*ℓ b)*Real.exp x)
  have hd (b : I) : 0 ≤ d b ∧ d b ≤ 1/4 := pairShape_bounds b.property
  have hℓ₀ (b : I) : 1/2 ≤ ℓ b := Real.le_sqrt_of_sq_le
    (by linarith [(hd b).2])
  have hℓ₁ (b : I) : ℓ b ≤ 1 := Real.sqrt_le_iff.mpr
    ⟨zero_le_one, by linarith [(hd b).1]⟩
  have hℓ (b : I) : 0 < ℓ b := (by norm_num : (0:ℝ) < 1/2).trans_le (hℓ₀ b)
  have hedge (b : I) : edge b = fun y => edgeQ A.χ (Real.exp (Real.log (ℓ b)+y)) (v b) :=
    funext fun y => by simp [edge, Real.exp_add, Real.exp_log (hℓ b)]
  have hsE (b : I) (j : ℕ) : ContDiff ℝ j (edge b) := by
    rw [hedge]
    exact ((exists_iteratedDeriv_edgeQ_exp_le A j).1 _).comp (contDiff_const.add contDiff_id)
  have hsC (b : I) (j : ℕ) : ContDiff ℝ j (charge b) :=
    contDiff_dividedCharge_scaled_exp A c hCharge j (mul_nonneg charge_hStar_pos.le (hℓ b).le)
  have bE (j : ℕ) : ∃ K ≥ (0 : ℝ), ∀ b x, |iteratedDeriv j (edge b) x| ≤
      K * (1+|x|)^j := by
    obtain ⟨K,hK,h⟩ := (exists_iteratedDeriv_edgeQ_exp_le A j).2
    let B := |Real.log (1/2 : ℝ)|
    refine ⟨K * (1+B)^j, by positivity, fun b x => ?_⟩
    have hlog : |Real.log (ℓ b)| ≤ B := by
      rw [abs_of_nonpos (Real.log_nonpos (hℓ b).le (hℓ₁ b))]
      exact (neg_le_neg (Real.log_le_log (by norm_num) (hℓ₀ b))).trans (neg_le_abs _)
    have hshape : 1+|Real.log (ℓ b)+x| ≤ (1+B)*(1+|x|) := by
      calc
        _ ≤ 1 + (B + |x|) := add_le_add le_rfl
          ((abs_add_le _ _).trans (add_le_add hlog le_rfl))
        _ ≤ _ := by
          have hB : 0 ≤ B := abs_nonneg _
          nlinarith [mul_nonneg hB (abs_nonneg x)]
    rw [hedge, iteratedDeriv_comp_const_add j (fun y => edgeQ A.χ (Real.exp y) (v b))]
    refine (h _ _).trans ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hshape _) hK
  have bC (j : ℕ) : ∃ K ≥ (0 : ℝ), ∀ b x, |iteratedDeriv j (charge b) x| ≤
      K * (1+|x|)^j := by
    obtain ⟨K,hK,h⟩ := exists_iteratedDeriv_dividedCharge_scaled_exp_le A c hCharge j
    exact ⟨K,hK,fun b x => (h _ (mul_pos charge_hStar_pos (hℓ b)) x).trans
      (le_mul_of_one_le_right hK (one_le_pow₀ (by simp)))⟩
  have bEC (j : ℕ) : ∃ C ≥ (0 : ℝ), ∀ b x,
      |iteratedDeriv j (fun y => edge b y * charge b y) x| ≤ C * (1+|x|)^j := by
    simpa using exists_iteratedDeriv_mul_le edge charge (fun _ _ => 1) (fun _ _ => 1)
      (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) hsE hsC (by simpa using bE)
      (by simpa using bC) j
  have bExp (j : ℕ) : ∃ C ≥ (0 : ℝ), ∀ _b : I, ∀ x,
      |iteratedDeriv j Real.exp x| ≤ C * Real.exp x * (1+|x|)^j := by
    refine ⟨1,zero_le_one,fun _b x => ?_⟩
    have hExp : iteratedDeriv j Real.exp x = Real.exp x := by
      simpa using congrFun (iteratedDeriv_exp_const_mul j (1 : ℝ)) x
    rw [hExp, abs_of_pos (Real.exp_pos _), one_mul]
    exact le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ (by simp))
  obtain ⟨C,hC,h⟩ := exists_iteratedDeriv_mul_le (fun _ : I => Real.exp)
    (fun b y => edge b y * charge b y) (fun _ x => Real.exp x) (fun _ _ => 1)
    (fun _ x => (Real.exp_pos x).le) (fun _ _ => zero_le_one)
    (fun _ _ => Real.contDiff_exp.of_le le_top) (fun b j => (hsE b j).mul (hsC b j))
    bExp (by simpa using bEC) k
  refine ⟨C,hC,fun b x hb => ?_⟩
  simpa [smallAngularMultiplier, edge, charge, ℓ, v, d] using h (⟨b,hb⟩ : I) x

private theorem smallAngularMultiplier_local
    (A : CollisionData) {b x : ℝ} (hb : |b| ≤ 1) (hx : Real.exp x < A.edge/2) :
    (fun y => pairChargeMultiplier A (Real.exp y) b) =ᶠ[𝓝 x] smallAngularMultiplier A b := by
  let d := ((1-b)/2)*(1-(1-b)/2)
  let ℓ := Real.sqrt (1-d)
  have hd : 0 ≤ d := (pairShape_bounds hb).1
  have hℓ : ℓ ≤ 1 := Real.sqrt_le_iff.mpr
    ⟨zero_le_one, by linarith⟩
  filter_upwards [((Real.continuous_exp.continuousAt).eventually (Iio_mem_nhds hx))] with y hy
  have hw : ℓ * Real.exp y ≤ Real.exp y := mul_le_of_le_one_left (Real.exp_pos _).le hℓ
  have hwE : ℓ * Real.exp y ≤ A.edge := hw.trans
    ((le_of_lt hy).trans (half_le_self A.small.2.1.le))
  have ha : A.zeta (ℓ * Real.exp y / A.edge) = 1 := by
    unfold CollisionData.zeta
    rw [A.step.2.1 _, sub_zero]
    rw [← mul_div_assoc, div_le_one A.small.2.1]
    linarith [hw, (show Real.exp y < A.edge/2 from hy)]
  unfold pairChargeMultiplier smallAngularMultiplier
  dsimp only
  change A.zeta (Real.exp y * ℓ / A.edge) *
    (if Real.exp y * ℓ ≤ A.edge then edgeQ A.χ (Real.exp y * ℓ) _ else 0) *
    (A.u (hStar * (Real.exp y * ℓ)) / (hStar * (Real.exp y * ℓ))) + _ = _
  rw [mul_comm (Real.exp y) ℓ, ha, ite_eq_left hwE, one_mul, sub_self, zero_mul, add_zero,
    ← mul_assoc]

private theorem smallAngularMultiplier_zero_local
    (A : CollisionData) {b x : ℝ} (hb : |b| ≤ 1) (hx : Real.exp x < A.edge/2)
    (hx₁ : Real.exp x ≤ 1) (hd : ((1-b)/2)*(1-(1-b)/2) < edgeFloor A (Real.exp x)) :
    smallAngularMultiplier A b =ᶠ[𝓝 x] fun _ => 0 := by
  let d := ((1-b)/2)*(1-(1-b)/2)
  let ℓ := Real.sqrt (1-d)
  let w (y : ℝ) := ℓ * Real.exp y
  let v := d / (1-d)^(3/2 : ℝ)
  have hd₀ : 0 ≤ d := (pairShape_bounds hb).1
  have hd₁ : d ≤ 1/4 := (pairShape_bounds hb).2
  have hℓ₀ : 1/2 ≤ ℓ := Real.le_sqrt_of_sq_le (by linarith)
  have hℓ₁ : ℓ ≤ 1 := Real.sqrt_le_iff.mpr
    ⟨zero_le_one, by linarith⟩
  have hℓ : 0 < ℓ := (by norm_num : (0 : ℝ) < 1/2).trans_le hℓ₀
  have hw₀ (y : ℝ) : 0 < w y := mul_pos hℓ (Real.exp_pos _)
  have hw₁ (y : ℝ) : w y ≤ Real.exp y := mul_le_of_le_one_left (Real.exp_pos _).le hℓ₁
  have hw₂ : Real.exp x / 2 ≤ w x := by
    simpa [w, div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right hℓ₀ (Real.exp_pos x).le
  have hfloor := edgeFloor_le_short A ⟨Real.exp_pos x, hx₁⟩ hw₂ (hw₁ x)
  have hvc : v < edgeShort A (w x) := by
    have hv : v ≤ d / fractionPower :=
      div_le_div_of_nonneg_left hd₀ fractionPower_pos
        (Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num))
    exact hv.trans_lt ((div_lt_iff₀ fractionPower_pos).mpr
      ((hd.trans_le hfloor).trans_eq (mul_comm _ _)))
  have hw : Continuous w := continuous_const.mul Real.continuous_exp
  have hshort : ContinuousAt (fun y => edgeShort A (w y)) x := by
    unfold edgeShort
    have hinv : ContinuousAt (fun y => 1/w y) x :=
      continuousAt_const.div hw.continuousAt (hw₀ x).ne'
    have hlog : ContinuousAt (fun y => Real.log (1/w y)) x :=
      (Real.continuousAt_log (one_div_ne_zero (hw₀ x).ne')).comp_of_eq hinv rfl
    exact Real.continuous_exp.continuousAt.comp
      (((continuousAt_const.mul (hlog.pow 2)).add hlog).add continuousAt_const)
  filter_upwards [hshort.eventually (Ioi_mem_nhds hvc),
    Real.continuous_exp.continuousAt.eventually (Iio_mem_nhds hx)] with y hy hy'
  have hwE : w y ≤ A.edge := (hw₁ y).trans
    ((le_of_lt hy').trans (half_le_self A.small.2.1.le))
  change edgeQ A.χ (w y) v * _ = 0
  rw [edgeQ_zero A ⟨hw₀ y,hwE⟩ (le_of_lt hy), zero_mul]

private theorem iteratedDeriv_orderedSG_exp_small
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A)
    (k : ℕ) {x : ℝ} (hx : Real.exp x < A.edge/2) (v u : Angle) (i j : Hel) :
    let b := ⟪u.val, v.val⟫_ℝ
    iteratedDeriv k (fun y => orderedSG c A (Real.exp y) v u i j) x =
      (iteratedDeriv k (fun y => Real.exp y * smallAngularMultiplier A b y) x) •
        mixedRestBornKernel c v u i j := by
  intro b
  have hK (y : ℝ) : orderedSG c A (Real.exp y) v u i j =
      (Real.exp y * pairChargeMultiplier A (Real.exp y) b) • mixedRestBornKernel c v u i j := by
    rw [orderedSG_reduction c A _ (Real.exp_pos _) v u i j,
      mixedRestTree_eq_massParameter_smul c (Real.exp_pos y) v u i j]
    change (Real.exp y • mixedRestBornKernel c v u i j) *
      (pairChargeMultiplier A (Real.exp y) b : ℂ) = _
    simp only [Complex.real_smul, Complex.ofReal_mul]
    ring
  have heq := smallAngularMultiplier_local A (angle_fraction u v).1 hx
  have hpair : ContDiff ℝ k (fun y => pairChargeMultiplier A (Real.exp y) b) :=
    contDiff_pairChargeMultiplier_exp A c hCharge k (angle_fraction u v).1
  simp_rw [hK]
  rw [iteratedDeriv_smul_const ((Real.contDiff_exp.of_le le_top).mul hpair).contDiffAt]
  congr 1
  exact ((EventuallyEq.refl (𝓝 x) Real.exp).mul heq).iteratedDeriv_eq k

/-- The mass logarithmic jets of the exact unadjusted generator have a
truncated-pole majorant and a bound after multiplication by the deflection
weight. Both hold uniformly in the angular directions and the spin slots. -/
theorem exists_orderedSG_exp_logJet_pointwise
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A) (k : ℕ) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (0 : ℝ), ∃ W ≥ (0 : ℝ), ∀ x,
      Real.exp x ≤ a → ∀ v u i j,
      let J := iteratedDeriv k (fun y => orderedSG c A (Real.exp y) v u i j) x
      let B := Real.exp x * (1+|x|)^k
      ‖J‖ ≤ C * B * truncatedPole u (edgeFloor A (Real.exp x)) v ∧
      (1 - ⟪v.val, u.val⟫_ℝ) * ‖J‖ ≤ W * B := by
  obtain ⟨S,hS,h⟩ := exists_iteratedDeriv_exp_smallAngularMultiplier_le A c hCharge k
  obtain ⟨T,hT,hpole⟩ := pair_tree_uniform c
  obtain ⟨U,hU,hweighted⟩ := mixedRestBorn_bound c
  let a := min 1 (A.edge/4)
  refine ⟨a,⟨lt_min one_pos (div_pos A.small.2.1 (by norm_num)), min_le_left _ _⟩,
    S*(c.mass^2*T), by positivity, S*U, by positivity, fun x hx v u i j => ?_⟩
  have hx' : Real.exp x < A.edge/2 :=
    (hx.trans (min_le_right _ _)).trans_lt (by linarith [A.small.2.1])
  let b := ⟪u.val, v.val⟫_ℝ
  let d := pairFraction u v
  let η := edgeFloor A (Real.exp x)
  let B := Real.exp x * (1+|x|)^k
  let F (y : ℝ) := Real.exp y * smallAngularMultiplier A b y
  have hb := (angle_fraction u v).1
  have hB : 0 ≤ B := by unfold B; positivity
  have hF : |iteratedDeriv k F x| ≤ S * B := by simpa [F, B, mul_assoc] using h b x hb
  dsimp only
  rw [iteratedDeriv_orderedSG_exp_small A c hCharge k hx', norm_smul, Real.norm_eq_abs]
  change |iteratedDeriv k F x| * ‖mixedRestBornKernel c v u i j‖ ≤
      S * (c.mass^2*T) * B * truncatedPole u η v ∧
    (1 - ⟪v.val, u.val⟫_ℝ) * (|iteratedDeriv k F x| * ‖mixedRestBornKernel c v u i j‖) ≤
      S * U * B
  constructor
  · unfold truncatedPole
    by_cases hen : η ≤ d
    · rw [ite_eq_left hen]
      have hd : 0 < d := (edgeFloor_pos A _).trans_le hen
      have hT' : d * ‖mixedRestBornKernel c v u i j‖ ≤ c.mass^2*T := by
        unfold mixedRestBornKernel
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_left_comm d]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        simpa only [d, pairFraction, one_pow, one_mul] using hpole 1 one_pos u v ![sc, .inl j] ![sc, .inl i]
      have hTp : ‖mixedRestBornKernel c v u i j‖ ≤ (c.mass^2*T) * d⁻¹ := by
        rw [← div_eq_mul_inv]
        exact (le_div_iff₀ hd).mpr (by rwa [mul_comm])
      change _ ≤ S * (c.mass^2*T) * B * d⁻¹
      exact (mul_le_mul hF hTp (norm_nonneg _) (mul_nonneg hS hB)).trans_eq (by ring)
    · rw [ite_eq_right hen, mul_zero]
      have hlocal := smallAngularMultiplier_zero_local A hb hx' (hx.trans (min_le_left _ _))
        (lt_of_not_ge hen)
      have hZ : F =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hlocal] with y hy
        change smallAngularMultiplier A b y = 0 at hy
        simp [F, hy]
      rw [hZ.iteratedDeriv_eq k]
      simp
  · calc
      _ = |iteratedDeriv k F x| *
          ((1 - ⟪v.val, u.val⟫_ℝ) * ‖mixedRestBornKernel c v u i j‖) := by ring
      _ ≤ (S * B) * U := mul_le_mul hF (hweighted v u i j)
        (mul_nonneg (angularWeight_bounds v u).1 (norm_nonneg _)) (mul_nonneg hS hB)
      _ = _ := by ring

end QG.Scalar.Scattering
