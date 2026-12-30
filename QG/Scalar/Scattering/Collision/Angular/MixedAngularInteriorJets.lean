import QG.Scalar.Scattering.Collision.Angular.MixedAngularLogBounds

/-! The angular logarithmic jets have no logarithmic loss off the moving caps. -/

noncomputable section
open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private charge_hStar_pos from QG.Scalar.Scattering.Collision.Angular.ChargeFixedPoint
open private pairShape_bounds contDiff_dividedCharge_scaled_exp from
  QG.Scalar.Scattering.Collision.Angular.MixedAngularSmooth
open private smallAngularMultiplier iteratedDeriv_orderedSG_exp_small
  exists_iteratedDeriv_dividedCharge_scaled_exp_le from QG.Scalar.Scattering.Collision.Angular.MixedAngularLogBounds
open private edgeLong_le_edgeLong from QG.Scalar.Scattering.Collision.Angular.AngularEdgeMeasure
open private mixedRestBorn_bound from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornL2

private theorem smallAngularMultiplier_eq_charge_local
    (A : CollisionData) {b x : ℝ} (hb : |b| ≤ 1) (hx : Real.exp x < A.edge/2)
    (hx₁ : Real.exp x ≤ 1) (hd : 2 * edgeLong (Real.exp x) < ((1-b)/2)*(1-(1-b)/2)) :
    let d := ((1-b)/2)*(1-(1-b)/2)
    let a := hStar * Real.sqrt (1-d)
    smallAngularMultiplier A b =ᶠ[𝓝 x] fun y => A.u (a*Real.exp y)/(a*Real.exp y) := by
  intro d a
  let ℓ := Real.sqrt (1-d)
  let w (y : ℝ) := ℓ * Real.exp y
  let v := d / (1-d)^(3/2 : ℝ)
  have hd₀ : 0 ≤ d := (pairShape_bounds hb).1
  have hd₁ : d ≤ 1/4 := (pairShape_bounds hb).2
  have hℓ₁ : ℓ ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
  have hℓ : 0 < ℓ := Real.sqrt_pos.mpr (by linarith)
  have hw₀ (y : ℝ) : 0 < w y := mul_pos hℓ (Real.exp_pos _)
  have hw₁ (y : ℝ) : w y ≤ Real.exp y := mul_le_of_le_one_left (Real.exp_pos _).le hℓ₁
  have hdv : d ≤ v :=
    (le_div_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < 1-d) _)).mpr
      (mul_le_of_le_one_right hd₀
        (Real.rpow_le_one (by linarith) (by linarith) (by norm_num)))
  have hcap := edgeLong_le_edgeLong (hw₀ x) (hw₁ x) hx₁
  have hv : 2 * edgeLong (w x) < v :=
    ((mul_le_mul_of_nonneg_left hcap (by norm_num)).trans_lt hd).trans_le hdv
  have hw : Continuous w := continuous_const.mul Real.continuous_exp
  have hcapcts : ContinuousAt (fun y => 2 * edgeLong (w y)) x := by
    unfold edgeLong
    have hinv : ContinuousAt (fun y => 1/w y) x :=
      continuousAt_const.div hw.continuousAt (hw₀ x).ne'
    have hlog : ContinuousAt (fun y => Real.log (1/w y)) x :=
      (Real.continuousAt_log (one_div_ne_zero (hw₀ x).ne')).comp_of_eq hinv rfl
    exact continuousAt_const.mul (Real.continuous_exp.continuousAt.comp_of_eq (hlog.pow 2).neg rfl)
  filter_upwards [hcapcts.eventually (Iio_mem_nhds hv),
    Real.continuous_exp.continuousAt.eventually (Iio_mem_nhds hx)] with y hy hy'
  have hwE : w y ≤ A.edge := (hw₁ y).trans
    ((le_of_lt hy').trans (half_le_self A.small.2.1.le))
  change edgeQ A.χ (w y) v * _ = _
  rw [edgeQ_one A ⟨hw₀ y,hwE⟩ (le_of_lt hy), one_mul]

private theorem exists_iteratedDeriv_exp_dividedCharge_scaled_le (A : CollisionData)
    (c : Constants) (hCharge : OrderedChargeEquation c A) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ a > 0, ∀ x,
      |iteratedDeriv k (fun y => Real.exp y * (A.u (a*Real.exp y)/(a*Real.exp y))) x| ≤ C * Real.exp x := by
  choose D hD hDj using exists_iteratedDeriv_dividedCharge_scaled_exp_le A c hCharge
  let L (j : ℕ) : ℝ := (k.choose j : ℝ) * D (k-j)
  refine ⟨∑ j ∈ Finset.range (k+1), L j,
    Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hD _), fun a ha x => ?_⟩
  let F (y : ℝ) := A.u (a*Real.exp y)/(a*Real.exp y)
  have hF := contDiff_dividedCharge_scaled_exp A c hCharge k ha.le
  have hE : ContDiff ℝ k Real.exp := Real.contDiff_exp.of_le le_top
  change |iteratedDeriv k (fun y => Real.exp y * F y) x| ≤ _
  rw [iteratedDeriv_fun_mul hE.contDiffAt hF.contDiffAt, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hExp : iteratedDeriv j Real.exp x = Real.exp x := by
    simpa using congrFun (iteratedDeriv_exp_const_mul j (1 : ℝ)) x
  rw [hExp, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ (k.choose j : ℝ) * Real.exp x * D (k-j) :=
      mul_le_mul_of_nonneg_left (hDj _ a ha x) (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
    _ = _ := by unfold L; ring

/-- Outside the two caps, the weighted isolated generator jets have the
same linear mass bound as the generator itself at all logarithmic orders. -/
theorem exists_orderedSG_exp_logJet_weight_outside_caps
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ x, Real.exp x < A.edge/2 → Real.exp x ≤ 1 → ∀ v u i j,
      2 * edgeLong (Real.exp x) < pairFraction u v →
      (1 - ⟪v.val, u.val⟫_ℝ) *
        ‖iteratedDeriv k (fun y => orderedSG c A (Real.exp y) v u i j) x‖ ≤ C * Real.exp x := by
  obtain ⟨S,hS,h⟩ := exists_iteratedDeriv_exp_dividedCharge_scaled_le A c hCharge k
  obtain ⟨U,hU,hU'⟩ := mixedRestBorn_bound c
  refine ⟨S*U,by positivity,fun x hx hx₁ v u i j hd => ?_⟩
  let b := ⟪u.val, v.val⟫_ℝ
  let d := pairFraction u v
  let a := hStar * Real.sqrt (1-d)
  have hb := (angle_fraction u v).1
  have hd₁ : d ≤ 1/4 := (pairShape_bounds hb).2
  have ha : 0 < a := mul_pos charge_hStar_pos (Real.sqrt_pos.mpr (by linarith))
  have heq : smallAngularMultiplier A b =ᶠ[𝓝 x] fun y => A.u (a*Real.exp y)/(a*Real.exp y) :=
    smallAngularMultiplier_eq_charge_local A hb hx hx₁ hd
  rw [iteratedDeriv_orderedSG_exp_small A c hCharge k hx, norm_smul, Real.norm_eq_abs]
  have hderiv := ((EventuallyEq.refl (𝓝 x) Real.exp).mul heq).iteratedDeriv_eq k
  change iteratedDeriv k (fun y => Real.exp y * smallAngularMultiplier A b y) x =
    iteratedDeriv k (fun y => Real.exp y * (A.u (a*Real.exp y)/(a*Real.exp y))) x at hderiv
  rw [show ⟪u.val, v.val⟫_ℝ = b from rfl, hderiv]
  calc
    _ = |iteratedDeriv k (fun y => Real.exp y * (A.u (a*Real.exp y)/(a*Real.exp y))) x| *
        ((1 - ⟪v.val, u.val⟫_ℝ) * ‖mixedRestBornKernel c v u i j‖) := by ring
    _ ≤ (S * Real.exp x) * U := mul_le_mul (h a ha x) (hU' v u i j)
      (mul_nonneg (angularWeight_bounds v u).1 (norm_nonneg _)) (mul_nonneg hS (Real.exp_pos _).le)
    _ = _ := by ring

end QG.Scalar.Scattering
