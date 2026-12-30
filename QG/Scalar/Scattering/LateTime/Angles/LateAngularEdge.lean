import QG.Scalar.Scattering.LateTime.Angles.LateLocalFactors

/-! Polynomial secants of the angular variables and signed cutoff. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private lateLocalScalar_deriv_const from QG.Scalar.Scattering.LateTime.Angles.LateLocalScalar

private theorem lateAngularEdge_logStep (A : CollisionData) :
    ∃ C ≥ (0 : ℝ), ∀ x y : ℝ, ‖A.χ (Real.exp x) - A.χ (Real.exp y)‖ ≤ C * ‖x - y‖ := by
  let f (x : ℝ) := A.χ (Real.exp x)
  have hf : ContDiff ℝ 1 f := (A.smooth 1).comp Real.contDiff_exp
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.log 2)).bddAbove_image
    hf.continuous_deriv_one.norm.continuousOn
  let C := max M 0
  have hC : 0 ≤ C := le_max_right _ _
  have hDeriv (x : ℝ) : ‖deriv f x‖ ≤ C := by
    by_cases hl : x < 0
    · have he : f =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [gt_mem_nhds hl] with y hy
        exact A.step.2.1 _ ((Real.exp_le_exp.mpr hy.le).trans_eq Real.exp_zero)
      rw [lateLocalScalar_deriv_const he, norm_zero]
      exact hC
    by_cases hr : Real.log 2 < x
    · have he : f =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [lt_mem_nhds hr] with y hy
        exact A.step.2.2 _ ((Real.exp_log (by norm_num : 0 < (2 : ℝ))).symm.le.trans
          (Real.exp_le_exp.mpr hy.le))
      rw [lateLocalScalar_deriv_const he, norm_zero]
      exact hC
    exact (hM (mem_image_of_mem _ (show x ∈ Icc (0 : ℝ) (Real.log 2) from
      ⟨le_of_not_gt hl, le_of_not_gt hr⟩))).trans (le_max_left _ _)
  refine ⟨C, hC, fun x y => ?_⟩
  exact Convex.norm_image_sub_le_of_norm_deriv_le (s := (univ : Set ℝ))
    (fun t _ => hf.differentiable one_ne_zero t) (fun t _ => hDeriv t)
    convex_univ (mem_univ y) (mem_univ x)

-- A smaller secant radius keeps the second argument on the positive side.
private theorem lateAngularEdge_congr {X : Type} [NormedAddCommGroup X] {S : ℝ → Set X}
    {u f g : ℝ → X → ℝ} (hu : LateLocal S u) (hFloor : LateFloor S u)
    (hf : LateLocal S f) (he : ∀ η x, 0 < u η x → f η x = g η x) : LateLocal S g := by
  obtain ⟨a, ha⟩ := hu.grow
  obtain ⟨b, hb⟩ := hFloor.grow
  obtain ⟨k, hk⟩ := hf.grow
  let n := max a b
  let m := n + n + k + 1
  refine ⟨m, ?_⟩
  filter_upwards [ha n (le_max_left _ _), hb n (le_max_right _ _), hk m (by dsimp only [m]; omega),
    Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with η hLocal hLower hSec hη x hx y hy
  have hη₁ : η ≤ 1 := hη.2.trans (by norm_num)
  let p := η^n
  have hp : 0 < p := pow_pos hη.1 _
  have hxy : ‖x - y‖ ≤ η^n :=
    hy.trans (pow_le_pow_of_le_one hη.1.le hη₁ (by dsimp only [m]; omega))
  have hp₂ : p⁻¹ * η^m ≤ p / 2 := by
    calc
      _ ≤ p⁻¹ * η^(n+n+1) := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hη.1.le hη₁ (by dsimp only [m]; omega)) (inv_nonneg.mpr hp.le)
      _ = p * η := by
        rw [pow_succ, pow_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
      _ ≤ _ := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hη.2 hp.le
  have hux : p ≤ u η x := hLower x hx
  have hd : ‖u η x - u η y‖ ≤ p / 2 :=
    (hLocal x hx y hxy).diff.trans ((mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hp.le)).trans hp₂)
  have hside : u η x - u η y ≤ p / 2 :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hd)
  have huy : 0 < u η y := by linarith only [hside, hp, hux]
  simpa only [he η x (hp.trans_le hux), he η y huy] using hSec x hx y hy

theorem LateLocal.angular_edge {X : Type} [NormedAddCommGroup X] {S : ℝ → Set X}
    {ξ r : ℝ → X → ℝ} (A : CollisionData)
    (hξ : LateLocal S ξ) (hr : LateLocal S r)
    (hf : LateFloor S ξ) (hg : LateFloor S r) (hu : LateFloor S (fun ε x => 1-r ε x)) :
    let d := fun ε x => r ε x * (1-r ε x)
    let w := fun ε x => ξ ε x * Real.sqrt (1-d ε x)
    let v := fun ε x => d ε x / (1-d ε x) ^ (3/2 : ℝ)
    LateLocal S w ∧ LateFloor S w ∧
      LateLocal S (fun ε x => 4*w ε x/v ε x) ∧
      LateLocal S (fun ε x => edgeQ A.χ (w ε x) (v ε x)) := by
  intro d w v
  let a (η : ℝ) (x : X) := 1 - d η x
  let s (η : ℝ) (x : X) := Real.sqrt (a η x)
  have hd : LateLocal S d := hr.mul ((const (1 : ℝ)).sub hr)
  have hdFloor : LateFloor S d := hg.mul hu
  have ha (η : ℝ) (x : X) : (3 / 4 : ℝ) ≤ a η x := by
    dsimp only [a, d]
    nlinarith only [sq_nonneg (r η x - 1 / 2)]
  have haFloor : LateFloor S a :=
    (LateFloor.const (by norm_num : (0 : ℝ) < 3 / 4)).mono fun η x _ => ha η x
  have hs : LateLocal S s := ((const (1 : ℝ)).sub hd).sqrt haFloor
  have hsFloor : LateFloor S s := haFloor.sqrt
  have hw : LateLocal S w := hξ.mul hs
  have hwFloor : LateFloor S w := hf.mul hsFloor
  have hvEq : v = fun η x => d η x / (s η x)^3 := by
    funext η x
    change d η x / (a η x)^(3 / 2 : ℝ) = _
    rw [Real.rpow_div_two_eq_sqrt 3 ((by norm_num : (0 : ℝ) ≤ 3 / 4).trans (ha η x)),
      Real.rpow_ofNat]
  have hv : LateLocal S v := by
    rw [hvEq]
    exact hd.div (hs.pow 3) (hsFloor.pow 3)
  have hvFloor : LateFloor S v := by
    rw [hvEq]
    exact hdFloor.div (hsFloor.pow 3) (hs.pow 3)
  refine ⟨hw, hwFloor, ((const (4 : ℝ)).mul hw).div hv hvFloor, ?_⟩

  let j (η : ℝ) (x : X) := Real.log (1 / w η x)
  have hj : LateLocal S j := by
    simpa only [j, one_div, Real.log_inv] using (hw.log hwFloor).neg
  have hl : LateLocal S (fun η x => Real.log (v η x)) := hv.log hvFloor
  have hStep := lateAngularEdge_logStep A
  have hLong := (hl.add (hj.pow 2)).comp (fun x => A.χ (Real.exp x)) hStep
  have hShort := (((hl.add ((const (2 : ℝ)).mul (hj.pow 2))).sub hj).sub
    (const (chiConstant A.χ))).comp (fun x => A.χ (Real.exp x)) hStep
  apply lateAngularEdge_congr hv hvFloor (((const (2 : ℝ)).mul hLong).sub hShort)
  intro η x hvPos
  have hExp (t : ℝ) : Real.exp (Real.log (v η x) - t) = v η x / Real.exp t := by
    rw [Real.exp_sub, Real.exp_log hvPos]
  change 2 * A.χ (Real.exp (Real.log (v η x) + j η x^2)) -
    A.χ (Real.exp (Real.log (v η x) + 2 * j η x^2 - j η x - chiConstant A.χ)) =
    edgeQ A.χ (w η x) (v η x)
  rw [show Real.log (v η x) + j η x^2 = Real.log (v η x) - (-j η x^2) by ring,
    show Real.log (v η x) + 2 * j η x^2 - j η x - chiConstant A.χ =
      Real.log (v η x) - (-2 * j η x^2 + j η x + chiConstant A.χ) by ring,
    hExp, hExp, edgeQ]

end QG.Scalar.Scattering
