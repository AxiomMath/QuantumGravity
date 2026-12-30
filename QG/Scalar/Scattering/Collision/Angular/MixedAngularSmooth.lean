import QG.Scalar.Scattering.Collision.Angular.AngularEdgeJets
import QG.Scalar.Scattering.Collision.Generators.SolvedChargeMoments
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornKernel

/-! Smoothness of the exact isolated mixed angular entries. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private charge_hStar_pos from QG.Scalar.Scattering.Collision.Angular.ChargeFixedPoint

private theorem pairShape_bounds {b : ℝ} (hb : |b| ≤ 1) :
    let r := (1-b)/2
    0 ≤ r*(1-r) ∧ r*(1-r) ≤ 1/4 := by
  intro r
  have hr₀ : 0 ≤ r := by dsimp [r]; linarith [(abs_le.mp hb).2]
  have hr₁ : r ≤ 1 := by dsimp [r]; linarith [(abs_le.mp hb).1]
  exact ⟨mul_nonneg hr₀ (sub_nonneg.mpr hr₁), by nlinarith [sq_nonneg (r-1/2)]⟩

private theorem contDiff_dividedCharge_scaled_exp (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (k : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ContDiff ℝ k (fun x => A.u (a * Real.exp x) / (a * Real.exp x)) := by
  rcases eq_or_lt_of_le ha with h | h
  · simp [← h]
    exact contDiff_const
  exact ((contDiffOn_solvedOrderedCharge A c hCharge k).2).comp_contDiff
    (contDiff_const.mul (Real.contDiff_exp.of_le le_top))
    (fun x => mul_pos h (Real.exp_pos x))

private theorem contDiff_pairChargeMultiplier_exp (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (k : ℕ) {b : ℝ} (hb : |b| ≤ 1) :
    ContDiff ℝ k (fun x => pairChargeMultiplier A (Real.exp x) b) := by
  let r := (1-b)/2
  let d := r*(1-r)
  let ℓ := Real.sqrt (1-d)
  let v := d/(1-d)^(3/2 : ℝ)
  have hd : 0 ≤ d ∧ d ≤ 1/4 := pairShape_bounds hb
  have hℓ : 0 < ℓ := Real.sqrt_pos.mpr (by linarith [hd.2])
  have hv : 0 ≤ v := div_nonneg hd.1 (Real.rpow_nonneg (by linarith [hd.2]) _)
  let w (x : ℝ) := ℓ * Real.exp x
  let α (x : ℝ) := A.zeta (w x / A.edge)
  let Q (x : ℝ) := edgeQ A.χ (w x) v
  let f (x : ℝ) := A.u ((hStar*ℓ) * Real.exp x) / ((hStar*ℓ) * Real.exp x)
  let g (x : ℝ) := A.u ((4*ℓ/v) * Real.exp x) / ((4*ℓ/v) * Real.exp x)
  have heq : (fun x => pairChargeMultiplier A (Real.exp x) b) =
      fun x => α x * Q x * f x + (1-α x)*g x := by
    funext x
    unfold pairChargeMultiplier
    dsimp only
    change A.zeta (Real.exp x * ℓ / A.edge) *
      (if Real.exp x * ℓ ≤ A.edge then edgeQ A.χ (Real.exp x * ℓ) v else 0) *
      (A.u (hStar * (Real.exp x * ℓ)) / (hStar * (Real.exp x * ℓ))) +
      (1 - A.zeta (Real.exp x * ℓ / A.edge)) *
        (A.u (4 * (Real.exp x * ℓ) / v) / (4 * (Real.exp x * ℓ) / v)) = _
    rw [zeta_mul_signed_edge_eq]
    simp only [α, w, Q, f, g]
    rw [mul_comm (Real.exp x) ℓ]
    rw [show hStar * (ℓ * Real.exp x) = hStar * ℓ * Real.exp x by ring,
      show 4 * (ℓ * Real.exp x) / v = 4 * ℓ / v * Real.exp x by ring]
  have hα : ContDiff ℝ k α := by
    unfold α CollisionData.zeta
    exact contDiff_const.sub ((A.smooth k).comp
      (contDiff_const.mul ((contDiff_const.mul (Real.contDiff_exp.of_le le_top)).div_const _)))
  have hQ : ContDiff ℝ k Q := by
    have hShift : Q = fun x => edgeQ A.χ (Real.exp (Real.log ℓ + x)) v := by
      funext x
      simp [Q, w, Real.exp_add, Real.exp_log hℓ]
    rw [hShift]
    exact ((exists_iteratedDeriv_edgeQ_exp_le A k).1 v).comp (contDiff_const.add contDiff_id)
  have hf : ContDiff ℝ k f := contDiff_dividedCharge_scaled_exp A c hCharge k
    (mul_nonneg charge_hStar_pos.le hℓ.le)
  have hg : ContDiff ℝ k g := contDiff_dividedCharge_scaled_exp A c hCharge k
    (div_nonneg (mul_nonneg (by norm_num) hℓ.le) hv)
  rw [heq]
  exact ((hα.mul hQ).mul hf).add ((contDiff_const.sub hα).mul hg)

/-- The exact unadjusted mixed angular kernel is smooth at every positive
rest mass in logarithmic coordinates, for every pair of directions and
every Cartesian spin slot. -/
theorem contDiff_orderedSG_exp (c : Constants) (A : CollisionData)
    (hCharge : OrderedChargeEquation c A) (k : ℕ) (v u : Angle) (i j : Hel) :
    ContDiff ℝ k (fun x => orderedSG c A (Real.exp x) v u i j) := by
  let b := ⟪u.val, v.val⟫_ℝ
  have hkernel (x : ℝ) : orderedSG c A (Real.exp x) v u i j =
      (Real.exp x * pairChargeMultiplier A (Real.exp x) b) • mixedRestBornKernel c v u i j := by
    rw [orderedSG_reduction c A _ (Real.exp_pos _) v u i j,
      mixedRestTree_eq_massParameter_smul c (Real.exp_pos x) v u i j]
    change (Real.exp x • mixedRestBornKernel c v u i j) *
      (pairChargeMultiplier A (Real.exp x) b : ℂ) = _
    simp only [Complex.real_smul, Complex.ofReal_mul]
    ring
  simp_rw [hkernel]
  exact ((Real.contDiff_exp.of_le le_top).mul
    (contDiff_pairChargeMultiplier_exp A c hCharge k (angle_fraction u v).1)).smul
      contDiff_const

/-- A smooth scalar trial profile induces smooth entries of the exact
isolated rest-frame angular generator. -/
theorem contDiff_trialMixedRestAngularKernel_exp (c : Constants) (A : CollisionData)
    (hCharge : OrderedChargeEquation c A) (k : ℕ) (β : ℝ → ℝ)
    (hβ : ContDiff ℝ k (fun x => β (Real.exp x))) (v u : Angle) (i j : Hel) :
    ContDiff ℝ k (fun x => trialMixedRestAngularKernel A c β
      (fixedTotalMixedRestCentre c (Real.exp x) (Real.exp_pos x)) v u i j) := by
  simp_rw [trialMixedRestAngularKernel_restCentre_apply A c β (Real.exp_pos _) v u i j]
  exact (contDiff_orderedSG_exp c A hCharge k v u i j).add
    (((Real.contDiff_exp.of_le le_top).mul hβ).smul contDiff_const)

end QG.Scalar.Scattering
