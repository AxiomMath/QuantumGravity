import QG.Scalar.Scattering.Collision.Occupation.MarkedRestCoarea
import QG.Scalar.Scattering.Trees.Vertices.TreeScale
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv

/-! Positive radial variation on the fixed unit-rest shapes. -/

noncomputable section
open Set
open scoped ContDiff InnerProductSpace ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private theorem unitDirection_pos_smul (m : ℝ) (hm : 0 < m) (v : Space3) :
    unitDirection (m • v) = unitDirection v := by
  unfold unitDirection
  rw [norm_smul, Real.norm_of_nonneg hm.le, mul_inv, smul_smul]
  congr 1
  rw [mul_comm m⁻¹, mul_assoc, inv_mul_cancel₀ hm.ne', mul_one]

/-- The rest cutoff evaluated on unit-mass shell data. Only the explicit
ceiling, soft ratios and logarithmic angular allowance depend on mass. -/
def markedRadialWindow (A : CollisionData) (c : Constants) (p : Shell 2) (q : Shell 3)
    (a : Fin 3) (m : ℝ) : ℝ :=
  let z := c.vertex * m
  let ρ := ‖q a‖
  let angular := fun v u : Space3 =>
    A.χ ((1 + Real.log (1 / z)) * (1 - ⟪unitDirection v, unitDirection u⟫_ℝ))
  let hard := fun v : Space3 => A.χ (12 * ‖v‖ - 2)
  A.zeta (z / A.Rs) * A.χ (ρ / z^6) * A.χ (z^4 / ρ) *
    (∏ i, hard (p i) * angular (q a) (p i)) *
    ∏ j ∈ Finset.univ.erase a, hard (q j) * angular (q a) (q j) * ∏ i, angular (p i) (q j)

theorem markedWindow_rest_dilate (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (hp : total p = (1, 0)) {m : ℝ} (hm : 0 < m) :
    markedWindow A c (m • p) (m • q) a = markedRadialWindow A c p q a m := by
  have htp : total (m • p) = (m, 0) := by
    rw [total_smul _ hm.le, hp]
    simp
  have hρ : -minkowski (m, 0) (nullVec (m • q a)) / m^2 = ‖q a‖ := by
    simp only [minkowski, inner_zero_left, add_zero, nullVec, norm_smul,
      Real.norm_of_nonneg hm.le]
    field_simp
  have he (v : Space3) : 12 * (nullVec (m • v)).1 / m - 2 = 12 * ‖v‖ - 2 := by
    simp only [nullVec, norm_smul, Real.norm_of_nonneg hm.le]
    field_simp
  unfold markedWindow markedRadialWindow
  simp only [htp, invariantMass_rest m hm.le, rest_at_rest m hm, Pi.smul_apply,
    hρ, he, show ∀ v : Space3, (nullVec v).2 = v from fun _ => rfl, unitDirection_pos_smul m hm]

/-- A dilation through a fixed pair and triple shape is smooth at every
positive mass, including shapes on which a marked window is zero. -/
theorem contDiffAt_markedRadialWindow (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (n : ℕ) {m : ℝ} (hm : 0 < m) :
    ContDiffAt ℝ n (markedRadialWindow A c p q a) m := by
  have hχ : ∀ x : ℝ, ContDiffAt ℝ n A.χ x := fun _ => (A.smooth n).contDiffAt
  let z (s : ℝ) := c.vertex * s
  have hz : ContDiffAt ℝ n z m := contDiffAt_const.mul contDiffAt_id
  have hz₀ : z m ≠ 0 := (mul_pos (vertex_pos c) hm).ne'
  have hlog : ContDiffAt ℝ n (fun s => 1 + Real.log (1 / z s)) m :=
    contDiffAt_const.add ((contDiffAt_const.div hz hz₀).log (div_ne_zero one_ne_zero hz₀))
  have hangular (v u : Space3) : ContDiffAt ℝ n
      (fun s => A.χ ((1 + Real.log (1 / z s)) * (1 - ⟪unitDirection v, unitDirection u⟫_ℝ))) m :=
    (hχ _).comp m (hlog.mul contDiffAt_const)
  have hzeta : ContDiffAt ℝ n (fun s => A.zeta (z s / A.Rs)) m := by
    unfold CollisionData.zeta
    exact contDiffAt_const.sub ((hχ _).comp m (contDiffAt_const.mul (hz.div_const _)))
  have hlo : ContDiffAt ℝ n (fun s => A.χ (‖q a‖ / z s ^ 6)) m :=
    (hχ _).comp m (contDiffAt_const.div (hz.pow 6) (pow_ne_zero _ hz₀))
  have hhi : ContDiffAt ℝ n (fun s => A.χ (z s ^ 4 / ‖q a‖)) m :=
    (hχ _).comp m ((hz.pow 4).div_const _)
  unfold markedRadialWindow
  refine (((hzeta.mul hlo).mul hhi).mul (contDiffAt_prod fun i _ => ?_)).mul
    (contDiffAt_prod fun j _ => ?_)
  · exact contDiffAt_const.mul (hangular _ _)
  · exact (contDiffAt_const.mul (hangular _ _)).mul (contDiffAt_prod fun i _ => hangular _ _)

/-- Along positive rest masses the actual added marked slot is smooth.
Exact degree-two dilation removes all radial variation from the tree
apart from the explicit factor (m^2). -/
theorem contDiffAt_addedMarkSlot_rest_dilate (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3)
    (hp : total p = (1, 0)) (n : ℕ) {m : ℝ} (hm : 0 < m) :
    ContDiffAt ℝ n (fun s => addedMarkSlot A c (s • p) (s • q) a i j) m := by
  by_cases hs : allScalar i ∧ (∀ b ≠ a, j b = sc)
  · cases hj : j a <;> simp only [addedMarkSlot, hj, ite_eq_left hs, contDiffAt_const]
  cases hj : j a with
  | inr t => simp [addedMarkSlot, hj, contDiffAt_const]
  | inl t =>
    let f (s : ℝ) :=
      (markedRadialWindow A c p q a s : ℂ) * (s^2 • treeEntry c p q i j) / Real.sqrt 12
    have hf : ContDiffAt ℝ n f m := by
      have hw := contDiffAt_markedRadialWindow A c p q a n hm
      have hc : ContDiffAt ℝ n Complex.ofReal (markedRadialWindow A c p q a m) :=
        Complex.ofRealCLM.contDiff.contDiffAt
      exact ((hc.comp m hw).mul ((contDiffAt_id.pow 2).smul contDiffAt_const)).div_const _
    apply hf.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hm] with s hs'
    have hpos : 0 < s := hs'
    rw [addedMarkSlot, hj, ite_eq_right hs, markedWindow_rest_dilate A c p q a hp hpos,
      treeEntry_dilate c s hpos]

end QG.Scalar.Scattering
