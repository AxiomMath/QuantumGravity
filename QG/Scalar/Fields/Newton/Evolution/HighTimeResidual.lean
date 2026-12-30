import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadSequence

/-! A free-energy graph bound for the residual in the raw time insertion. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- The radial insertion, scalar part, first generator and quadratic remainder
give a polynomial bound in the same free-energy graph at each fixed order. -/
theorem high_time_residual {c : Constants} {L R D : ℕ → ℝ} {v w : ℕ → completedHilbert.E}
    (hL : Tendsto L atTop atTop) (hv : BroadInputs (base c) L R D v)
    (hw : BroadInputs (base c) L R (fun n => L n^(-1+1/64:ℝ)*R n*D n) w) (m : ℕ) :
    ∀ᶠ n in atTop, ∀ {a : ℝ} {err p : completedHilbert.E}, |a| ≤ L n →
      (base c).F.energy.graphBound m err ((L n)^(4*(2*m+1))*D n) →
      (base c).F.energy.graphBound m p ((L n)^(m+4)*D n) →
      (base c).F.energy.graphBound m (err - ((L n*a) • v n + (p+w n)))
        ((L n)^(4*(2*m+1)+2)*D n) := by
  let E := (completedSectors.fock c.hbar).energy
  let b := 4*(2*m+1)
  filter_upwards [hL.eventually_ge_atTop 3, hv.1, hv.2 m, hw.2 m]
    with n hLarge hRange hvTop hwTop
  intro a err p ha hErr hP
  let P := (L n)^b * D n
  have hLone : 1 ≤ L n := (by norm_num : (1:ℝ) ≤ 3).trans hLarge
  have hL₀ := zero_le_one.trans hLone
  have hD := (norm_nonneg _).trans hRange.2.2
  have hP₀ : 0 ≤ P := mul_nonneg (pow_nonneg hL₀ _) hD
  have hR := zero_le_one.trans hRange.1
  have hRL : R n ≤ L n := calc
    _ ≤ (L n)^(41/100:ℝ) := hRange.2.1
    _ ≤ (L n)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hLone (by norm_num)
    _ = _ := Real.rpow_one _
  have hRPow : (R n)^m ≤ (L n)^m := pow_le_pow_left₀ hR hRL m
  have hSmall : (L n)^(-1+1/64:ℝ) ≤ 1 := calc
    _ ≤ (L n)^(0:ℝ) := Real.rpow_le_rpow_of_exponent_le hLone (by norm_num)
    _ = _ := Real.rpow_zero _
  have hPow (i : ℕ) (hi : i ≤ b) : (L n)^i * D n ≤ P :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hLone hi) hD
  change E.graphBound m (v n) (2 * D n * (R n)^m) at hvTop
  change E.graphBound m (w n) (2 * ((L n)^(-1+1/64:ℝ)*R n*D n) * (R n)^m) at hwTop
  change E.graphBound m err P at hErr
  change E.graphBound m p ((L n)^(m+4)*D n) at hP
  obtain ⟨y, hy, hyN⟩ := hvTop
  obtain ⟨z, hz, hzN⟩ := hwTop
  obtain ⟨e, he, heN⟩ := hErr
  obtain ⟨q, hq, hqN⟩ := hP
  let α : ℝ := L n*a
  have hα : |α| ≤ (L n)^2 := by
    dsimp only [α]
    rw [abs_mul, abs_of_nonneg hL₀, pow_two]
    exact mul_le_mul_of_nonneg_left ha hL₀
  have hScalar : Graph (E.power m) (α • v n) (α • y) := by
    have h := (E.power m).graph.smul_mem (α : ℂ) (graphMem.mp hy)
    simpa only [Complex.coe_smul] using (graphMem.mpr h :
      Graph (E.power m) ((α : ℂ) • v n) ((α : ℂ) • y))
  have hPair : Graph (E.power m) (p+w n) (q+z) :=
    graphMem.mpr ((E.power m).graph.add_mem (graphMem.mp hq) (graphMem.mp hz))
  have hSum : Graph (E.power m) (α • v n + (p+w n)) (α • y + (q+z)) :=
    graphMem.mpr ((E.power m).graph.add_mem (graphMem.mp hScalar) (graphMem.mp hPair))
  change E.graphBound m (err - (α • v n + (p+w n))) ((L n)^(b+2)*D n)
  refine ⟨e - (α • y + (q+z)), graphSub he hSum, ?_⟩
  have hScalarN : ‖α • y‖ ≤ 2 * P := calc
    _ = |α| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ (L n)^2 * (2 * D n * (L n)^m) :=
      mul_le_mul hα (hyN.trans (mul_le_mul_of_nonneg_left hRPow (by positivity)))
        (norm_nonneg _) (sq_nonneg _)
    _ = 2 * ((L n)^(m+2) * D n) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hPow (m+2) (by dsimp only [b]; omega)) (by norm_num)
  have hRemainderN : ‖z‖ ≤ 2 * P := calc
    _ ≤ 2 * ((L n)^(-1+1/64:ℝ)*R n*D n) * (R n)^m := hzN
    _ ≤ 2 * (1*L n*D n) * (L n)^m := by gcongr
    _ = 2 * ((L n)^(m+1) * D n) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hPow (m+1) (by dsimp only [b]; omega)) (by norm_num)
  have hFirstN : ‖q‖ ≤ P := hqN.trans (hPow (m+4) (by dsimp only [b]; omega))
  have hRoom : (6:ℝ) ≤ (L n)^2 :=
    (by norm_num : (6:ℝ) ≤ 3^2).trans (pow_le_pow_left₀ (by norm_num) hLarge 2)
  calc
    _ ≤ ‖e‖ + (‖α • y‖ + (‖q‖ + ‖z‖)) :=
      (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans
        (add_le_add le_rfl (norm_add_le _ _))))
    _ ≤ 6 * P := by linarith only [heN, hScalarN, hFirstN, hRemainderN]
    _ ≤ (L n)^2 * P := mul_le_mul_of_nonneg_right hRoom hP₀
    _ = _ := by rw [pow_add]; dsimp only [P]; ring

end QG.Scalar.Fields
