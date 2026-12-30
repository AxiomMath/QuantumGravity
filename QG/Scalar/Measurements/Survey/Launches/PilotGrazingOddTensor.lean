import QG.Scalar.Measurements.Survey.Apparatus.PilotOddCartesian

/-! The radial constraint for the cubic grazing tensor on the full physical space. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory.NativePilotAdmission
open scoped ContDiff

set_option autoImplicit false

structure PilotGrazingOddTensor (H : Axis → Axis → Space3 → ℂ) : Prop where
  smooth : ∀ i j, ContDiff ℝ ∞ (H i j)
  symm : ∀ i j, H i j = H j i
  trace : ∀ x, (∑ i : Axis, H i i x) = 0
  div : ∀ j x, (∑ i : Axis, grazingD i (H i j) x) = 0
  radial : ∀ x : Space3, (∑ i : Axis, ∑ j : Axis, (x i:ℂ) * (x j:ℂ) * H i j x) = 0

theorem pilotGrazingOddTensor {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f) :
    PilotGrazingOddTensor (fun i j => grazingPolynomialTensor i j f) := by
  refine ⟨?_, fun i j => grazingPolynomialTensor_symm i j f, grazingPolynomialTensor_trace hf,
    grazingPolynomialTensor_div hf, ?_⟩
  · intro i j
    unfold grazingPolynomialTensor
    fun_prop
  intro x
  let B (i : Axis) := grazingAngular i (grazingEulerShift f)
  let A (i : Axis) := grazingAngular i (grazingLaplace f)
  have hB (i : Axis) : ContDiff ℝ ∞ (B i) := grazingAngular_smooth (grazingEulerShift_smooth hf) i
  have hRadialB (y : Space3) : (∑ j : Axis, grazingCoordinate j y * B j y) = 0 :=
    grazingAngular_radial_zero (grazingEulerShift f) y
  have hRadialA : (∑ j : Axis, grazingCoordinate j x * A j x) = 0 :=
    grazingAngular_radial_zero (grazingLaplace f) x
  have hD (i : Axis) : (∑ j : Axis, grazingCoordinate j x * grazingD i (B j) x) = -B i x := by
    have h := congrFun (congrArg (grazingD i) (funext hRadialB)) x
    rw [grazingD_const, grazingD_sum _ _ _ (fun j _ => (grazingCoordinate_smooth j).mul (hB j))] at h
    simp_rw [grazingD_mul _ (grazingCoordinate_smooth _) (hB _), grazingD_coordinate,
      Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact eq_neg_of_add_eq_zero_left h
  calc
    _ = 2 * (∑ i : Axis, grazingCoordinate i x *
        (∑ j : Axis, grazingCoordinate j x * grazingD i (B j) x)) -
        2 * (∑ i : Axis, grazingCoordinate i x * grazingCoordinate i x) *
          (∑ j : Axis, grazingCoordinate j x * A j x) := by
      simp only [Fin.sum_univ_three, grazingPolynomialTensor, grazingCoordinate, B, A]
      ring
    _ = 0 := by
      simp_rw [hD, mul_neg, Finset.sum_neg_distrib, hRadialB, hRadialA, neg_zero, mul_zero, sub_zero]

theorem PilotGrazingOddTensor.sub {H G : Axis → Axis → Space3 → ℂ}
    (h : PilotGrazingOddTensor H) (g : PilotGrazingOddTensor G) :
    PilotGrazingOddTensor (fun i j x => H i j x - G i j x) := by
  refine ⟨fun i j => (h.smooth i j).sub (g.smooth i j), ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [h.symm i j, g.symm i j]
  · intro x
    simp only [Finset.sum_sub_distrib, h.trace, g.trace, sub_zero]
  · intro j x
    simp only [grazingD_sub _ (h.smooth _ _) (g.smooth _ _), Finset.sum_sub_distrib,
      h.div, g.div, sub_zero]
  · intro x
    simp only [mul_sub, Finset.sum_sub_distrib, h.radial, g.radial, sub_zero]

theorem PilotGrazingOddTensor.mul {H : Axis → Axis → Space3 → ℂ}
    (h : PilotGrazingOddTensor H) (z : ℂ) :
    PilotGrazingOddTensor (fun i j x => z * H i j x) := by
  refine ⟨fun i j => contDiff_const.mul (h.smooth i j), ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [h.symm i j]
  · intro x
    simp only [← Finset.mul_sum, h.trace, mul_zero]
  · intro j x
    simp only [grazingD_mul _ contDiff_const (h.smooth _ _), grazingD_const, mul_zero, add_zero,
      ← Finset.mul_sum, h.div]
  · intro x
    simp_rw [mul_left_comm _ z, ← Finset.mul_sum, h.radial, mul_zero]

end QG.Scalar.Measurements.Stations
