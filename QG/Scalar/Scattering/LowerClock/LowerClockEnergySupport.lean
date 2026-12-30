import QG.Scalar.Scattering.LowerClock.LowerClockInsertionGraph
import QG.Scalar.Scattering.Radial.RadialTranslateComposition
import QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits
import QG.Spectral.Powers

/-! The physical lower interval controls the comparison at every energy order. -/

noncomputable section
open Filter MeasureTheory Set ContinuousLinearMap
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.RadialGroup
open Canonical.LowerClock (low gate)

open private power_graph_of_projection bandSymbol_bound from QG.Scalar.Scattering.Delay.DelayGraphLimits
open private fockEnergy_nonnegative from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits
open private graph_add from QG.Scalar.Scattering.Radial.RadialTranslateComposition

variable {c : Constants} {x : Realized c} {B : ℝ}

private theorem norm_le_energyPower {q : ℝ} (hq : 0 ≤ q) {v w : x.H.E}
    (h : Graph (x.F.energy.power q) v w) : ‖v‖ ≤ ‖w‖ := by
  have hdom : ∀ᵐ e ∂x.F.energy.law v, ‖(1 : ℝ → ℂ) e‖ ≤ 1 * ‖QG.Spectral.powerSymbol q e‖ := by
    filter_upwards [positiveAE (fockEnergy_nonnegative x.F) v] with e he
    simp only [Pi.one_apply, norm_one, one_mul, QG.Spectral.powerSymbol, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + e) _)]
    exact Real.one_le_rpow (by linarith) hq
  obtain ⟨z, hz, hzb⟩ := QG.Spectral.graphOfDomination bbOne.1 (QG.Spectral.powerMeas q)
    h zero_le_one hdom
  rw [QG.Spectral.graphUnique hz (QG.Spectral.graphOne x.F.energy v), one_mul] at hzb
  exact hzb

/-- Changes supported in the lower physical energy interval preserve each
positive energy graph, with a uniform bound for the translated family. -/
theorem lowerClock_uniformTranslateGraphBound (hB : 0 ≤ B) (U : Unitary x.H x.H)
    (hU : ∀ v, low x B (U v - v) = U v - v) (out : Bool) :
    UniformTranslateGraphBound x U out := by
  apply uniformTranslateGraphBound_of_graphBound U _ out
  intro q hq
  let C := (1+B) ^ max q 0
  have hC : 0 ≤ C := Real.rpow_nonneg (by linarith) _
  obtain ⟨J, hJ, hgraph⟩ := power_graph_of_projection x.F.energy
    (S := Ioo 0 B) measurableSet_Ioo (p := q) hC
    (fun e he => bandSymbol_bound (show e ∈ Icc 0 B from ⟨he.1.le, he.2.le⟩))
  refine ⟨1 + 2 * C, by positivity, fun v w hw => ?_⟩
  let D := U v - v
  have hD := hgraph D
  change Graph (x.F.energy.power q) (low x B D) (J D) at hD
  rw [hU v] at hD
  have hv := norm_le_energyPower hq.le hw
  refine ⟨J D + w, ?_, ?_⟩
  · simpa only [D, sub_add_cancel] using graph_add hD hw
  · calc
      _ ≤ ‖J D‖ + ‖w‖ := norm_add_le _ _
      _ ≤ C * ‖D‖ + ‖w‖ := add_le_add (J.le_of_opNorm_le hJ _) le_rfl
      _ ≤ C * (‖U v‖ + ‖v‖) + ‖w‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hC) le_rfl
      _ ≤ C * (‖w‖ + ‖w‖) + ‖w‖ := by
        rw [U.norm_map]
        exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hv hv) hC) le_rfl
      _ = _ := by ring

theorem lowerClock_displacement_symm (U : Unitary x.H x.H)
    (hU : ∀ v, low x B (U v - v) = U v - v) (v : x.H.E) :
    low x B (U.symm v - v) = U.symm v - v := by
  have h := hU (U.symm v)
  rw [U.apply_symm_apply] at h
  rw [← neg_sub v (U.symm v), map_neg, h]

/-- A unitary whose displacement lies in the lower interval fixes the
orthogonal energy complement pointwise. -/
theorem lowerClock_fixes_outside (U : Unitary x.H x.H)
    (hU : ∀ v, low x B (U v - v) = U v - v) (v : x.H.E) :
    let z := x.F.energy.P (Ioo 0 B)ᶜ v
    U z = z := by
  let P := low x B
  let z := x.F.energy.P (Ioo 0 B)ᶜ v
  let d := U z - z
  have hz : P z = 0 := by
    change (x.F.energy.P (Ioo 0 B) * x.F.energy.P (Ioo 0 B)ᶜ) v = 0
    rw [← x.F.energy.inter _ _ measurableSet_Ioo measurableSet_Ioo.compl,
      inter_compl_self]
    exact (lawZero x.F.energy MeasurableSet.empty v).mp measure_empty
  have hP : P.adjoint = P := x.F.energy.symm _ measurableSet_Ioo
  have ho : ⟪z,d⟫_ℂ = 0 := by
    calc
      _ = ⟪z,P d⟫_ℂ := congrArg (inner ℂ z) (hU z).symm
      _ = ⟪P z,d⟫_ℂ := by rw [← P.adjoint_inner_left, hP]
      _ = 0 := by rw [hz, inner_zero_left]
  have hn := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero z d ho
  rw [show z + d = U z by dsimp [d]; abel, U.norm_map] at hn
  have hd : d = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg d])
  exact sub_eq_zero.mp hd

end QG.Scalar.Scattering
