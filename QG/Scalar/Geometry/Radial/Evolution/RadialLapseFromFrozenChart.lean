import QG.Scalar.Geometry.Radial.Evolution.RadialTemporalWeightBound
import QG.Scalar.Geometry.MassVariation.MixedCompactGraph

/-! The temporal lapse estimate from cross-date agreement in one
selected stationary chart. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The stationary order-six graph prices temporal lapse differences
if a centre path stays on the frozen chart at each base date. The
secant price is uniform in the original order-six energy norm on the
compact date set. -/
theorem radial_centre_lapse_temporal_rate_bound_of_frozen_chart
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {B : ℝ} (hB : 0 ≤ B)
    (hDate : ∀ t ∈ K, ∀ᶠ s in 𝓝 t, A.solve t (A.y s) = A.a s ∧
      xNorm 6 (A.y s - A.y t) ≤ B * |s - t|) :
    ∃ L ≥ (0 : ℝ), ∀ t ∈ K, ∀ x : Space3,
      |deriv (fun s => (A.a s).2.1 x) t| ≤ L := by
  obtain ⟨r, hr, C, hGraph⟩ := continuation_selected_mixed_compact A hK 0
  let D : ℝ := ‖dirichletValue 4‖ * (C : ℝ)
  refine ⟨D * B, by dsimp [D]; positivity, fun t ht x => ?_⟩
  obtain ⟨Z, _, _, _, _, hZ⟩ := hGraph ⟨t, ht⟩
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let F (s : ℝ) := (A.a s).2.1 x
  have hslope := (radial_centre_lapse_differentiable A t x).hasDerivAt.tendsto_slope.abs
  apply le_of_tendsto hslope
  have hNear : ∀ᶠ s in 𝓝 t, B * |s-t| < r := by
    have hcont : Continuous (fun s : ℝ => B * |s-t|) := by fun_prop
    exact hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hr)
  filter_upwards [(hDate t ht).filter_mono nhdsWithin_le_nhds,
    hNear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hsNear hsne
  have hst : s ≠ t := by simpa only [mem_compl_iff, mem_singleton_iff] using hsne
  let q : AuxiliarySlot := (true, none)
  let p := coordinates 6 (A.y s) - coordinates 6 (A.y t)
  obtain ⟨hEq, _, hBound⟩ := hZ (A.y s) (A.lift s).2.1 (hs.2.trans_lt hsNear)
  have hRead : F s - F t = dirichletValue 4 (Z p q) x := by
    have he := congrArg (fun a : Aux => auxiliarySlot a q x) (hEq.trans hs.1)
    rw [phaseSixAuxiliary_slot, nativeAuxiliaryIncrement_slot] at he
    change F t + dirichletValue 4 (Z p q) x = F s at he
    linarith
  have hNorm : |F s - F t| ≤ D * (B * |s - t|) := by
    rw [hRead, ← Real.norm_eq_abs]
    calc
      _ ≤ ‖dirichletValue 4 (Z p q)‖ := BoundedContinuousFunction.norm_coe_le_norm _ _
      _ ≤ ‖dirichletValue 4‖ * ‖Z p q‖ := (dirichletValue 4).le_opNorm _
      _ ≤ ‖dirichletValue 4‖ * ‖Z p‖ :=
        mul_le_mul_of_nonneg_left (norm_le_pi_norm (Z p) q) (ContinuousLinearMap.opNorm_nonneg _)
      _ ≤ D * xNorm 6 (A.y s - A.y t) := by
        simpa only [D, mul_assoc] using mul_le_mul_of_nonneg_left hBound (ContinuousLinearMap.opNorm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hs.2 hD
  change |slope F t s| ≤ _
  rw [slope, smul_eq_mul, abs_mul, abs_inv, mul_comm, ← div_eq_mul_inv,
    div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hst))]
  simpa only [vsub_eq_sub, mul_assoc] using hNorm

end QG.Scalar.Geometry.Dirichlet
