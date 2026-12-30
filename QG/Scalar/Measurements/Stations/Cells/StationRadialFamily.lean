import QG.Scalar.Measurements.Stations.Cells.StationRadialResolvent
import Mathlib.Topology.MetricSpace.Contracting

/-! Translation covariance and preservation of a vanishing set for the radial family. -/

open Filter Function Set
open scoped BoundedContinuousFunction ContDiff NNReal Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The weighted radial solution family commutes with time translation. Its time-zero
member vanishes on each set preserved by the affine fixed-point map. -/
theorem stationRadialFamily {d : ℕ}
    (A : ((ℝ × ℝ) →ᵇ ℝ) →L[ℝ] ((ℝ × ℝ) →ᵇ ℝ))
    (f q : ℝ → ((ℝ × ℝ) →ᵇ ℝ)) (hf : ContDiff ℝ (↑d : WithTop ℕ∞) f)
    (hq : ContDiff ℝ (↑d : WithTop ℕ∞) q) (h : ∀ s, ‖q s‖ * ‖A‖ < 1)
    (hf' : ∀ s p, f s p = f 0 (p.1+s,p.2)) (hq' : ∀ s p, q s p = q 0 (p.1+s,p.2))
    (hA : ∀ s : ℝ, ∀ g k : (ℝ × ℝ) →ᵇ ℝ,
      (∀ p, g p = k (p.1+s,p.2)) → ∀ p, A g p = A k (p.1+s,p.2))
    (S : Set (ℝ × ℝ)) (hS : ∀ p ∈ S, f 0 p = 0)
    (hAS : ∀ g : (ℝ × ℝ) →ᵇ ℝ, (∀ p ∈ S, g p = 0) → ∀ p ∈ S, A g p = 0) :
    ∃ z : ℝ → ((ℝ × ℝ) →ᵇ ℝ), ContDiff ℝ (↑d : WithTop ℕ∞) z ∧
      z 0 = f 0 - q 0 * A (z 0) ∧ (∀ s p, z s p = z 0 (p.1+s,p.2)) ∧
      (∀ p ∈ S, z 0 p = 0) := by
  obtain ⟨z, hz, hfixed⟩ := stationRadialResolvent A f q hf hq h
  have heq (s : ℝ) : z s = f s - q s * A (z s) := (hfixed s (z s)).mp rfl
  refine ⟨z, hz, heq 0, ?_, ?_⟩
  · intro s p
    let w := (z 0).compContinuous ⟨fun x : ℝ × ℝ => (x.1+s,x.2), by fun_prop⟩
    have hw (x : ℝ × ℝ) : w x = z 0 (x.1+s,x.2) := rfl
    have hwEq : w = f s - q s * A w := by
      ext x
      have hzero := congrArg (fun g : (ℝ × ℝ) →ᵇ ℝ => g (x.1+s,x.2)) (heq 0)
      change w x = f s x - q s x * A w x
      rw [hw x, hf' s x, hq' s x, hA s w (z 0) hw x]
      exact hzero
    rw [← (hfixed s w).mpr hwEq, hw]
  · let X := (ℝ × ℝ) →ᵇ ℝ
    let F (g : X) := f 0 - q 0 * A g
    let C : ℝ≥0 := ‖q 0‖₊ * ‖A‖₊
    have hC : C < 1 := by
      exact_mod_cast h 0
    have hcontract : ContractingWith C F := by
      refine ⟨hC, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      rw [dist_eq_norm, dist_eq_norm]
      change ‖(f 0 - q 0 * A x) - (f 0 - q 0 * A y)‖ ≤ (‖q 0‖ * ‖A‖) * ‖x-y‖
      rw [sub_sub_sub_cancel_left, ← mul_sub, ← map_sub]
      calc
        ‖q 0 * A (y-x)‖ ≤ ‖q 0‖ * (‖A‖ * ‖y-x‖) :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _))
        _ = _ := by rw [norm_sub_rev y x, mul_assoc]
    let D : Set X := ⋂ p ∈ S, {g : X | g p = 0}
    have hDmem {g : X} : g ∈ D ↔ ∀ p ∈ S, g p = 0 := by
      simp only [D, mem_iInter, mem_ofPred_eq]
    have hD : IsClosed D :=
      isClosed_biInter fun p _ => isClosed_eq (BoundedContinuousFunction.lipschitz_eval_const p).continuous
        continuous_const
    have hmap : MapsTo F D D := by
      intro g hg
      apply hDmem.mpr
      intro p hp
      change f 0 p - q 0 p * A g p = 0
      rw [hS p hp, hAS g (hDmem.mp hg) p hp, mul_zero, sub_zero]
    have hzero : (0 : X) ∈ D := hDmem.mpr fun _ _ => rfl
    have hzfixed : IsFixedPt F (z 0) := (heq 0).symm
    have ht : Tendsto (fun n : ℕ => F^[n] 0) atTop (𝓝 (z 0)) := by
      rw [hcontract.fixedPoint_unique hzfixed]
      exact hcontract.tendsto_iterate_fixedPoint 0
    exact hDmem.mp (hD.mem_of_tendsto ht (Eventually.of_forall fun n => hmap.iterate n hzero))


end QG.Scalar.Measurements.Stations
