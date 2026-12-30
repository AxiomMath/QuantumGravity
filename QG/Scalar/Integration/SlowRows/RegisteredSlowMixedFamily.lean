import QG.Scalar.Integration.SlowRows.RegisteredSlowMixedKernel
import QG.Scalar.Integration.SlowRows.RegisteredSlowPriceAdd

/-! Keep the fixed laboratory shear on every maximum block. The same
mixed row works for every admissible choice of the corrected creation
term on this annulus. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields.OccupiedSandwich Scattering
open Scattering.RadialRegistration (base)
open private slowRaiseCap from QG.Scalar.Integration.SlowRows.RegisteredSlowRaise
open private radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

theorem SlowKernel.add {c : Constants} {lo hi C D : ℝ} {k p q : ℕ}
    {K L : Op completedHilbert} (hK : SlowKernel c lo hi C p k K) (hL : SlowKernel c lo hi D q k L)
    (hC : 0 ≤ C) (hD : 0 ≤ D) : SlowKernel c lo hi (C+D) (max p q) k (K+L) := by
  refine ⟨hK.bound.add hL.bound hC hD, hK.self.add hL.self, ?_, ?_⟩
  · intro M v
    rw [smul_add]
    let A := (Complex.I • K : Op completedHilbert)
    let B := (Complex.I • L : Op completedHilbert)
    change A (M.act (base c) v) + B (M.act (base c) v) = M.act (base c) (A v + B v)
    refine (congrArg₂ (· + ·) (hK.motion M v) (hL.motion M v)).trans ?_
    exact (congrArg₂ (· + ·) (M.realAction_apply (base c) (A v)).symm
      (M.realAction_apply (base c) (B v)).symm).trans
      ((map_add (M.realAction (base c)) (A v) (B v)).symm.trans
        (M.realAction_apply (base c) (A v + B v)))
  · intro n out P
    rw [add_mul]
    exact (hK.split n out).add (hL.split n out)

/-- The mixed part of each retained slow shell has its literal
two-sided count compressions and the exact post-cut action. -/
theorem slow_mixed_family (c : Constants) (cut : ShearCut) {lo hi : ℝ}
    (hlo : lo ≤ c.hbar / (2 * c.mass)) (hhi : 2 * c.hbar / c.mass ≤ hi) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ mixed : ℕ → Op completedHilbert,
      (∀ᶠ k in atTop,
        let P : ℕ → Op completedHilbert := fun n => (base c).F.number.P (Iic (n : ℝ))
        let Q := (slowAnnularCount c lo hi k).P (Iic (slowRaiseCap k))
        let R : ℕ → Op completedHilbert := canonicalCubicMixedRow (base c).F c cut k
        SlowKernel c lo hi C 1 k (mixed k) ∧
          (∀ n, P n * mixed k * P n = Q * R n * Q) ∧
          ∀ n, mixed k * P n = Q * R (n+1) * Q * P n) ∧
      ∀ {D : ℝ} {p : ℕ} (creation : ℕ → Op completedHilbert), 0 ≤ D →
        (∀ᶠ k in atTop, SlowKernel c lo hi D p k (creation k)) →
        ∀ᶠ k in atTop, SlowKernel c lo hi (C+D) (max 1 p) k (mixed k + creation k) := by
  obtain ⟨C, hC, kernels⟩ := slow_mixed_kernel c
  let mixed (k : ℕ) : Op completedHilbert :=
    if h : 2 ≤ r k then (kernels cut hlo hhi h).choose else 0
  refine ⟨C, hC, mixed, ?_, ?_⟩
  · filter_upwards [radialDyad_tendsto.eventually_ge_atTop 2] with k hk
    simp only [mixed, dite_eq_left hk]
    exact (kernels cut hlo hhi hk).choose_spec
  · intro D p creation hD hCreation
    filter_upwards [radialDyad_tendsto.eventually_ge_atTop 2, hCreation] with k hk hK
    have hm : SlowKernel c lo hi C 1 k (mixed k) := by
      rw [show mixed k = (kernels cut hlo hhi hk).choose from dite_eq_left hk]
      exact (kernels cut hlo hhi hk).choose_spec.1
    exact hm.add hK hC hD

end QG.Scalar.Integration.RegisteredSplitting
