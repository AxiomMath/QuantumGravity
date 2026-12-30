import QG.Scalar.Integration.SlowRows.RegisteredSlowMixedFamily
import QG.Scalar.Integration.SlowRows.RegisteredSlowCreationKernel

/-! The two parts of the slow generator on a common physical annulus. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Fields.OccupiedSandwich Scattering
open Scattering.RadialRegistration (base)
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh
open private slowRaiseCap from QG.Scalar.Integration.SlowRows.RegisteredSlowRaise

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- Operational readback of one slow shell. The same shear and absolute
index determine the two laboratory coefficients. -/
def SlowPhysical {N : ℕ} (C : WickVertexCubeFamily N) (c : Constants) (cut : ShearCut)
    (k : ℕ) (K : Op completedHilbert) : Prop :=
  let P : ℕ → Op completedHilbert := fun n => (base c).F.number.P (Iic (n : ℝ))
  let Q := (slowAnnularCount c (slowCubeLo c) (slowCubeHi c) k).P (Iic (slowRaiseCap k))
  let R : ℕ → Op completedHilbert := canonicalCubicMixedRow (base c).F c cut k
  ∃ mixed creation : Op completedHilbert, K = mixed + creation ∧
    (∀ n, P n * mixed * P n = Q * R n * Q) ∧
    (∀ n, mixed * P n = Q * R (n+1) * Q * P n) ∧ SlowCreation C c cut k creation

/-- For every fixed physical cube family and shear, one uniform price
pays both orientations of the actual mixed and corrected creation rows. -/
theorem slow_physical_family {N : ℕ} (C : WickVertexCubeFamily N) (c : Constants) (cut : ShearCut) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ K : ℕ → Op completedHilbert,
      ∀ᶠ k in atTop, SlowPhysical C c cut k (K k) ∧
        SlowKernel c (slowCubeLo c) (slowCubeHi c) A 7 k (K k) := by
  have hm := mass_pos c
  have hlo : slowCubeLo c ≤ c.hbar / (2 * c.mass) :=
    div_le_div_of_nonneg_left c.quantum.le (by positivity) (by linarith)
  have hhi : 2 * c.hbar / c.mass ≤ slowCubeHi c :=
    div_le_div_of_nonneg_right (by linarith [c.quantum]) hm.le
  obtain ⟨B, hB, mixed, hMixed, add⟩ := slow_mixed_family c cut hlo hhi
  obtain ⟨D, hD, hCreation⟩ := slow_creation_kernel C c cut
  let U (k : ℕ) : Op completedHilbert :=
    if h : cut.first ≤ k ∧ 2 ≤ r k then (hCreation h.1 h.2).choose else 0
  have hU : ∀ᶠ k in atTop, SlowCreation C c cut k (U k) ∧
      SlowKernel c (slowCubeLo c) (slowCubeHi c) D 7 k (U k) := by
    filter_upwards [eventually_ge_atTop cut.first, radialDyad_tendsto.eventually_ge_atTop 2]
      with k hFirst hk
    rw [show U k = (hCreation hFirst hk).choose from dite_eq_left (And.intro hFirst hk)]
    exact (hCreation hFirst hk).choose_spec
  refine ⟨B + D, add_nonneg hB hD, fun k => mixed k + U k, ?_⟩
  filter_upwards [hMixed, hU, add U hD (hU.mono fun _ h => h.2)] with k hM hC hK
  exact ⟨⟨mixed k, U k, rfl, hM.2.1, hM.2.2, hC.1⟩, hK⟩

end QG.Scalar.Integration.RegisteredSplitting
