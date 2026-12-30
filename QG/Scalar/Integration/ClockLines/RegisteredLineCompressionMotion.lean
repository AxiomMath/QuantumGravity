import QG.Scalar.Integration.ClockLines.RegisteredLineCoreMotion
import QG.Scalar.Integration.ClockLines.RegisteredLineFitMotion
import QG.Scalar.Integration.ClockLines.RegisteredLineInverseEvents
import QG.Scalar.Integration.ClockLines.RegisteredLineInverseCore

/-! From the physical seed actions to the two event tests at the
original positive read. Extend through the form core by minimizing
the squared distance plus the first moment. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Recognition QG.Spectral
open Scattering (RadialMotion)
open Scattering.FittedRoundedSymmetry (bounded_real_commutes)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}

variable (d : Canonical.BH.Compression x J s) (M : RadialMotion)

/-- The two guard resolutions and the three installed rows suffice
for all energy events and all active fraction terms. -/
theorem lineCompression_motion (selector : ∀ E, MeasurableSet E → Function.Commute (d.guard.M.P E) (M.act x))
    (distance : ∀ j ≥ s.floor, ∀ L, Guard.distance d.guard j L →
      ∀ E, MeasurableSet E → Function.Commute (L.P E) (M.act x))
    (K D Z : ℕ → Op x.H)
    (hK : ∀ j ≥ s.floor, Function.Commute (K j) (M.act x))
    (hD : ∀ j ≥ s.floor, Function.Commute (D j) (M.act x))
    (hZ : ∀ j ≥ s.floor, Function.Commute (Z j) (M.act x))
    (installed : ∀ j ≥ s.floor,
      let T := d.windows.energy.window (d.windows.activeEnergy j) j 1
      let U := d.windows.counts.window x.F.number j ((r j) ^ 2)
      (d.windows.fit j).operator = everywhere (T * K j * T) ∧
        d.windows.correction j = T * D j * T ∧ d.Z j = U * Z j * U) :
    (∀ E, MeasurableSet E → Function.Commute (d.C.P E) (M.act x)) ∧
    ∀ j ≥ s.floor, Function.Commute (d.Z j) (M.act x) := by
  have rows (j : ℕ) (hj : s.floor ≤ j) := lineSandwich_motion M d.windows j
    (K j) (D j) (Z j) (hK j hj) (hD j hj) (hZ j hj) (installed j hj)
  refine ⟨?_, fun j hj => (rows j hj).2.2⟩
  have hT : Isometry (M.act x) := by
    rw [← funext (M.realAction_apply x)]
    exact (M.realAction x).isometry
  have h0 : M.act x 0 = 0 := by rw [← M.realAction_apply x, map_zero]
  have hCore : {v | core x v} ⊆ d.C.root.domain :=
    fun v hv => (d.form.2.2.2.1 v hv).2.2.1
  have comm := lineInverseCore_commute d.C d.form.1 _ hCore d.form.2.2.2.2
    (M.act x) hT (lineCore_motion M x)
    (lineCore_mean M d selector distance (fun j hj => (rows j hj).1)
      (fun j hj => (rows j hj).2.1))
  exact fun E hE => (lineInverse_events d.C d.form.1 (M.act x) hT h0 comm E hE).symm

end QG.Scalar.Integration.RegisteredClockBlocks
