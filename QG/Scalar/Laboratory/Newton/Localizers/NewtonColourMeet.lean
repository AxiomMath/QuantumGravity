import QG.Scalar.Integration.LocalTests.RegisteredColourInterval

/-! Agreement of the two interval forms on their common projected inputs. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle)
open Scattering.RadialRegistration (base)

set_option autoImplicit false

/-- The registered series only sees the two projected vectors in the
generator pairing. The projections may agree on any values, including zero. -/
theorem newton_colour_meet {c : Constants} {s : Schedule} {visible first : ℕ}
    {stage : ℕ → ℕ} {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
    {C : ℝ} {A B : Set ℝ}
    (D : Interval c s visible first stage K near T C A)
    (F : Interval c s visible first stage K near T C B)
    (hA : MeasurableSet A) (hB : MeasurableSet B) {v w y z : completedHilbert.E}
    (hv : v ∈ collisionCore (base c)) (_hw : w ∈ collisionCore (base c))
    (hvE : (base c).F.energy.P A v = (base c).F.energy.P B v)
    (hwE : (base c).F.energy.P A w = (base c).F.energy.P B w)
    (hy : Graph D.generator.operator v y) (hz : Graph F.generator.operator w z) :
    ⟪y, w⟫_ℂ = ⟪v, z⟫_ℂ := by
  obtain ⟨n, d, hvd, hvn⟩ := hv
  let E : Spectrum completedHilbert := (base c).F.energy
  let R (u : completedHilbert.E) : completedHilbert.E :=
    (∑' j, if visible ≤ j then commonTerm c visible stage K n j u else 0) +
      ∑' j, if first ≤ j then
        subtractedTerm c s visible stage near (middle c visible stage) T j u
      else 0
  have hCeil := boundedEnergy_mono (Nat.le_ceil d) hvd
  have hD : Graph D.generator.operator v (E.P A (R (E.P A v))) :=
    D.series ⌈d⌉₊ n v hCeil hvn
  have hF : Graph F.generator.operator v (E.P B (R (E.P B v))) :=
    F.series ⌈d⌉₊ n v hCeil hvn
  change E.P A v = E.P B v at hvE
  change E.P A w = E.P B w at hwE
  calc
    ⟪y, w⟫_ℂ = ⟪R (E.P A v), E.P A w⟫_ℂ := by
      rw [graphUnique hy hD, ← ContinuousLinearMap.adjoint_inner_right, (E.symm A hA).adjoint_eq]
    _ = ⟪R (E.P B v), E.P B w⟫_ℂ := by rw [hvE, hwE]
    _ = ⟪E.P B (R (E.P B v)), w⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, (E.symm B hB).adjoint_eq]
    _ = ⟪v, z⟫_ℂ := symmetricPair (realSymmetric F.generator (f := id) measurable_id) hF hz

end QG.Scalar.Laboratory
