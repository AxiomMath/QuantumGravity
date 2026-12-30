import QG.Scalar.Integration.ClockCoordinates.RegisteredLineDistanceEvents
import QG.Scalar.Integration.ClockLines.RegisteredLineCompressionMotion
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineSelectorEvents

/-! Use the selector and distance resolutions of the very same
compression to recover the two original spectral tests. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Fields
open Scattering (RadialMotion)
set_option autoImplicit false

/-- The installed regular form and the counted fraction both inherit
all four motions of their three uncompressed seeds. -/
theorem lineSeed_motion {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}
    (d : Canonical.BH.Compression x J s) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (hI : GuardInput S d.guard d.P d.G)
    (M : RadialMotion)
    (K D Z : ℕ → Op x.H)
    (seeds : ∀ i ≥ s.floor, Function.Commute (K i) (M.act x) ∧
      Function.Commute (D i) (M.act x) ∧ Function.Commute (Z i) (M.act x))
    (rows : ∀ i ≥ s.floor,
      let T := d.windows.energy.window (d.windows.activeEnergy i) i 1
      let U := d.windows.counts.window x.F.number i ((r i) ^ 2)
      (d.windows.fit i).operator = everywhere (T * K i * T) ∧
        d.windows.correction i = T * D i * T ∧ d.Z i = U * Z i * U) :
    Function.Commute d.G (M.act x) ∧
    (∀ E, MeasurableSet E → Function.Commute (d.C.P E) (M.act x)) ∧
    ∀ i ≥ s.floor, Function.Commute (d.Z i) (M.act x) :=
  ⟨lineSpatial_motion d.guard S hF hI.rounded d.G d.spatial M,
    lineCompression_motion d M (lineSelector_events d.guard M)
      (fun j _ => lineDistance_events d.guard S hF hI.rounded M j) K D Z
      (fun i h => (seeds i h).1) (fun i h => (seeds i h).2.1) (fun i h => (seeds i h).2.2) rows⟩

end QG.Scalar.Integration.RegisteredClockBlocks
