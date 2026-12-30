import QG.Scalar.BlackHoles.Evaporation.Clock.ClockHilbertPlancherel
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening

/-! The radial loss at the actual stationary opening, measured using the
same keys as the signed polygon inverse. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical

namespace QG.Scalar.Evaporation.ClockOpeningRetention

open QG.Scalar.Microscopic ClockPolygonPlaces ClockPackedVectorRetention

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    {copies : ℕ} (D : PhysicalShapeDyads.Family B copies) (q : Fin copies) (l : D.Late)
    (E : PhysicalStationaryOpening.Inputs B l.val.val)

private abbrev keys :=
  packedRadialKeys l.val.val
    (PackedRadialBins.reserve_pos ((D.dyad l.val.val.1 l.property).margin ⟨l.val, rfl⟩))

local notation "P" => PhysicalStationaryOpening.opening D q l E
local notation "s" => l.val.val

/-- The actual finite-key section read by the outgoing inverse is the
orthogonal radial synthesis with each spectator left in its original
Hilbert space. -/
theorem keySection_eq_projected {H : Hilbert} (u : ℝ → H.E) (k : ℝ) :
    keySection (P).packed (fun j => moment ((P).packed.key j) u) k =
      projected (keys D l) u k := rfl

/-- The actual opening's retained finite-key read pays twice the missed
whole radial time energy on the packing plateau. -/
theorem keySection_loss {H : Hilbert} {u : ℝ → H.E}
    (hu : MemLp u 2 volume)
    (hband : ∀ᵐ k ∂volume, k ∉ Icc (4 / 5 * reserve s) (6 / 5 * reserve s) → u k = 0) :
    (∫ k, ‖u k - keySection (P).packed (fun j => moment ((P).packed.key j) u) k‖ ^ 2) ≤
      2 * ∫ t in (Icc (-r s.1 ^ 4) (r s.1 ^ 4))ᶜ, ‖TerminalSpectatorTail.transform u t‖ ^ 2 := by
  apply ClockHilbertPlancherel.read_error (keys D l)
    (PackedRadialBins.reserve_pos ((D.dyad l.val.val.1 l.property).margin ⟨l.val, rfl⟩))
    hu hband
  exact ae_of_all _ (keySection_eq_projected D q l E u)

end QG.Scalar.Evaporation.ClockOpeningRetention
