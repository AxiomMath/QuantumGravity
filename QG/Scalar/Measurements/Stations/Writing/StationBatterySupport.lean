import QG.Scalar.Measurements.Stations.Writing.StationBatteryBank

/-! The actual all-true stock lies in the common incoming projection and
in every programme bank, with both tests on the physical apparatus. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Canonical
open private closedSpanProjection_fixes from QG.Canonical.FlagStock

set_option autoImplicit false

variable {ι Key Group Slot : Type} [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot]
variable {c : Constants} {x : Realized c} {D : StationBatteryData Group Slot}
  {key : Group → Key} {L : ℝ} {hL : 0 < L}

local notation "Lab" => stationBatteryApparatus (ι := ι) x D key hL
local notation "Incoming" => stationBatteryIncoming (ι := ι) x D key hL

/-- One incoming column belongs to the common joint stock projection. -/
theorem stationBatteryIncoming_projection (n : ι → ℕ) (z : (Incoming).idle.E) (v : x.H.E) :
    (Lab).split.right.pull (Incoming).projection ((Lab).split.pair v ((Incoming).column n z)) =
      (Lab).split.pair v ((Incoming).column n z) := by
  rw [(Lab).split.second]
  have h : (Incoming).projection ((Incoming).column n z) = (Incoming).column n z :=
    closedSpanProjection_fixes _ ⟨n, z, rfl⟩
  rw [h]

/-- The incoming stock is the same member of every programme bank. -/
theorem stationBatteryBank_incoming_projection (hinj : Function.Injective key) (out : Group → Slot)
    (n : ι → ℕ) (z : (Incoming).idle.E) (v : x.H.E) :
    (Lab).split.right.pull (stationBatteryBank x D key hL hinj out).projection
      ((Lab).split.pair v ((Incoming).column n z)) = (Lab).split.pair v ((Incoming).column n z) := by
  let B := stationBatteryBank (ι := ι) x D key hL hinj out
  rw [(Lab).split.second, ← B.incoming_column n z, B.projection_column (fun _ _ => rfl)]

end QG.Scalar.Measurements.Stations
