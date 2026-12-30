import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedLineActions

/-! The native guarded optical flights before clock registration. -/

noncomputable section

open ContinuousLinearMap
open scoped Classical

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH ScalarModel.Null Canonical
open Canonical.ReleasedColumn (PromptFlight ReleaseIndex Row atAge)
open QG.Scalar.Binding.OccupiedLineActions (rowGuard)
open QG.Scalar.Binding.OccupiedStopped (StoppedRows)
open private stopped_apply_norm_le from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedStopped

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Common aperture, incident and prompt row data for the stopped line. -/
structure LineFlights {c : Constants} (x : Realized c) (s : Schedule) where
  F : Barrier
  E : Aperture.Family F
  travel : Aperture.Travel E s
  H : Harmonics
  wave : ∀ l, Canonical.BH.valid s l → Canonical.BH.Labelled E l
  optics : ∀ l, Canonical.BH.valid s l → Aperture.Optics travel l
  e : ℝ
  input : ∀ X, FourCurrents x e X
  incident : Canonical.SpatialInput.Incident input
  pulse : Tag → Front.Readout → Wave
  recoil : ∀ R > 0, ∀ l, Canonical.BH.valid s l → Front.Readout → Recoil x R l
  row : ∀ R hR l hl z,
    Row H (wave l hl) (input (centre l)) (optics l hl) (pulse l z) (recoil R hR l hl z)
  flight : ∀ j (hr : 0 < r j) (q : Front.Fine) (X : Space3)
      (hl : Canonical.BH.valid s (atAge q 0 0 X)),
    let l := atAge q 0 0 X
    PromptFlight (row (r j) hr l hl q.2.2) (promptWave l (pulse l q.2.2) H)

namespace LineFlights

private theorem radius_pos (j : ℕ) : 0 < r j := by
  unfold r
  positivity

variable {c : Constants} {x : Realized c} {s : Schedule} (P : LineFlights x s)

/-- The stopped optical operator on the original release coordinates. -/
def raw (j : ℕ) (p : ReleaseIndex) : Op x.H :=
  if hp : rowGuard s j p then
    (P.flight j (radius_pos j) p.1 p.2.2 hp.2.1).stopped (P.incident.toPorts p.2.2) p.2.1
  else 0

/-- The same stopped optical operator before free modulation. -/
def before (j : ℕ) (p : ReleaseIndex) : Op x.H :=
  if hp : rowGuard s j p then
    (P.flight j (radius_pos j) p.1 p.2.2 hp.2.1).stoppedBeforeModulation
      (P.incident.toPorts p.2.2) p.2.1
  else 0

/-- The free modulation at each guarded flight, extended by the identity. -/
def free (j : ℕ) (p : ReleaseIndex) : Unitary x.H x.H :=
  if hp : rowGuard s j p then
    (P.flight j (radius_pos j) p.1 p.2.2 hp.2.1).free p.2.1
  else LinearIsometryEquiv.refl ℂ x.H.E

theorem zero (j : ℕ) (p : ReleaseIndex) (h : ¬ rowGuard s j p) :
    P.raw j p = 0 :=
  dite_eq_right h

theorem contract (j : ℕ) (p : ReleaseIndex) (z : x.H.E) : ‖P.raw j p z‖ ≤ ‖z‖ := by
  unfold raw
  split
  · rename_i hp
    exact stopped_apply_norm_le (P.flight j (radius_pos j) p.1 p.2.2 hp.2.1)
      (P.incident.toPorts p.2.2) p.2.1 z
  · simp only [zero_apply, norm_zero, norm_nonneg]

theorem physicalFree (j : ℕ) (p : ReleaseIndex) (hp : rowGuard s j p) (z : x.H.E) :
    freePhase x (r j) p.2.1 p.2.2 z (P.free j p z) := by
  rw [free, dite_eq_left hp]
  exact (P.flight j (radius_pos j) p.1 p.2.2 hp.2.1).physicalFree p.2.1 z

section Installed

variable {f : Factors x} {w : Field x} {J : ℝ} {F : Barrier}
    {B : Canonical.BH.System w f J F}

/-- Specialize the unplaced flight data to the canonical installed rows. -/
def installed (I : Canonical.BH.Inputs B) (rows : StoppedRows I) : LineFlights x B.clock.s where
  F := F
  E := B.designs
  travel := B.travel
  H := B.H
  wave := B.wave.value
  optics := I.released.optical
  e := I.e
  input := I.conversion
  incident := I.released.incident
  pulse := Canonical.BH.Front.pulse I.profile
  recoil := I.rows
  row := I.released.row
  flight := rows

theorem raw_eq (I : Canonical.BH.Inputs B) (rows : StoppedRows I)
    (j : ℕ) (hr : 0 < r j) (p : ReleaseIndex) :
    (installed I rows).raw j p = QG.Scalar.Binding.OccupiedMeasurable.raw I rows j hr p := rfl

end Installed

end LineFlights

end QG.Scalar.Integration.RegisteredClockBlocks
