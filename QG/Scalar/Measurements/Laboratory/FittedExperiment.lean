import QG.Scalar.Measurements.Laboratory.InstallationRequest
import QG.Scalar.Measurements.Laboratory.SelectedExperiment

/-! One placement on the announced lists. The four support exclusions
are tested on the actual range before the true Hamiltonian is used. -/

noncomputable section
open Filter

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson
open ScalarModel.Lab (projection)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {j k : ℕ} {ha : Assigned x f} {A : StageDesign w k} {b : Budget k} {C : ℝ}

namespace PreparedStage

structure Fitted (D : PreparedStage ha A b j C) (P : Op x.H) : Prop where
  support : projection (ordinaryLabels x j) P
  covers : D.announced.Covers P
  fit : D.announced.PriorFit c x.F.energy (QG.Scalar.Integration.registeredPrincipalProduct f) P
  emission : ∀ v, f.emission (P v) = P v
  occupied : ∀ v, f.occupied (P v) = P v
  turn : ∀ v, f.clockRotation (P v) = P v
  binding : ∀ v, f.binding (P v) = P v

def Fitted.placement {D : PreparedStage ha A b j C} {P : Op x.H} (H : D.Fitted P) :
    D.Placement where
  labels := ordinaryLabels x j
  cut := P
  support := H.support
  fixed := late_fixed H.emission H.occupied H.turn H.binding
  fit := H.fit
  covers := H.covers

end PreparedStage

namespace Announcement

variable {Y : Announcement w ha} {P : ℕ → Op x.H}

/-- The same projected lists for both orientations and every opening.
The four factors need only fix the ranges on the active tail. -/
def Fitted (Y : Announcement w ha) (P : ℕ → Op x.H) : Prop :=
  ∀ᶠ j in atTop, ∀ hj : Y.start ≤ j, (Y.stage j hj).Fitted (P j)

def Fitted.placement (h : Y.Fitted P) : Y.Placement where
  first := max Y.start (eventually_atTop.mp h).choose
  active := le_max_left _ _
  atStage j hj :=
    ((eventually_atTop.mp h).choose_spec j ((le_max_right _ _).trans hj)
      ((le_max_left _ _).trans hj)).placement

theorem Fitted.on_band (h : Y.Fitted P) {j : ℕ} (hj : h.placement.first ≤ j) :
    let U := (h.placement.atStage j hj).band
    U.P = P j ∧ U.labels = ordinaryLabels x j ∧
      U.kernel = (Y.stage j (h.placement.active.trans hj)).announced.kernel :=
  ⟨rfl, rfl, rfl⟩

end Announcement

end QG.Scalar.Measurements.Laboratory
