import QG.Scalar.Laboratory.Communication.Controllers.RetainDesign
import QG.Scalar.Measurements.Laboratory.InstallationRequest

/-! The kernel and signed lists at a proposed dyad only use the unit
design on elementary space, the chosen packet width and the dilation. -/

noncomputable section
open Set

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Recognition Canonical.Timing
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {c : Constants} {k j : ℕ} (A : StageDesign (baseField c) k) (b : Budget k)
  (hj : 2 ≤ j) (hd : ‖carry (A.E.B.scaling (physicalS j)) A.K.d‖ ≤ physicalS j)

local instance : Finite Preset := Fields.preset_finite

theorem StageDesign.scaledRows_compact (j : ℕ) :
    IsCompact (carry (A.E.B.scaling (physicalS j)) '' Equipment.ordinaryRows (j := 0) A.E) :=
  (Equipment.ordinaryRows_compact (j := 0) A.E).image (by
    exact (ScaledGate.carryLinear (A.E.B.scaling (physicalS j))).continuous.congr
      (ScaledGate.carryLinear_apply _))

def StageDesign.elementaryRequest : Request (base c).H j :=
  let hs := ScaledBank.conjugateRows_bank A.E.B (PresetScale.unit_fock A.E)
    (QG.Scalar.Laboratory.physicalS_pos_score j) A.K.bank A.K.conjugate
  flightRequest (ordinaryLabels (base c) j) hj b.packet _ hs.1 hd
    (A.K.scaledPulse A.encoding j) (A.scaledRows_compact j)

theorem StageDesign.elementaryRequest_equivariant :
    (A.elementaryRequest b hj hd).Equivariant (ordinaryLabels (base c) j) := by
  have hs := ScaledBank.conjugateRows_bank A.E.B (PresetScale.unit_fock A.E)
    (QG.Scalar.Laboratory.physicalS_pos_score j) A.K.bank A.K.conjugate
  exact flightRequest_equivariant _ hj b.packet _ hs.1 hd hs.2.2.1 hs.2.1
    (A.K.scaledPulse A.encoding j) (A.scaledRows_compact j)

private theorem flight_eq_of_rows {x : Realized c} (D : Labels x j) (d : Op x.H)
    (hs : IsSelfAdjoint d) (h : ‖d‖ ≤ physicalS j) (τ : Preset → State x.H)
    {V W : Set (Op x.H)} (hV : IsCompact V) (hW : IsCompact W) (e : V = W) :
    flightRequest D hj b.packet d hs h τ hV = flightRequest D hj b.packet d hs h τ hW := by
  subst W
  rfl

theorem Registration.request (r : Registration c)
    (E : Equipment r.field (physicalS j) (linkCount k))
    (hD : E.D = ScaledSpares.stageOrdinary (r.design A).E E) :
    (r.design A).K.request E b (r.labels (ordinaryLabels (base c) j)) hj hd (r.design A).encoding =
      A.elementaryRequest b hj hd := by
  have hRows := (ScaledList.ordinaryRows_scale (r.design A).E E hD).symm
  have hUnit := r.rows A.E (r.design A).E rfl rfl
  have hEq := hRows.trans (congrArg (Set.image (carry (A.E.B.scaling (physicalS j)))) hUnit.symm)
  have hs := ScaledBank.conjugateRows_bank A.E.B (PresetScale.unit_fock A.E)
    (QG.Scalar.Laboratory.physicalS_pos_score j) A.K.bank A.K.conjugate
  exact flight_eq_of_rows b hj (ordinaryLabels (base c) j) _ hs.1 hd
    (A.K.scaledPulse A.encoding j) E.ordinaryRows_compact (A.scaledRows_compact j) hEq

end QG.Scalar.Measurements.Laboratory
