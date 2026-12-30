import QG.Scalar.Laboratory.Communication.Offers.ClockReset
import QG.Scalar.Laboratory.Communication.Offers.GateCommutation
import QG.Scalar.Laboratory.Communication.Offers.TrajectoryRows
import QG.Scalar.Laboratory.Communication.Offers.PilotDecision

/-! Move the uncompressed clock sum into the dated reset used by the
incoming and outgoing ordinary gate targets. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory.PresetTable

open ScalarModel Boson Canonical.Timing Canonical.InstalledSupply AlignedReset
open ScalarModel.Lab (Program)

set_option autoImplicit false

private theorem commute_unitary_symm_apply {H : Hilbert} (W : Op H) (J : Unitary H H)
    (h : Commute W (unitaryOp J)) (v : H.E) :
    W (J.symm v) = J.symm (W v) := by
  have hApply (u : H.E) : W (J u) = J (W u) := DFunLike.congr_fun h.eq u
  apply J.injective
  rw [← hApply, J.apply_symm_apply, J.apply_symm_apply]

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ} {ε : ℝ}
  {E : Equipment w (physicalS j) n} {install : Program → State x.H} {s : Preset}
  {U : StockBand E.modes j ε} {m : ℕ} {F : Canonical.Spares.Frame U.D m}
  {C : Circle U.D (physicalS j) ε (means E install s) (gates E install s) (slots E install s)}
  {G : ℝ → Unitary x.H x.H} {M R κ : ℝ} {T : Columns x.H (Clock U.r → ℕ)}

local notation "S" => physicalS j

variable (shear : Shear c) (K : Sectors x.H) (basis : WhiteBasis)
  (hx : x.θ.boundary = shear.boundary K basis)
  (hDisjoint : Canonical.Spares.disjointClock F U.modes)
  (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
    (w.freeΦ (modeQ (clockAmp U.modes i))) (w.freeΦ (modeP (clockAmp U.modes i))) i)

include hx hDisjoint hL in
private theorem clockSum_pilotGate_apply (h : PilotTrajectoryControl C G M R κ)
    (hSep : ∀ i : Fin (gates E install s).length, QG.Scalar.Laboratory.labStepSeparated ((gates E install s).get i))
    (a : ℝ) (v : x.H.E) :
    let W := uncompressedClockSum C T s a
    let pilot := x.F.D (datedPilotLabel E.modes (means E install s) (a / S))
    W (pilot (G (a / S) v)) = pilot (G (a / S) (W v)) := by
  intro W pilot
  have hD : Commute (unitaryOp pilot) W :=
    uncompressedClockSum_commute_datedPilot C T shear K basis hx U.modes hL F hDisjoint
      (means E install s) (a / S) s a
  have hG : Commute W (unitaryOp (G (a / S))) :=
    gateDerivative_commute_clockSum C T shear K basis hx U.modes hL F hDisjoint
      h.drive hSep s a h.derivative h.initial (a / S)
  have hDP (u : x.H.E) : W (pilot u) = pilot (W u) := DFunLike.congr_fun hD.symm.eq u
  have hGP (u : x.H.E) : W (G (a / S) u) = G (a / S) (W u) := DFunLike.congr_fun hG.eq u
  rw [hDP, hGP]

/-- The incoming target has the dated clock reset as its input column. -/
theorem datedClockReset_pilotGate_target (encoding : ℕ ≃ Occupations (StageIndex n) m U.r)
    (h : PilotTrajectoryControl C G M R κ)
    (hSep : ∀ i : Fin (gates E install s).length, QG.Scalar.Laboratory.labStepSeparated ((gates E install s).get i))
    (hw : 0 < C.weight U.r) (a : ℝ) (i : ℕ) :
    let pilot := x.F.D (datedPilotLabel E.modes (means E install s) (a / S))
    uncompressedClockSum C T s a (pilot (G (a / S) ((ordinaryReset F encoding).vec i))) =
      pilot (G (a / S) ((datedClockReset F encoding shear K basis hx U.modes hDisjoint T hL C hw s a).vec i)) :=
  clockSum_pilotGate_apply shear K basis hx hDisjoint hL h hSep a ((ordinaryReset F encoding).vec i)

/-- The outgoing clock reset is dated at the evaluation date. Its
ideal row, including the retained rejection flag, is restarted at the
original physical offer date. -/
theorem datedClockReset_pilotGate_row_target (encoding : ℕ ≃ Occupations (StageIndex n) m U.r)
    (h : PilotTrajectoryControl C G M R κ)
    (hSep : ∀ i : Fin (gates E install s).length, QG.Scalar.Laboratory.labStepSeparated ((gates E install s).get i))
    (hw : 0 < C.weight U.r) (t a : ℝ)
    {β : Type} (enabled : Bool) (write : β → Iso x.H x.H) (l : β) (f : Option β)
    {p : (StageIndex n → ℕ) → StageIndex n → ℕ}
    (hWrite : ∀ d v, write l (U.D.V d v) = U.D.V (p d) v) (i : ℕ) :
    let pilot := x.F.D (datedPilotLabel E.modes (means E install s) (a / S))
    uncompressedClockSum C T s a (pilot (G (a / S) ((G (t / S)).symm
      (idealPilotRow enabled (write l) l ((ordinaryReset F encoding).vec i) f)))) =
      pilot (G (a / S) ((G (t / S)).symm
        (idealPilotRow enabled (write l) l
          ((datedClockReset F encoding shear K basis hx U.modes hDisjoint T hL C hw s a).vec i) f))) := by
  intro pilot
  let W := uncompressedClockSum C T s a
  have hGate : Commute W (unitaryOp (G (t / S))) :=
    gateDerivative_commute_clockSum C T shear K basis hx U.modes hL F hDisjoint
      h.drive hSep s a h.derivative h.initial (t / S)
  have hWriter : Commute (write l).toContinuousLinearMap W :=
    ordinaryWriter_commute_clockSum C T shear K basis hx U.modes hL F hDisjoint s a
      (write l).toContinuousLinearMap p hWrite
  have hWriteApply (v : x.H.E) : W (write l v) = write l (W v) :=
    DFunLike.congr_fun hWriter.symm.eq v
  have hIdeal (v : x.H.E) :
      W (idealPilotRow enabled (write l) l v f) = idealPilotRow enabled (write l) l (W v) f := by
    cases f with
    | none => cases enabled <;> simp [idealPilotRow, hWriteApply]
    | some k => by_cases hk : k = l <;> cases enabled <;> simp [idealPilotRow, hk]
  rw [clockSum_pilotGate_apply shear K basis hx hDisjoint hL h hSep a,
    commute_unitary_symm_apply W (G (t / S)) hGate, hIdeal, datedClockReset_vec]

end QG.Scalar.Measurements.Laboratory.PresetTable
