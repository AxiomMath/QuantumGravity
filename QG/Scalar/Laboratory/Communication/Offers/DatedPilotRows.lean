import QG.Scalar.Laboratory.Communication.Offers.DatedPilotTarget
import QG.Scalar.Laboratory.Communication.Controllers.CentrePilotPre
import QG.Scalar.Laboratory.Communication.Controllers.CentrePilotPost

/-! Centre errors on the aligned physical dated clock reset. -/

noncomputable section

open Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory.PresetTable

open ScalarModel Boson Canonical.Timing Canonical.InstalledSupply AlignedReset
open ScalarModel.Lab (Program centres pilotShift)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ} {ε : ℝ}
  {E : Equipment w (physicalS j) n} {install : Program → State x.H} {s : Preset}
  {U : StockBand E.modes j ε} {m : ℕ} {F : Canonical.Spares.Frame U.D m}
  {C : Circle U.D (physicalS j) ε (means E install s) (gates E install s) (slots E install s)}
  {G : ℝ → Unitary x.H x.H} {M R κ : ℝ}
  {I : QG.Scalar.Laboratory.InstalledDialModes F U.r} {T : Columns x.H (Clock U.r → ℕ)} {d R₀ : ℝ}

local notation "S" => physicalS j
local notation "e" => R * (3 / M) * 5 + κ
local notation "γ" => Real.sqrt (90 / (n : ℝ)^28)

variable (shear : Shear c) (K : Sectors x.H) (basis : WhiteBasis)
  (hx : x.θ.boundary = shear.boundary K basis)
  (hDisjoint : Canonical.Spares.disjointClock F U.modes)
  (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
    (w.freeΦ (modeQ (clockAmp U.modes i))) (w.freeΦ (modeP (clockAmp U.modes i))) i)

/-- The incoming centre error against the dated displacement of the gate
evolution on the exact aligned dated clock reset. -/
theorem centre_pre_datedClockReset_le (encoding : ℕ ≃ Occupations (StageIndex n) m U.r)
    (h : PilotTrajectoryControl C G M R κ) (P : Trajectory C)
    (hSep : ∀ i : Fin (gates E install s).length, QG.Scalar.Laboratory.labStepSeparated ((gates E install s).get i))
    (hSharp : SignedBank.SharpStock I T d R₀ U.modes) (hw : 0 < C.weight U.r)
    (τ : State x.H) {V : Set (Op x.H)} {η : ℝ}
    (hCentre : PhysicalCentreEstimates U P s τ
      (fun i => pilotShift E.modes (means E install s) ((ordinaryReset F encoding).vec i)) V η)
    (hη : 0 < η) (hηMax : η ≤ 1 / 2) (hWeight : 1 - η ≤ C.weight U.r)
    (a : Icc (-S) (4 * S)) :
    let reset := datedClockReset F encoding shear K basis hx U.modes hDisjoint T hL C hw s a
    centreColumnError (fun i => lowWait U centres (a + S) (τ.vec i))
      (fun i => x.F.D (datedPilotLabel E.modes (means E install s) (a / S)) (G (a / S) (reset.vec i))) ≤
      ENNReal.ofReal (512 * (η + e^2)) := by
  have hErr := centre_pre_datedPilot_le h P hSharp (ordinaryReset F encoding) τ
    (ordinaryReset_mem_workingZero F encoding) hCentre hη hηMax hWeight a
  simpa only [datedClockReset_pilotGate_target shear K basis hx hDisjoint hL encoding h hSep hw a] using hErr

/-- The outgoing centre error retains the literal row flag. The ideal row
now acts on the aligned clock reset dated at the evaluation time, with the
gate inverse still taken at the physical offer. -/
theorem centre_post_datedClockReset_le (encoding : ℕ ≃ Occupations (StageIndex n) m U.r)
    (h : PilotTrajectoryControl C G M R κ) (P : Trajectory C)
    (hSep : ∀ i : Fin (gates E install s).length, QG.Scalar.Laboratory.labStepSeparated ((gates E install s).get i))
    (hSharp : SignedBank.SharpStock I T d R₀ U.modes) (hw : 0 < C.weight U.r)
    (τ : State x.H) {V : Set (Op x.H)} {η : ℝ}
    (hCentre : PhysicalCentreEstimates U P s τ
      (fun i => pilotShift E.modes (means E install s) ((ordinaryReset F encoding).vec i)) V η)
    (hη : 0 < η) (hηMax : η ≤ 1 / 2) (hWeight : 1 - η ≤ C.weight U.r)
    (t a : Icc (-S) (4 * S)) (hFix : ∀ v ∈ range (U.D.V 0), G (t / S) v = v)
    {β : Type} {enabled : Bool} {write : β → Iso x.H x.H} {Q : β → Option β → Op x.H}
    (hOffer : PilotOffer U.D (means E install s) S t enabled write Q) (l : β)
    {p : (StageIndex n → ℕ) → StageIndex n → ℕ}
    (hWrite : ∀ d v, write l (U.D.V d v) = U.D.V (p d) v)
    (hMem : ∀ b : Bool, Q l (if b then none else some l) ∈ V)
    (hContract : ∀ b : Bool, ‖Q l (if b then none else some l)‖ ≤ 1)
    (hMass : ∀ v, ‖Q l none v‖ ^ 2 + ‖Q l (some l) v‖ ^ 2 = ‖v‖ ^ 2)
    (b : Bool) :
    let f := if b then none else some l
    let reset := datedClockReset F encoding shear K basis hx U.modes hDisjoint T hL C hw s a
    centreColumnError (fun i => lowWait U centres (a - t)
      (Q l f (lowWait U centres (t + S) (τ.vec i))))
      (fun i => x.F.D (datedPilotLabel E.modes (means E install s) (a / S))
        (G (a / S) ((G (t / S)).symm (idealPilotRow enabled (write l) l (reset.vec i) f)))) ≤
      ENNReal.ofReal (512 * (η + 2 * (2 * e + γ)^2)) := by
  have hVacant := ordinaryReset_mem_workingZero F encoding
  have hErr := centre_post_datedPilot_le h P hSharp (ordinaryReset F encoding) τ
    hVacant hCentre hη hηMax hWeight t a (fun i => hFix _ (hVacant i))
    hOffer l hMem hContract hMass b
  simpa only [datedClockReset_pilotGate_row_target shear K basis hx hDisjoint hL encoding h hSep hw
    t a enabled write l (if b then none else some l) hWrite] using hErr

end QG.Scalar.Measurements.Laboratory.PresetTable
