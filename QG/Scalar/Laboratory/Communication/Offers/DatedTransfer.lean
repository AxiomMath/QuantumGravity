import QG.Scalar.Laboratory.Communication.Offers.DatedRun
import QG.Scalar.Laboratory.Communication.Offers.DatedPilotRows
import QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingBranch
import QG.Scalar.Laboratory.Communication.Offers.TransferOffers
import QG.Scalar.Laboratory.Communication.Offers.FlagMass
import QG.Scalar.Laboratory.Communication.Controllers.OutputPrice

/-! From the uniform physical comparison to one normalized ordinary reset
at each date, common to the two retained flags of every offer. -/

noncomputable section

open Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Canonical.Timing Canonical.InstalledSupply AlignedReset
open ScalarModel.Lab (Program centres pilotShift bareColumn pressed branch)
open PresetTable (means gates slots)
open private bareColumn_mass from QG.Scalar.Laboratory.Communication.Controllers.OutputPrice

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Constants} {x : Realized c} {w : Field x} {j n m q : ℕ} {δ : ℝ}
  {E : Equipment w (physicalS j) n} {install : Program → State x.H} {s : Preset}
  {U : StockBand E.modes j δ} {F : Canonical.Spares.Frame U.D m}
  {I : QG.Scalar.Laboratory.InstalledDialModes F U.r} {T : Columns x.H (Clock U.r → ℕ)}
  {C : Circle U.D (physicalS j) δ (means E install s) (gates E install s) (slots E install s)}
  {G : ℝ → Unitary x.H x.H} {J : Unitary x.H x.H} {R : Op U.D.rem}
  {M L₀ κ d D₀ η B : ℝ} {ρ τ : State x.H}

local notation "S" => physicalS j
local notation "e" => L₀ * (3 / M) * 5 + κ
local notation "γ" => Real.sqrt (90 / (n : ℝ)^28)

/-- Keep the controller and the working gauge fixed while normalizing.
The transfer error already includes the change of packet and position. -/
theorem WorkingTransfer.datedRun
    (hTransfer : WorkingTransfer U q E.ordinaryRows τ J R B)
    (hCost : ProgrammeCosts U q E.ordinaryRows ρ τ)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge E.modes J) (hR : ‖R‖ ≤ 1)
    (encoding : ℕ ≃ Occupations (StageIndex n) m U.r)
    (hDisjoint : Canonical.Spares.disjointClock F U.modes)
    (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp U.modes i))) (w.freeΦ (modeP (clockAmp U.modes i))) i)
    (hSharp : SignedBank.SharpStock I T d D₀ U.modes)
    (hControl : PresetTable.PilotTrajectoryControl C G M L₀ κ)
    (H : Trajectory C)
    (hCentre : PhysicalCentreEstimates U H s τ
      (fun i => pilotShift E.modes (means E install s) ((ordinaryReset F encoding).vec i))
      E.ordinaryRows η)
    (hη : 0 < η) (hηMax : η ≤ 1 / 2) (hw : 0 < C.weight U.r)
    (hWeight : 1 - η ≤ C.weight U.r)
    (hPre : 512 * (η + e^2) ≤ B)
    (hPost : 512 * (η + 2 * (2 * e + γ)^2) ≤ B)
    (hB : 0 ≤ B) (hSmall : 4 * B < 1) (hBudget : 16 * B ≤ clockProjectionBudget n 32 δ) :
    ∃ D : DatedRun E U.D install s ρ δ, D.C = C ∧ D.G = G ∧ D.J = J := by
  have hSep := PresetTable.gates_separated E install s
  let reset := datedClockReset F encoding E.a E.B E.b E.hx U.modes hDisjoint T hL C hw s
  have hDate (a : Icc (-S) (4*S)) :
      ∃ σ : State x.H, (∀ i, σ.vec i ∈ range (U.D.V 0)) ∧
        centreColumnError (fun i => flightPhase j a • workingSpectator U.D.toColumns R
          ((reset a).vec i)) σ.vec ≤ ENNReal.ofReal (4 * B) ∧
        centreColumnError (bareColumn ρ j a)
          (fun i => J (x.F.D (datedPilotLabel E.modes (means E install s) (a / S))
            (G (a / S) (σ.vec i)))) ≤ ENNReal.ofReal (16 * B) := by
    have hFirst := hTransfer.before_columns (hCost.before _ le_rfl) le_rfl a.property
    have hSecond := PresetTable.centre_pre_datedClockReset_le E.a E.B E.b E.hx
      hDisjoint hL encoding hControl H hSep hSharp hw τ hCentre hη hηMax hWeight a
    exact exists_workingReset_centre E.a E.B E.b E.hx C R hR (flightPhase j a) (flightPhase_norm j a)
      J hJ hControl.drive hSep hControl.derivative hControl.initial a (reset a)
      (datedClockReset_mem_workingZero F encoding E.a E.B E.b E.hx U.modes hDisjoint T hL C hw s a)
      _ _ (bareColumn_mass ρ j a) hB hSmall hFirst (hSecond.trans (ENNReal.ofReal_le_ofReal hPre))
  have hFlags {β : Type} {t a : ℝ} {enabled : Bool} {write : β → Iso x.H x.H}
      {Q : β → Option β → Op x.H} (actual : β → Option β → Op x.H)
      (p : β → (StageIndex n → ℕ) → StageIndex n → ℕ)
      (hWrite : ∀ l u v, write l (U.D.V u v) = U.D.V (p l u) v)
      (hMass : ∀ l v, ‖Q l none v‖^2 + ‖Q l (some l) v‖^2 = ‖v‖^2)
      (ht : t ∈ Icc (-S) (4*S)) (ha : a ∈ Icc t (4*S))
      (hFix : ∀ v, G (t / S) (U.D.V 0 v) = U.D.V 0 v)
      (hPilot : PilotOffer U.D (means E install s) S t enabled write Q)
      (hRows : ∀ l f, Q l f ∈ E.ordinaryRows)
      (hFirst : ∀ l f, centreColumnError
        (fun i => x.wait (c.length * (a - t)) (actual l f (bareColumn ρ j t i)))
        (fun i => flightPhase j a • J (workingSpectator U.D.toColumns R
          (lowWait U centres (a - t) (Q l f (lowWait U centres (t + S) (τ.vec i)))))) ≤
          ENNReal.ofReal B) :
      DatedBranches U.D j (means E install s) J G ρ t a δ enabled write actual := by
    let date : Icc (-S) (4*S) := ⟨a, ht.1.trans ha.1, ha.2⟩
    obtain ⟨σ,hσ,hClose,_⟩ := hDate date
    refine ⟨σ,hσ,?_⟩
    intro l accept
    let f := if accept then none else some l
    have hFixed : ∀ v ∈ range (U.D.V 0), G (t / S) v = v := by
      rintro _ ⟨v,rfl⟩
      exact hFix v
    have hSecond := PresetTable.centre_post_datedClockReset_le E.a E.B E.b E.hx
      hDisjoint hL encoding hControl H hSep hSharp hw τ hCentre hη hηMax hWeight
      ⟨t,ht⟩ date hFixed hPilot l (hWrite l) (fun _ => hRows l _)
      (fun _ => E.ordinaryRows_norm _ (hRows l _)) (hMass l) accept
    exact (workingBranch_centre_le E.a E.B E.b E.hx C R hR (flightPhase j a) (flightPhase_norm j a)
      J hJ hControl.drive hSep hControl.derivative hControl.initial t a enabled (write l) (p l)
      (hWrite l) l f (reset date) σ _ _ hB (hFirst l f)
      (hSecond.trans (ENNReal.ofReal_le_ofReal hPost)) hClose).trans (ENNReal.ofReal_le_ofReal hBudget)
  refine ⟨⟨C,G,J,hJ,hControl.drive,hControl.derivative,hControl.initial,?_,?_,?_⟩,rfl,rfl,rfl⟩
  · intro a ha
    obtain ⟨σ,hσ,_,hError⟩ := hDate ⟨a,ha⟩
    exact ⟨σ,hσ,hError.trans (ENNReal.ofReal_le_ofReal hBudget)⟩
  · intro L W o tag t A enabled ht hFix hPilot hRows a ha
    exact hFlags (branch o) (pressed o.input) A.doubles (compared_two_flag_norm_sq A)
      ht ha hFix hPilot hRows (hTransfer.main_columns hCost A ht le_rfl hRows ha)
  · intro β _ press L W o tag t A enabled ht hFix hPilot hRows a ha
    exact hFlags (freshBranch o) press A.doubles (comparedTrial_two_flag_norm_sq A)
      ht ha hFix hPilot hRows (hTransfer.trial_columns hCost A ht le_rfl hRows ha)

end QG.Scalar.Measurements.Laboratory
