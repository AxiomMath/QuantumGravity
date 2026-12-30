import QG.Scalar.Laboratory.Communication.Offers.DatedWriter
import QG.Scalar.Laboratory.Communication.Offers.MainReadGate
import QG.Scalar.Laboratory.Communication.Offers.PilotDecision
import QG.Scalar.Laboratory.Communication.Offers.PilotWriter
import QG.Scalar.Laboratory.Communication.Offers.TrialReadGate

/-! Identify the dated ideal flags with the original terminal-read writers. -/

noncomputable section
open Set

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing
open private main_origin_live from QG.Scalar.Laboratory.Communication.Offers.PressedLanding
open private StagePlacement.origin_rail from QG.Scalar.Laboratory.Communication.Offers.StagePlacement
open private rail_not_pilot from QG.Scalar.Laboratory.Communication.Offers.PilotAddresses

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {n : ℕ}
  {A : OscFrame w (StageIndex n)} {G : ℝ → Unitary x.H x.H} {S t a : ℝ}
  {J : Unitary x.H x.H} {y : Means (StageIndex n)}

private theorem datedReadWriter_idealPilotRow {β : Type} (zero : β)
    (W : β → Iso x.H x.H) (Q : β → Iso x.H x.H) (V : Unitary x.H x.H)
    (hGate : ∀ ξ, V (trialColumnAt G S t a ξ) = trialColumnAt G S t a (V ξ))
    (hWriter : ∀ l ξ, V (W l ξ) = W l (V ξ))
    (v : x.H.E) (hZero : W zero v = v) (enabled accept : Bool) (i : β)
    (hInput : Q i v = W i v) :
    J (V (trialColumnAt G S t a (idealPilotRow enabled (Q i) i v (if accept then none else some i)))) =
      if accept = enabled then trialReadWriter G S t a J W (if accept then i else zero) (V v) else 0 := by
  cases accept <;> cases enabled
  · simp [idealPilotRow, trialReadWriter_apply]
    rw [hGate, ← hWriter zero v, hZero]
  · simp [idealPilotRow, trialColumnAt]
  · simp [idealPilotRow, trialColumnAt]
  · simp [idealPilotRow, trialReadWriter_apply]
    rw [hInput, hGate, hWriter]

/-- The retained pressed flags at a dated read use the installed writer
on the displaced blank. A rejected input uses the null rail letter. -/
theorem datedTrialReadPressed_idealPilotRow (D : Ordinary A) (I : Rails (StageIndex n))
    (hI : live I) (hRails : ∀ i ∈ StageLayout.pilotModes n, i ∉ range (Function.uncurry I))
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J) (hOff : ∀ i ∉ StageLayout.pilotModes n, y i (a / S) = 0)
    (hGate : ∀ ξ, x.F.D (datedPilotLabel A y (a / S)) (trialColumnAt G S t a ξ) =
      trialColumnAt G S t a (x.F.D (datedPilotLabel A y (a / S)) ξ))
    (Q : Lab.Letter → Iso x.H x.H)
    (hQ : ∀ l b z, Q l (D.V b z) = D.V (pressed I l b) z)
    {v : x.H.E} (hv : v ∈ range (D.V 0)) (enabled accept : Bool) (i : Lab.Letter) :
    let V := x.F.D (datedPilotLabel A y (a / S))
    J (V (trialColumnAt G S t a (idealPilotRow enabled (Q i) i v (if accept then none else some i)))) =
      if accept = enabled then
        trialReadPressed D I hI G S t a J (if accept then i else (0, 0)) (V v) else 0 := by
  obtain ⟨z, rfl⟩ := hv
  let W := QG.Scalar.Laboratory.labPressedWriter D.toColumns I hI
  have hZero : W (0, 0) (D.V 0 z) = D.V 0 z := by
    rw [QG.Scalar.Laboratory.labPressedWriter_apply D.toColumns I hI, trialPressed_zero I hI _ (fun _ _ => rfl)]
  have hInput : Q i (D.V 0 z) = W i (D.V 0 z) :=
    (hQ i 0 z).trans (QG.Scalar.Laboratory.labPressedWriter_apply D.toColumns I hI i 0 z).symm
  exact datedReadWriter_idealPilotRow (0, 0) W Q (x.F.D (datedPilotLabel A y (a / S))) hGate
    (fun l ξ => DFunLike.congr_fun
      (labPressedWriter_commute_datedPilot D J hJ y (a / S) hOff I hI hRails l).eq.symm ξ)
    _ hZero enabled accept i hInput

/-- The retained record flags at a dated read use the installed writer
on the displaced blank. A rejected input uses the ready record `none`. -/
theorem datedTrialReadRecord_idealPilotRow (D : Ordinary A) (R : Writers (StageIndex n)) (last : Bool)
    (hR : Function.Injective (Function.uncurry (R last)))
    (hRecords : ∀ i ∈ StageLayout.pilotModes n, i ∉ recordAddresses R last)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J) (hOff : ∀ i ∉ StageLayout.pilotModes n, y i (a / S) = 0)
    (hGate : ∀ ξ, x.F.D (datedPilotLabel A y (a / S)) (trialColumnAt G S t a ξ) =
      trialColumnAt G S t a (x.F.D (datedPilotLabel A y (a / S)) ξ))
    (Q : Lab.Flag → Iso x.H x.H)
    (hQ : ∀ l b z, Q l (D.V b z) = D.V (loadRecord R last l b) z)
    {v : x.H.E} (hv : v ∈ range (D.V 0)) (enabled accept : Bool) (i : Lab.Flag) :
    let V := x.F.D (datedPilotLabel A y (a / S))
    J (V (trialColumnAt G S t a (idealPilotRow enabled (Q i) i v (if accept then none else some i)))) =
      if accept = enabled then
        trialReadRecordWriter D R last hR G S t a J (if accept then i else none) (V v) else 0 := by
  obtain ⟨z, rfl⟩ := hv
  let W := QG.Scalar.Laboratory.labRecordWriter D.toColumns R last hR
  have hBlank : loadRecord R last none 0 = 0 := by
    funext k
    by_cases hk : k ∈ recordAddresses R last
    · simp [loadRecord, hk, recordDigit]
    · simp [loadRecord, hk]
  have hZero : W none (D.V 0 z) = D.V 0 z := by
    rw [QG.Scalar.Laboratory.labRecordWriter_apply D.toColumns R last hR, hBlank]
  have hInput : Q i (D.V 0 z) = W i (D.V 0 z) :=
    (hQ i 0 z).trans (QG.Scalar.Laboratory.labRecordWriter_apply D.toColumns R last hR i 0 z).symm
  exact datedReadWriter_idealPilotRow none W Q (x.F.D (datedPilotLabel A y (a / S))) hGate
    (fun l ξ => DFunLike.congr_fun
      (labRecordWriter_commute_datedPilot D J hJ y (a / S) hOff R last hR hRecords l).eq.symm ξ)
    _ hZero enabled accept i hInput

/-- The main writer with the restarted gate is the same read isometry
as the origin press with the relative path. -/
theorem trialReadPressed_eq_mainReadPressed (D : Ordinary A) (s : Program)
    (G : ℝ → Unitary x.H x.H) (S t a : ℝ) (J : Unitary x.H x.H) :
    trialReadPressed D ((StageLayout.wiring n).origin s) (main_origin_live s) G S t a J =
      mainReadPressed D s (gateFromDate G (t / S)) S a J := by
  funext i
  exact LinearIsometry.ext fun _ => rfl

/-- On the main blank, the restarted main read gives exactly the two
dated ideal rows of any writer with the main ordinary occupation law. -/
theorem datedMainReadPressed_idealPilotRow (D : Ordinary A) (s : Program)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J) (hOff : ∀ i ∉ StageLayout.pilotModes n, y i (a / S) = 0)
    (hGate : ∀ ξ, x.F.D (datedPilotLabel A y (a / S)) (trialColumnAt G S t a ξ) =
      trialColumnAt G S t a (x.F.D (datedPilotLabel A y (a / S)) ξ))
    (Q : Lab.Letter → Iso x.H x.H)
    (hQ : ∀ l b z, Q l (D.V b z) = D.V (pressed ((StageLayout.wiring n).origin s) l b) z)
    {v : x.H.E} (hv : v ∈ range (D.V 0)) (accept : Bool) (i : Lab.Letter) :
    let V := x.F.D (datedPilotLabel A y (a / S))
    J (V (trialColumnAt G S t a (idealPilotRow s.accept (Q i) i v (if accept then none else some i)))) =
      if accept = s.accept then
        mainReadPressed D s (gateFromDate G (t / S)) S a J (if accept then i else (0, 0)) (V v) else 0 := by
  have hRails : ∀ i ∈ StageLayout.pilotModes n,
      i ∉ range (Function.uncurry ((StageLayout.wiring n).origin s)) := by
    change ∀ i ∈ StageLayout.pilotModes n, i ∉ range (Function.uncurry (StageLayout.origin s))
    obtain ⟨r, hr, _⟩ := StagePlacement.origin_rail (n := n) s
    rw [hr]
    rintro i hi ⟨⟨b, k⟩, rfl⟩
    exact rail_not_pilot r b k hi
  have h := datedTrialReadPressed_idealPilotRow D ((StageLayout.wiring n).origin s) (main_origin_live s)
    hRails hJ hOff hGate Q hQ hv s.accept accept i
  rw [trialReadPressed_eq_mainReadPressed] at h
  exact h

end QG.Scalar.Measurements.Laboratory
