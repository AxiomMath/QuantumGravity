import QG.Scalar.Laboratory.Communication.Offers.PilotCommutation
import QG.Scalar.Laboratory.Communication.Offers.PilotAddresses
import QG.Scalar.Laboratory.Communication.Offers.TrialOffers

/-! The ordinary pressed and record writers commute with a dated
displacement supported on the stage pilot modes. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing

set_option autoImplicit false

private theorem local_commutes_changeNumber {ι : Type} (s : Finset ι)
    (F : (ι → ℕ) → ι → ℕ) (hFixed : ∀ d i, i ∈ s → F d i = d i)
    (hLocal : ∀ d e i, d i = e i → F d i = F e i)
    (d : ι → ℕ) (i : ι) (hi : i ∈ s) (k : ℕ) :
    F (changeNumber d i k) = changeNumber (F d) i k := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [hFixed _ i hi]
    simp only [changeNumber, Function.update_self]
  · have hUpdate (a : ι → ℕ) : changeNumber a i k j = a j := by
      exact Function.update_of_ne hj _ _
    rw [hUpdate]
    exact hLocal _ _ _ (hUpdate d)

variable {c : Constants} {x : Realized c} {w : Field x} {n : ℕ}
  {A : OscFrame w (StageIndex n)} {D : Ordinary A}

private theorem stageWriter_commute_datedPilot (D : Ordinary A) (J : Unitary x.H x.H)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J) (y : Means (StageIndex n)) (t : ℝ)
    (hOff : ∀ i ∉ StageLayout.pilotModes n, y i t = 0)
    (R : Op x.H) (F : (StageIndex n → ℕ) → StageIndex n → ℕ)
    (hWrite : ∀ d v, R (D.V d v) = D.V (F d) v)
    (hFixed : ∀ d i, i ∈ StageLayout.pilotModes n → F d i = d i)
    (hLocal : ∀ d e i, d i = e i → F d i = F e i) :
    Commute R (unitaryOp (x.F.D (datedPilotLabel A y t))) :=
  ordinaryWriter_commute_datedPilot D J hJ _ y t hOff R F hWrite hFixed
    (local_commutes_changeNumber _ F hFixed hLocal)

private theorem stagePressed_commute_datedPilot (D : Ordinary A) (J : Unitary x.H x.H)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J) (y : Means (StageIndex n)) (t : ℝ)
    (hOff : ∀ i ∉ StageLayout.pilotModes n, y i t = 0)
    (I : Rails (StageIndex n)) (hI : ∀ i ∈ StageLayout.pilotModes n,
      i ∉ range (Function.uncurry I)) (l : Lab.Letter) (R : Op x.H)
    (hWrite : ∀ d v, R (D.V d v) = D.V (pressed I l d) v) :
    Commute R (unitaryOp (x.F.D (datedPilotLabel A y t))) := by
  refine stageWriter_commute_datedPilot D J hJ y t hOff R (pressed I l) hWrite
    (fun d i hi => QG.Scalar.Laboratory.labPressed_apply_off_rails I l d (hI i hi)) ?_
  intro d e i he
  unfold pressed
  rw [he]

private theorem stageRecord_commute_datedPilot (D : Ordinary A) (J : Unitary x.H x.H)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J) (y : Means (StageIndex n)) (t : ℝ)
    (hOff : ∀ i ∉ StageLayout.pilotModes n, y i t = 0)
    (R₀ : Writers (StageIndex n)) (last : Bool)
    (hR₀ : ∀ i ∈ StageLayout.pilotModes n, i ∉ recordAddresses R₀ last)
    (l : Flag) (R : Op x.H)
    (hWrite : ∀ d v, R (D.V d v) = D.V (loadRecord R₀ last l d) v) :
    Commute R (unitaryOp (x.F.D (datedPilotLabel A y t))) := by
  refine stageWriter_commute_datedPilot D J hJ y t hOff R (loadRecord R₀ last l) hWrite ?_ ?_
  · intro d i hi
    rw [loadRecord, dite_eq_right (hR₀ i hi)]
  · intro d e i he
    unfold loadRecord
    rw [he]

/-- Commutation for the native pressed writer on the ordinary carrier. -/
theorem labPressedWriter_commute_datedPilot (D : Ordinary A) (J : Unitary x.H x.H)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J) (y : Means (StageIndex n)) (t : ℝ)
    (hOff : ∀ i ∉ StageLayout.pilotModes n, y i t = 0)
    (I : Rails (StageIndex n)) (hLive : live I)
    (hI : ∀ i ∈ StageLayout.pilotModes n, i ∉ range (Function.uncurry I)) (l : Lab.Letter) :
    Commute (QG.Scalar.Laboratory.labPressedWriter D.toColumns I hLive l).toContinuousLinearMap
      (unitaryOp (x.F.D (datedPilotLabel A y t))) :=
  stagePressed_commute_datedPilot D J hJ y t hOff I hI l _
    (QG.Scalar.Laboratory.labPressedWriter_apply D.toColumns I hLive l)

/-- Commutation for the native record writer, with each input flag
retained as an actual record input. -/
theorem labRecordWriter_commute_datedPilot (D : Ordinary A) (J : Unitary x.H x.H)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J) (y : Means (StageIndex n)) (t : ℝ)
    (hOff : ∀ i ∉ StageLayout.pilotModes n, y i t = 0)
    (R : Writers (StageIndex n)) (last : Bool)
    (hLive : Function.Injective (Function.uncurry (R last)))
    (hR : ∀ i ∈ StageLayout.pilotModes n, i ∉ recordAddresses R last) (l : Flag) :
    Commute (QG.Scalar.Laboratory.labRecordWriter D.toColumns R last hLive l).toContinuousLinearMap
      (unitaryOp (x.F.D (datedPilotLabel A y t))) :=
  stageRecord_commute_datedPilot D J hJ y t hOff R last hR l _
    (QG.Scalar.Laboratory.labRecordWriter_apply D.toColumns R last hLive l)

variable {L₀ : Pilot (StageIndex n)} {W : Dials A L₀} {S t : ℝ} {tag : ℤ}

/-- Commutation for the writer of the actual main ordinary comparison. -/
theorem compared_write_commute_datedPilot {o : Opening A} (E : Compared D o W n S tag t)
    (J : Unitary x.H x.H) (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J) (y : Means (StageIndex n))
    (hOff : ∀ i ∉ StageLayout.pilotModes n, y i t = 0)
    (hI : ∀ i ∈ StageLayout.pilotModes n, i ∉ range (Function.uncurry o.input))
    (l : Lab.Letter) :
    Commute (E.write l).toContinuousLinearMap (unitaryOp (x.F.D (datedPilotLabel A y t))) :=
  stagePressed_commute_datedPilot D J hJ y t hOff o.input hI l _ (E.doubles l)

/-- Commutation for a pressed writer of the actual ordinary trial comparison. -/
theorem comparedTrial_pressed_write_commute_datedPilot (I : Rails (StageIndex n))
    {o : Fresh A (pressed I)} (E : ComparedTrial D o W n S tag t)
    (J : Unitary x.H x.H) (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J) (y : Means (StageIndex n))
    (hOff : ∀ i ∉ StageLayout.pilotModes n, y i t = 0)
    (hI : ∀ i ∈ StageLayout.pilotModes n, i ∉ range (Function.uncurry I))
    (l : Lab.Letter) :
    Commute (E.write l).toContinuousLinearMap (unitaryOp (x.F.D (datedPilotLabel A y t))) :=
  stagePressed_commute_datedPilot D J hJ y t hOff I hI l _ (E.doubles l)

/-- Commutation for a record writer of the actual ordinary trial comparison,
including the ready input `none`. -/
theorem comparedTrial_record_write_commute_datedPilot (R : Writers (StageIndex n)) (last : Bool)
    {o : Fresh A (loadRecord R last)} (E : ComparedTrial D o W n S tag t)
    (J : Unitary x.H x.H) (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J) (y : Means (StageIndex n))
    (hOff : ∀ i ∉ StageLayout.pilotModes n, y i t = 0)
    (hR : ∀ i ∈ StageLayout.pilotModes n, i ∉ recordAddresses R last) (l : Flag) :
    Commute (E.write l).toContinuousLinearMap (unitaryOp (x.F.D (datedPilotLabel A y t))) :=
  stageRecord_commute_datedPilot D J hJ y t hOff R last hR l _ (E.doubles l)

end QG.Scalar.Measurements.Laboratory
