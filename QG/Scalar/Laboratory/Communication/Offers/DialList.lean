import QG.Scalar.Laboratory.Communication.Offers.DialRows
import QG.Scalar.Laboratory.Communication.Offers.ProgrammeList
import QG.Scalar.Laboratory.Dials.DialOrdinaryColumns

/-! The full canonical ordinary programme list and its adjoint returns
preserve the same clock matrix units. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.DialList

open ScalarModel ScalarModel.Lab Boson Recognition Canonical.Timing Canonical.InstalledSupply
open QG.Scalar.Laboratory StageLayout
open private mainMeter trialTest standbyMeter pairedMeter memoryMeter recordMeter
  from QG.Scalar.Laboratory.Communication.Offers.ProgrammeList

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ}
  (E : Equipment w (physicalS j) n)

theorem ordinaryRows_commute_displacement {f : Amp} (hf : Amplitude f)
    (hOrth : ∀ i, pairAmp f (E.modes.q i) = 0 ∧ pairAmp f (E.modes.p i) = 0)
    {R : Op x.H} (hR : R ∈ E.ordinaryRows) :
    Commute (unitaryOp (E.B.displacement f)) R := by
  have press {P : Pilot (StageIndex n)} (M : LabJointPilotMeters E.modes P)
      (tag : ℤ) (I : Rails (StageIndex n)) (hI : live I) (l : Lab.Letter)
      (h : R ∈ (MeterWriter.mk M.ordinary tag
        (labPressedWriter E.D.toColumns I hI l)).rows n (physicalS j)) :
      Commute (unitaryOp (E.B.displacement f)) R :=
    DialRows.meterWriter_rows_commute_displacement _ P M.ordinary_axes (Lab.pressed I l)
      (labPressedWriter_apply E.D.toColumns I hI l) E.a E.B E.b E.hx hf hOrth h
  have record {P : Pilot (StageIndex n)} (M : LabJointPilotMeters E.modes P)
      (tag : ℤ) (W : Writers (StageIndex n)) (last : Bool)
      (hW : Function.Injective (Function.uncurry (W last))) (l : Flag)
      (h : R ∈ (MeterWriter.mk M.ordinary tag
        (labRecordWriter E.D.toColumns W last hW l)).rows n (physicalS j)) :
      Commute (unitaryOp (E.B.displacement f)) R :=
    DialRows.meterWriter_rows_commute_displacement _ P M.ordinary_axes (loadRecord W last l)
      (labRecordWriter_apply E.D.toColumns W last hW l) E.a E.B E.b E.hx hf hOrth h
  obtain ⟨M, hM, hR⟩ := mem_iUnion₂.mp hR
  rcases hM with ((((hMain | hStandby) | hPaired) | hMemory) | hRecord)
  · obtain ⟨⟨s, l⟩, rfl⟩ := hMain
    exact press (E.source s) (mainTag s) (origin s) (Equipment.origin_live s) l hR
  · obtain ⟨⟨z, direct, l⟩, rfl⟩ := hStandby
    exact press (E.trialMeter z direct) _ (station (if direct then 1 else 0)) (station_live _) l hR
  · obtain ⟨⟨z, direct, l⟩, rfl⟩ := hPaired
    exact press (E.trialMeter z direct) _
      (if direct then port (z.site.trial == .sender) .entry else side (z.site.trial == .sender))
      (by cases direct <;> exact rail_live _) l hR
  · obtain ⟨⟨z, last, l⟩, rfl⟩ := hMemory
    exact press (E.trialMeter z true) _
      (port (z.site.trial == .sender) (if last then .second else .first)) (rail_live _) l hR
  · obtain ⟨⟨z, last, l⟩, rfl⟩ := hRecord
    let sender := z.site.trial == .sender
    have hW : Function.Injective (Function.uncurry (writers (n := n) sender last)) :=
      fun a b he => congrArg Prod.snd (writers_injective sender (a₁ := (last, a)) (a₂ := (last, b)) he)
    exact record (E.trialMeter z true) _ (writers sender) last hW l hR

variable {r m : ℕ}
    (F : Canonical.Spares.Frame E.D m) (B : Canonical.Timing.DialBank x r)
    (hB : Canonical.Spares.disjointClock F B)
    (T : Columns x.H (Clock r → ℕ))
    (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i)

include hB hL in
theorem ordinaryRows_spectator {R : Op x.H} (hR : R ∈ E.ordinaryRows) :
    ∃ R₀ : Op T.rem, ∀ a v, R (T.V a v) = T.V a (R₀ v) :=
  DialRows.clock_spectator_of_displacements E.a E.B E.b E.hx F B hB T hL
    (fun _ hf hOrth => ordinaryRows_commute_displacement E hf hOrth hR)

include hB hL in
theorem ordinaryRows_commute {R : Op x.H} (hR : R ∈ E.ordinaryRows) :
    Commute (projector (T.V 0)) R ∧ ∀ a b,
      Commute ((T.V b).toContinuousLinearMap.comp (T.V a).toContinuousLinearMap.adjoint) R := by
  obtain ⟨R₀, h⟩ := ordinaryRows_spectator E F B hB T hL hR
  have hc a b := (labColumns_intertwiner_commutes T (R₀ := R₀) h a b).symm
  exact ⟨hc 0 0, hc⟩

private theorem clockMatrix_commute_adjoint {H : Hilbert} {κ : Type} (T : Columns H κ)
    {R : Op H}
    (h : ∀ a b, Commute ((T.V b).toContinuousLinearMap.comp (T.V a).toContinuousLinearMap.adjoint) R)
    (a b : κ) :
    Commute ((T.V b).toContinuousLinearMap.comp (T.V a).toContinuousLinearMap.adjoint) R.adjoint := by
  have ha := congrArg star (h b a).eq
  simpa only [Commute, SemiconjBy, star_mul, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint] using ha.symm

include hB hL in
theorem returns_commute {R : Op x.H} (hR : R ∈ returns E.ordinaryRows) :
    Commute (projector (T.V 0)) R ∧ ∀ a b,
      Commute ((T.V b).toContinuousLinearMap.comp (T.V a).toContinuousLinearMap.adjoint) R := by
  have hc (a b : Clock r → ℕ) :
      Commute ((T.V b).toContinuousLinearMap.comp (T.V a).toContinuousLinearMap.adjoint) R := by
    rcases hR with rfl | hR | ⟨⟨P, Q⟩, ⟨hP, hQ⟩, rfl⟩
    · exact Commute.one_right _
    · exact (ordinaryRows_commute E F B hB T hL hR).2 a b
    · exact (clockMatrix_commute_adjoint T (ordinaryRows_commute E F B hB T hL hP).2 a b).mul_right
        ((ordinaryRows_commute E F B hB T hL hQ).2 a b)
  exact ⟨hc 0 0, hc⟩

include hB hL in
/-- The Fourier lift uses the uncompressed column from vacuum to the
specified ordinary clock excitation. -/
theorem returns_commute_uncompressed {R : Op x.H} (hR : R ∈ returns E.ordinaryRows)
    (s : Preset) (k : Frequency r) :
    Commute R (labUncompressedColumn (T.V 0) (fun l => T.V (occupiedClock (s, l) false)) k) :=
  ((returns_commute E F B hB T hL hR).2 0 (occupiedClock (s,k) false)).symm

end QG.Scalar.Measurements.Laboratory.DialList
