import QG.Scalar.Measurements.Laboratory.ElementaryCut
import QG.Scalar.Laboratory.Communication.Offers.ScaledList

/-! The ordinary entrance lists are independent of the physical identification,
including the joint pilot spectra chosen for the installed measurements. -/

noncomputable section
open Set

namespace QG.Scalar.Measurements.Laboratory.Registration

open ScalarModel ScalarModel.Lab Boson Witness Recognition Canonical.Timing QG.Scalar.Laboratory StageLayout
open QG.Approximation Scattering.RadialRegistration
open private MeterIndex meterAt rows_eq_iUnion from QG.Scalar.Laboratory.Communication.Offers.ScaledList

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {c : Constants} (r : Registration c) {n : ℕ}
  (E : Equipment (baseField c) (physicalS 0) n) (E' : Equipment r.field (physicalS 0) n)
  (hq : E'.modes.q = E.modes.q) (hD : E'.D.toColumns = E.D.toColumns)

private theorem same_rows {H : Hilbert} (M M' : Spectral H Values)
    (hm : ∀ (i : Fin 10) (V : Set ℝ), MeasurableSet V →
      M'.P {y | y i ∈ V} = M.P {y | y i ∈ V})
    (tag : ℤ) (W : Iso H H) (n : ℕ) :
    (MeterWriter.mk M tag W).rows n 1 = (MeterWriter.mk M' tag W).rows n 1 := by
  let U : Unitary H H := LinearIsometryEquiv.refl ℂ _
  have hId : carry U = id := by
    funext Q
    exact ContinuousLinearMap.ext fun v => carryAt U Q v
  have ht : Transported M M' U := by
    apply ScaledRows.joint_transport_of_axes
    rw [hId]
    exact hm
  have h := ScaledRows.rows_scale (T₀ := ⟨M, tag, W⟩)
    (T := ⟨M', tag, W⟩) ht rfl zero_lt_one (by rw [hId]; rfl) n
  rwa [hId, image_id] at h

include hq in
private theorem meter_rows {P : Pilot (StageIndex n)}
    (M : LabJointPilotMeters E.modes P) (M' : LabJointPilotMeters E'.modes P)
    (tag : ℤ) (W : Iso completedHilbert completedHilbert) :
    (MeterWriter.mk M.ordinary tag W).rows n 1 = (MeterWriter.mk M'.ordinary tag W).rows n 1 := by
  refine same_rows M.ordinary M'.ordinary ?_ tag W n
  intro i V hV
  have h := M'.ordinary_axes i V hV
  rw [hq] at h
  exact h.trans (M.ordinary_axes i V hV).symm

include hq hD in
theorem rows :
    Equipment.ordinaryRows (j := 0) E = Equipment.ordinaryRows (j := 0) E' := by
  rw [rows_eq_iUnion (j := 0) E, rows_eq_iUnion (j := 0) E']
  apply iUnion_congr
  have press {P : Pilot (StageIndex n)} (M : LabJointPilotMeters E.modes P)
      (M' : LabJointPilotMeters E'.modes P) (tag : ℤ) (I : Rails (StageIndex n))
      (hI : live I) (l : Lab.Letter) :
      (MeterWriter.mk M.ordinary tag (labPressedWriter E.D.toColumns I hI l)).rows n 1 =
        (MeterWriter.mk M'.ordinary tag (labPressedWriter E'.D.toColumns I hI l)).rows n 1 := by
    rw [hD]
    exact r.meter_rows E E' hq M M' tag _
  rintro ((((⟨s,l⟩ | ⟨z,d,l⟩) | ⟨z,d,l⟩) | ⟨z,last,l⟩) | ⟨z,last,l⟩)
  · exact press (E.source s) (E'.source s) (mainTag s) (origin s) (Equipment.origin_live s) l
  · exact press (E.trialMeter (j := 0) z d) (E'.trialMeter (j := 0) z d) (extraTag z (some d))
      (station (if d then 1 else 0)) (station_live _) l
  · exact press (E.trialMeter (j := 0) z d) (E'.trialMeter (j := 0) z d) (extraTag z (some d))
      (if d then port (z.site.trial == .sender) .entry else side (z.site.trial == .sender))
      (by cases d <;> exact rail_live _) l
  · exact press (E.trialMeter (j := 0) z true) (E'.trialMeter (j := 0) z true) (extraTag z (some true))
      (port (z.site.trial == .sender) (if last then .second else .first)) (rail_live _) l
  · let sender := z.site.trial == .sender
    have hW : Function.Injective (Function.uncurry (writers (n := n) sender last)) :=
      fun a b he => congrArg Prod.snd (writers_injective sender (a₁ := (last,a)) (a₂ := (last,b)) he)
    let M := E.trialMeter (j := 0) z true
    let M' := E'.trialMeter (j := 0) z true
    let tag := extraTag z (some true)
    change (MeterWriter.mk M.ordinary tag (labRecordWriter E.D.toColumns (writers sender) last hW l)).rows n 1 =
      (MeterWriter.mk M'.ordinary tag (labRecordWriter E'.D.toColumns (writers sender) last hW l)).rows n 1
    rw [hD]
    exact r.meter_rows E E' hq M M' tag _

end QG.Scalar.Measurements.Laboratory.Registration
