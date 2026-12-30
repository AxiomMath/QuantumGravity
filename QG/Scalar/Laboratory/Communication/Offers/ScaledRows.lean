import QG.Scalar.Laboratory.Communication.Offers.ScaledGate
import QG.Scalar.Laboratory.Communication.Offers.ScaledMeans
import QG.Scalar.Laboratory.Communication.Offers.ProgrammeList
import QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents
import QG.Spectral.Transport

/-! Transport of the ordinary joint meters and their dated writer rows. -/

noncomputable section
open Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.ScaledRows

open ScalarModel ScalarModel.Lab Boson Recognition Canonical.Timing
open QG.Scalar.Laboratory
open private labOpeningAngle_trig_boundedBorel from QG.Scalar.Laboratory.Controls.LabOpeningAngleOperators

theorem joint_transport_of_axes {H : Hilbert} (U : Unitary H H)
    (M₀ M : Spectral H Values)
    (h : ∀ (i : Fin 10) (B : Set ℝ), MeasurableSet B →
      M.P {y | y i ∈ B} = carry U (M₀.P {y | y i ∈ B})) :
    Transported M₀ M U := by
  have hCoord (i : Fin 10) (B : Set ℝ) (hB : MeasurableSet B) :
      M.P ((fun y : Values => y i) ⁻¹' B) * U.toLinearIsometry.toContinuousLinearMap =
        U.toLinearIsometry.toContinuousLinearMap * M₀.P ((fun y : Values => y i) ⁻¹' B) := by
    apply ContinuousLinearMap.ext
    intro v
    change M.P {y | y i ∈ B} (U v) = U (M₀.P {y | y i ∈ B} v)
    rw [h i B hB, carryAt]
  intro B hB v
  have he := Scattering.jointEvent_intertwine_of_coordinates M M₀ U.toLinearIsometry.toContinuousLinearMap hCoord hB
  exact (DFunLike.congr_fun he v).symm

variable {c : Constants} {x : Realized c} {w₀ w : Field x} {L : ℝ}

theorem ordinaryMeter_transport {ι : Type} {A₀ : OscFrame w₀ ι} {A : OscFrame w ι}
    {P : Pilot ι} (a : Shear c) (B : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary B b) (hL : 0 < L)
    (hq : A.q = dilate L ∘ A₀.q) (M₀ : LabJointPilotMeters A₀ P)
    (M : LabJointPilotMeters A P) :
    Transported M₀.ordinary M.ordinary (B.scaling L) := by
  apply joint_transport_of_axes
  intro i V hV
  rw [M.ordinary_axes i V hV, M₀.ordinary_axes i V hV, ← boundedInd _ hV, ← boundedInd _ hV, hq]
  exact ScaledGate.bounded_freeΦ_scaling a B b hx hL (A₀.skew.1 (P i)).1 (indBB hV)

theorem stageMeter_transport {n : ℕ} (E₀ : Equipment w₀ 1 n) (E : Equipment w L n)
    {P : Pilot (StageIndex n)} (M₀ : LabJointPilotMeters E₀.modes P)
    (M : LabJointPilotMeters E.modes P) :
    Transported M₀.ordinary M.ordinary (E₀.B.scaling L) :=
  ordinaryMeter_transport E₀.a E₀.B E₀.b E₀.hx E.hS
    (StageScaling.axes_dilate E.hS E₀.axes E.axes).1 M₀ M

theorem pressedWriter_carry (B : Sectors x.H) (L : ℝ) {ι : Type}
    (D : Columns x.H (ι → ℕ)) (I : Rails ι) (hI : live I) (l : Lab.Letter) :
    (labPressedWriter (ScaledLadders.columns B L D) I hI l).toContinuousLinearMap =
      carry (B.scaling L) (labPressedWriter D I hI l).toContinuousLinearMap := by
  apply onTotal (labColumnTotal (ScaledLadders.columns B L D))
  rintro ⟨a, v⟩
  change labPressedWriter (ScaledLadders.columns B L D) I hI l
      ((ScaledLadders.columns B L D).V a v) =
    carry (B.scaling L) (labPressedWriter D I hI l).toContinuousLinearMap (B.scaling L (D.V a v))
  rw [labPressedWriter_apply, carryAt]
  change B.scaling L (D.V (Lab.pressed I l a) v) = B.scaling L (labPressedWriter D I hI l (D.V a v))
  exact congrArg (B.scaling L) (labPressedWriter_apply D I hI l a v).symm

theorem recordWriter_carry (B : Sectors x.H) (L : ℝ) {ι : Type}
    (D : Columns x.H (ι → ℕ)) (W : Writers ι) (last : Bool)
    (hW : Function.Injective (Function.uncurry (W last))) (f : Flag) :
    (labRecordWriter (ScaledLadders.columns B L D) W last hW f).toContinuousLinearMap =
      carry (B.scaling L) (labRecordWriter D W last hW f).toContinuousLinearMap := by
  apply onTotal (labColumnTotal (ScaledLadders.columns B L D))
  rintro ⟨a, v⟩
  change labRecordWriter (ScaledLadders.columns B L D) W last hW f
      ((ScaledLadders.columns B L D).V a v) =
    carry (B.scaling L) (labRecordWriter D W last hW f).toContinuousLinearMap (B.scaling L (D.V a v))
  rw [labRecordWriter_apply, carryAt]
  change B.scaling L (D.V (loadRecord W last f a) v) =
    B.scaling L (labRecordWriter D W last hW f (D.V a v))
  exact congrArg (B.scaling L) (labRecordWriter_apply D W last hW f a v).symm

section MeterWriter

variable {H : Hilbert} {U : Unitary H H} {T₀ T : MeterWriter H}
    (hMeter : Transported T₀.meter T.meter U) (hTag : T.tag = T₀.tag)

private theorem bounded_carry {M₀ M : Spectral H Values} (h : Transported M₀ M U)
    {p : Values → ℂ} (hp : IsBoundedBorel p) :
    M.bounded p = carry U (M₀.bounded p) := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨v, rfl⟩ := U.surjective v
  rw [carryAt]
  exact transferBounded (QG.Spectral.transportLaw h) hp v

include hMeter hTag in
theorem accept_scale (hL : L ≠ 0)
    (hWrite : T.write.toContinuousLinearMap = carry U T₀.write.toContinuousLinearMap)
    (n : ℕ) (t : ℝ) :
    T.accept n L (L*t) = carry U (T₀.accept n 1 t) := by
  have hp : IsBoundedBorel (labOpeningAngleSin n 1 T₀.tag t) :=
    labOpeningAngle_trig_boundedBorel n 1 T₀.tag t Real.sin Real.continuous_sin Real.abs_sin_le_one
  have he : labOpeningAngleSin n L T.tag (L*t) = labOpeningAngleSin n 1 T₀.tag t := by
    funext y
    simp only [labOpeningAngleSin, hTag, ScaledMeans.labOpeningAngle_scale hL]
  rw [MeterWriter.accept, MeterWriter.accept, hWrite, he, bounded_carry hMeter hp]
  exact (ContinuousLinearMap.ext (carryMul U _ _)).symm

include hMeter hTag in
theorem reject_scale (hL : L ≠ 0) (n : ℕ) (t : ℝ) :
    T.reject n L (L*t) = carry U (T₀.reject n 1 t) := by
  have hp : IsBoundedBorel (labOpeningAngleCos n 1 T₀.tag t) :=
    labOpeningAngle_trig_boundedBorel n 1 T₀.tag t Real.cos Real.continuous_cos Real.abs_cos_le_one
  have he : labOpeningAngleCos n L T.tag (L*t) = labOpeningAngleCos n 1 T₀.tag t := by
    funext y
    simp only [labOpeningAngleCos, hTag, ScaledMeans.labOpeningAngle_scale hL]
  rw [MeterWriter.reject, MeterWriter.reject, he]
  exact bounded_carry hMeter hp

include hMeter hTag in
theorem rows_scale (hL : 0 < L)
    (hWrite : T.write.toContinuousLinearMap = carry U T₀.write.toContinuousLinearMap)
    (n : ℕ) :
    carry U '' T₀.rows n 1 = T.rows n L := by
  have hDate (t : ℝ) : L*t ∈ Icc (-L) (4*L) ↔ t ∈ Icc (-1 : ℝ) (4*1) := by
    change -L ≤ L*t ∧ L*t ≤ 4*L ↔ -1 ≤ t ∧ t ≤ 4*1
    rw [show -L = L * -1 by ring, show 4*L = L*(4*1) by ring,
      mul_le_mul_iff_right₀ hL, mul_le_mul_iff_right₀ hL]
  have hDates : (fun t => L*t) '' Icc (-1 : ℝ) (4*1) = Icc (-L) (4*L) := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (hDate t).mpr ht
    · intro hu
      have he : L*(u/L) = u := by rw [mul_comm, div_mul_cancel₀ _ hL.ne']
      refine ⟨u/L, (hDate _).mp ?_, he⟩
      rwa [he]
  have hZero : carry U (0 : Op H) = 0 := by rw [← ScaledGate.carryLinear_apply, map_zero]
  simp only [MeterWriter.rows, image_insert_eq, hZero, image_union, ← hDates, image_image,
    ← accept_scale hMeter hTag hL.ne' hWrite, ← reject_scale hMeter hTag hL.ne']

end MeterWriter

variable {n : ℕ} (E₀ : Equipment w₀ 1 n) (E : Equipment w L n)

theorem stagePressed_rows_scale {P : Pilot (StageIndex n)}
    (M₀ : LabJointPilotMeters E₀.modes P) (M : LabJointPilotMeters E.modes P)
    (tag : ℤ) (I : Rails (StageIndex n)) (hI : live I) (l : Lab.Letter) :
    carry (E₀.B.scaling L) '' (MeterWriter.mk M₀.ordinary tag
      (labPressedWriter E₀.D.toColumns I hI l)).rows n 1 =
      (MeterWriter.mk M.ordinary tag
        (labPressedWriter (ScaledSpares.stageOrdinary E₀ E).toColumns I hI l)).rows n L :=
  rows_scale (U := E₀.B.scaling L)
    (T₀ := ⟨M₀.ordinary, tag, labPressedWriter E₀.D.toColumns I hI l⟩)
    (T := ⟨M.ordinary, tag, labPressedWriter (ScaledSpares.stageOrdinary E₀ E).toColumns I hI l⟩)
    (stageMeter_transport E₀ E M₀ M) rfl E.hS (pressedWriter_carry E₀.B L E₀.D.toColumns I hI l) n

theorem stageRecord_rows_scale {P : Pilot (StageIndex n)}
    (M₀ : LabJointPilotMeters E₀.modes P) (M : LabJointPilotMeters E.modes P)
    (tag : ℤ) (W : Writers (StageIndex n)) (last : Bool)
    (hW : Function.Injective (Function.uncurry (W last))) (f : Flag) :
    carry (E₀.B.scaling L) '' (MeterWriter.mk M₀.ordinary tag
      (labRecordWriter E₀.D.toColumns W last hW f)).rows n 1 =
      (MeterWriter.mk M.ordinary tag
        (labRecordWriter (ScaledSpares.stageOrdinary E₀ E).toColumns W last hW f)).rows n L :=
  rows_scale (U := E₀.B.scaling L)
    (T₀ := ⟨M₀.ordinary, tag, labRecordWriter E₀.D.toColumns W last hW f⟩)
    (T := ⟨M.ordinary, tag, labRecordWriter (ScaledSpares.stageOrdinary E₀ E).toColumns W last hW f⟩)
    (stageMeter_transport E₀ E M₀ M) rfl E.hS (recordWriter_carry E₀.B L E₀.D.toColumns W last hW f) n


/-- The main programme uses its installed ordinary source meter, tag,
and pressed origin writer at both scales. -/
theorem main_rows_scale (s : Program) (l : Lab.Letter) :
    carry (E₀.B.scaling L) '' (MeterWriter.mk (E₀.source s).ordinary (mainTag s)
      (labPressedWriter E₀.D.toColumns (StageLayout.origin s) (Equipment.origin_live s) l)).rows n 1 =
      (MeterWriter.mk (E.source s).ordinary (mainTag s)
        (labPressedWriter (ScaledSpares.stageOrdinary E₀ E).toColumns
          (StageLayout.origin s) (Equipment.origin_live s) l)).rows n L :=
  stagePressed_rows_scale E₀ E (E₀.source s) (E.source s) (mainTag s) _ _ l

/-- The entrance meter underlying the supplementary grid at any positive scale. -/
def trialEntranceMeter {w' : Field x} {S : ℝ} (F : Equipment w' S n) (z : Check) (direct : Bool) :
    LabJointPilotMeters F.modes (StageLayout.pilot (StageLayout.trialEntranceCenter F.hn z direct) 0) :=
  StageLighting.pilotMeters F.a F.B F.b F.hx (StageLayout.trialEntranceCenter F.hn z direct) 0

theorem trialEntranceMeter_eq {w' : Field x} {j : ℕ}
    (F : Equipment w' (physicalS j) n) (z : Check) (direct : Bool) :
    trialEntranceMeter F z direct = F.trialMeter z direct := rfl

/-- With the selected live rails, this gives the standby, paired, and memory rows. -/
theorem trialPressed_rows_scale (z : Check) (direct : Bool) (I : Rails (StageIndex n))
    (hI : live I) (l : Lab.Letter) :
    let tag := extraTag z (some direct)
    carry (E₀.B.scaling L) '' (MeterWriter.mk (trialEntranceMeter E₀ z direct).ordinary tag
      (labPressedWriter E₀.D.toColumns I hI l)).rows n 1 =
      (MeterWriter.mk (trialEntranceMeter E z direct).ordinary tag
        (labPressedWriter (ScaledSpares.stageOrdinary E₀ E).toColumns I hI l)).rows n L :=
  stagePressed_rows_scale E₀ E (trialEntranceMeter E₀ z direct) (trialEntranceMeter E z direct) _ I hI l

/-- The record rows use the actual record slots and retain the input flag. -/
theorem trialRecord_rows_scale (z : Check) (last : Bool) (f : Flag) :
    let tag := extraTag z (some true)
    let sender := z.site.trial == .sender
    let W := StageLayout.writers (n := n) sender
    have hW : Function.Injective (Function.uncurry (W last)) :=
      fun a b he => congrArg Prod.snd
        (StageLayout.writers_injective sender (a₁ := (last, a)) (a₂ := (last, b)) he)
    carry (E₀.B.scaling L) '' (MeterWriter.mk (trialEntranceMeter E₀ z true).ordinary tag
      (labRecordWriter E₀.D.toColumns W last hW f)).rows n 1 =
      (MeterWriter.mk (trialEntranceMeter E z true).ordinary tag
        (labRecordWriter (ScaledSpares.stageOrdinary E₀ E).toColumns W last hW f)).rows n L :=
  stageRecord_rows_scale E₀ E (trialEntranceMeter E₀ z true) (trialEntranceMeter E z true) _ _ last _ f

end QG.Scalar.Measurements.Laboratory.ScaledRows
