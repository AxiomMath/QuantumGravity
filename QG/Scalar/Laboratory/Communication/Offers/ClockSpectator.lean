import QG.Scalar.Laboratory.Communication.Offers.PilotConstant
import QG.Scalar.Laboratory.Communication.Offers.DialList
import QG.Scalar.Laboratory.Communication.WorkingSpace.OccupationSeries
import QG.Scalar.Laboratory.Communication.Offers.ShiftedPilot

/-! The dated uncompressed clock sum commutes with operators on the untouched factor. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition Canonical.Timing Canonical.InstalledSupply
open ScalarModel.Lab (Means Ordinary Step)
open private labDisplacements_commute from QG.Scalar.Laboratory.Controls.LabComparedDial
open private pair_finset_sum from QG.Scalar.Laboratory.Controls.WorkingCorrection

set_option autoImplicit false

variable {c : Constants} {x : Realized c}
  {w' : Field x} {ι' : Type} [Fintype ι'] {A' : OscFrame w' ι'} {O : Ordinary A'}
  {S ε : ℝ} {y' : Means ι'} {g : List (Step ι')} {slots : List (ℝ × ℝ)} {r : ℕ}
  (C : Circle O S ε y' g slots) (T : Columns x.H (Clock r → ℕ))

private theorem uncompressedClockSum_commute_spectator {R : Op x.H} {R₀ : Op T.rem}
    (hR : ∀ i v, R (T.V i v) = T.V i (R₀ v)) (s : Preset) (u : ℝ) :
    Commute R (uncompressedClockSum C T s u) := by
  unfold uncompressedClockSum
  exact Commute.sum_right _ _ _ fun k _ =>
    (QG.Scalar.Laboratory.labColumns_intertwiner_commutes T hR 0 (QG.Scalar.Laboratory.occupiedClock (s, k) false)).smul_right _

variable {w : Field x}
  (a : Shear c) (K : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary K b)
  (B : DialBank x r)
  (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
    (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i)

include hx hL in
/-- Commutation with both displacement lines of each ordinary and mate
clock mode suffices for commutation with the whole dated sum. -/
theorem uncompressedClockSum_commute_lines {R : Op x.H}
    (hR : ∀ i (t : ℝ),
      Commute R (unitaryOp (K.displacement (t • modeQ (clockAmp B i)))) ∧
      Commute R (unitaryOp (K.displacement (t • modeP (clockAmp B i)))))
    (s : Preset) (u : ℝ) : Commute R (uncompressedClockSum C T s u) := by
  let _ : Finite Preset := Fields.preset_finite
  let _ : Fintype (Clock r) := Fintype.ofFinite _
  obtain ⟨G, hGq, hGp⟩ := Fields.oscillatorFrame a K b hx w (QG.Scalar.Laboratory.clockAmp_shift B)
  let D : Ordinary G := ⟨T, by
    intro i d v
    simpa only [hGq, hGp, Function.comp_apply, LinearIsometryEquiv.coe_refl, id_eq] using hL i d v⟩
  have hQ (i : Clock r) := Fields.field_ordinary x a K b hx w (G.skew.1 i).1
  have hP (i : Clock r) := Fields.field_ordinary x a K b hx w (G.skew.1 i).2
  obtain ⟨R₀, hR₀⟩ := QG.Scalar.Laboratory.labOrdinary_spectator_of_lines D R hQ hP
    (fun i t => by simpa only [hGq, hGp, Function.comp_apply] using hR i t)
  exact uncompressedClockSum_commute_spectator C T hR₀ s u

variable {ι : Type} {A : OscFrame w ι} {D : Ordinary A} {m : ℕ}
  (F : Canonical.Spares.Frame D m) (hB : Canonical.Spares.disjointClock F B)

include hx hL hB in
private theorem uncompressedClockSum_commute_displacements {R : Op x.H}
    (hR : ∀ f, Amplitude f → (∀ i, pairAmp f (A.q i) = 0 ∧ pairAmp f (A.p i) = 0) →
      Commute (unitaryOp (K.displacement f)) R) (s : Preset) (u : ℝ) :
    Commute R (uncompressedClockSum C T s u) := by
  obtain ⟨R₀, hR₀⟩ := DialRows.clock_spectator_of_displacements a K b hx F B hB T hL hR
  exact uncompressedClockSum_commute_spectator C T hR₀ s u

variable [Fintype ι]

include hx hL hB in
/-- The full dated clock sum is a spectator for each working matrix unit. -/
theorem uncompressedClockSum_commute_matrixUnit (d e : ι → ℕ) (s : Preset) (u : ℝ) :
    Commute (OccupationSeries.matrixUnit D.toColumns d e) (uncompressedClockSum C T s u) := by
  apply uncompressedClockSum_commute_displacements C T a K b hx B hL F hB _ s u
  intro f hf hOrth
  have hQ (i : ι) := Fields.field_ordinary x a K b hx w (A.skew.1 i).1
  have hP (i : ι) := Fields.field_ordinary x a K b hx w (A.skew.1 i).2
  have hLine (t : ℝ) (z : Amp) (hz : Amplitude z) (hPair : pairAmp f z = 0) :
      Commute (unitaryOp (K.displacement f)) (unitaryOp (K.displacement (t • z))) := by
    apply labDisplacements_commute K hf (amplitude_smul (t : ℂ) hz)
    rw [pair_smul_right, hPair, mul_zero]
  obtain ⟨R₀, hR₀⟩ := QG.Scalar.Laboratory.labOrdinary_spectator_of_lines D (unitaryOp (K.displacement f)) hQ hP
    (fun i t => ⟨hLine t _ (A.skew.1 i).1 (hOrth i).1, hLine t _ (A.skew.1 i).2 (hOrth i).2⟩)
  exact QG.Scalar.Laboratory.labColumns_intertwiner_commutes D.toColumns hR₀ e d

include hx hL hB in
/-- The dated pilot displacement is on the working momentum lines,
so it commutes with the clock sum at every pair of dates. -/
theorem uncompressedClockSum_commute_datedPilot (y : Means ι) (t : ℝ) (s : Preset) (u : ℝ) :
    Commute (unitaryOp (x.F.D (datedPilotLabel A y t))) (uncompressedClockSum C T s u) := by
  rw [show x.F.D = K.displacement from congrArg (fun x : BoundaryData c x.H => x.fock.D) hx]
  apply uncompressedClockSum_commute_displacements C T a K b hx B hL F hB _ s u
  intro f hf hOrth
  apply labDisplacements_commute K hf (datedPilotLabel_valid A y t)
  unfold datedPilotLabel
  have hValid (i : ι) : Amplitude ((-y i t) • A.p i) :=
    amplitude_smul ((-y i t : ℝ) : ℂ) (A.skew.1 i).2
  rw [pair_finset_sum _ _ hf (fun i _ => hValid i)]
  apply Finset.sum_eq_zero
  intro i _
  change pairAmp f (((-y i t : ℝ) : ℂ) • A.p i) = 0
  rw [pair_smul_right, (hOrth i).2, mul_zero]

include hx hL hB in
/-- The dated clock sum sends the working zero column into itself. -/
theorem uncompressedClockSum_mapsTo_workingZero (s : Preset) (u : ℝ) :
    MapsTo (uncompressedClockSum C T s u) (range (D.V 0)) (range (D.V 0)) := by
  let Q := OccupationSeries.matrixUnit D.toColumns 0 0
  let W := uncompressedClockSum C T s u
  have hComm : Commute Q W :=
    uncompressedClockSum_commute_matrixUnit C T a K b hx B hL F hB 0 0 s u
  intro v hv
  obtain ⟨z, rfl⟩ := hv
  have hFix : Q (D.V 0 z) = D.V 0 z := by
    change D.V 0 ((D.V 0).toContinuousLinearMap.adjoint (D.V 0 z)) = D.V 0 z
    rw [adjointIso]
  exact ⟨(D.V 0).toContinuousLinearMap.adjoint (W (D.V 0 z)),
    (DFunLike.congr_fun hComm.eq (D.V 0 z)).trans (congrArg W hFix)⟩

end QG.Scalar.Measurements.Laboratory
