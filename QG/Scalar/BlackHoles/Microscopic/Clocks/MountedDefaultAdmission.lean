import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSelectedSource
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalFixedStageEarlyDefaults
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSelectedNativeLink

/-! The fixed-stage early contacts on the mounted shape chart. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BH.IdleLaw (Live)
open scoped Classical

namespace QG.Scalar.Microscopic.MountedDefaultAdmission

open PhysicalStationaryOpening (FixedStageEarlyContacts StageDesign)
open PhysicalCommonStageInterior (Fixed exists_fixed)
open PhysicalSelectedFilling (StageFilling)
open PhysicalSelectedTerminalBodies (Selected)
open PhysicalSelectedSource (Mounting mountedInputs)
open PhysicalSelectedFeed (Front BodyInputs mount inputs source_sameArmGram)
open PhysicalStationaryLink (source)
open PhysicalStationaryPackedInsertion (SameArmGram)
open PhysicalSelectedBodyWidth (width opening_bounds width_gt_ports)
open PhysicalInstalledFillingBodies (Installed exists_installed)
open PhysicalStationaryLevelFilling (MeshFilling)

open QG.Scalar.Evaporation.TerminalSignedTable (StageTests)

set_option autoImplicit false
set_option maxHeartbeats 1500000

universe u

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {b : Radius} {p : Body.Calibration b}
  {incidents : IncidentCalibration.OnInputs a}
  {τ A q maxTime : ℝ} {δ : ℕ → ℝ} {hmesh : mesh B.clock.s} {ready : ℕ → ℕ → Prop}
  {available : ℕ → PhysicalStationaryOpening.StageDesign → ℕ → Prop}
  {W : ∀ k, StageFilling B p τ k} {tests : StageTests.{u} B available} {hmax₀ : 0 < maxTime}
  (V : Selected (A := A) (q := q) (δ := δ) (hmesh := hmesh) (ready := ready) W tests hmax₀)
  {k n : ℕ} {D : StageDesign} (P : FixedStageEarlyContacts V.signed k D)
  (charts : PhysicalShapeDyads.Family B n) (copy : Fin n) (hf : charts.floor ≤ B.clock.s.floor)

local notation "T" => V.signed.family P.defaults charts copy hf
local notation "C" => width k D (StageFilling.count (W k))
local notation "floor" => V.signed.tail.floor

include hf in
/-- The mounted shape chart supplies the fixed scalar and hard dyad
floors. Only the body's actual width needs a separate bound. -/
theorem windows_of_width (s : Live B) {bodyWidth : ℝ}
    (hWidth : bodyWidth ≤ r s.val.1 ^ (1/10 : ℝ)) : PhysicalPolygonResidualSupport.Windows s.val bodyWidth := by
  have hdyad : 100 ≤ s.val.1 := charts.scalarFloor.trans (hf.trans s.property.1.1)
  have hR : (2 : ℝ)^20 ≤ r s.val.1 := by
    unfold r
    exact pow_le_pow_right₀ (by norm_num) ((by decide : 20 ≤ 100).trans hdyad)
  have hR₁ : 1 ≤ r s.val.1 := (by norm_num : (1 : ℝ) ≤ (2:ℝ)^20).trans hR
  have h32 : (32 : ℝ) ≤ r s.val.1 ^ (1/4 : ℝ) := by
    have he : ((2 : ℝ)^20)^(1/4 : ℝ) = 32 := by
      rw [← Real.rpow_natCast _ 20, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      change (2 : ℝ) ^ ((20 : ℝ) * (1/4 : ℝ)) = 32
      rw [show (20 : ℝ) * (1/4) = (5 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [← he]
    exact Real.rpow_le_rpow (by positivity) hR (by norm_num)
  exact ⟨(by norm_num : (2 : ℝ) < 32).trans_le
      (h32.trans (Real.rpow_le_rpow_of_exponent_le hR₁ (by norm_num))),
    (by norm_num : (25 : ℝ) ≤ 32).trans
      (h32.trans (Real.rpow_le_rpow_of_exponent_le hR₁ (by norm_num))), hWidth⟩

/-- The normalized filling, the residual width cap and the physical
geometry on the literal early opening. -/
structure PointData (s : Live B) where
  filling : MeshFilling p ((T).table.atKey s) τ (C/2)
    (W k).rate (W k).count (W k).exteriorRadius (W k).bound
  widthBound : C ≤ r s.val.1 ^ (1/10 : ℝ)
  geometry : PhysicalLargeBodyOpening.Geometry (s := s.val) τ C (C/2)

/-- Fixed-stage readiness pays the literal early opening at any ready
early dyad, through its original contact and mesh. -/
theorem pointData_of_ready (s : Live B) (_hs : s.val.1 < floor)
    (hReady : (W k).Ready D s.val.1) :
    Nonempty (PointData V P charts copy hf s) := by
  have hRate : ((T).table.atKey s).d.rate ≤ (QG.Scalar.Records.refiningMesh k).rate := by
    rw [(P.family_slots_early charts copy hf s _hs).2]
    exact le_rfl
  obtain ⟨hWin, hGeo⟩ := hReady.1.keys s rfl
  obtain ⟨filling⟩ := hReady.2 s rfl ((T).table.atKey s) hRate
  exact ⟨⟨filling,hWin.bodyBound,hGeo⟩⟩

/-- A single fixed-stage geometric and filling cutoff is sufficient.
The actual early dyads must be checked against this cutoff individually. -/
theorem eventually_pointData (hτ : τ ∈ Ioc 0 (1/2048)) :
    ∀ᶠ j in atTop, ∀ (s : Live B), s.val.1 = j →
      s.val.1 < floor → Nonempty (PointData V P charts copy hf s) := by
  filter_upwards [(W k).eventually_ready hτ.1 (hτ.2.trans (by norm_num)) D]
    with j hj s hKey hs
  exact pointData_of_ready V P charts copy hf s hs (hKey.symm ▸ hj)

/-- If the original registered clock floor already exceeds the fixed-stage
cutoff, no pointwise body or date tests are needed for the supplied contacts. -/
theorem fixedStage_cutoff (hτ : τ ∈ Ioc 0 (1/2048)) :
    ∃ N : ℕ, N ≤ B.clock.s.floor →
      (∀ s : Live B, s.val.1 < floor → Nonempty (PointData V P charts copy hf s)) ∧
      P.defaults.DatedExitReady := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_pointData V P charts copy hf hτ).and
      (D.eventually_datedExitReady (B := B) k))
  refine ⟨N, fun hClock => ⟨?_, ?_⟩⟩
  · intro s hs
    exact (hN s.val.1 (hClock.trans s.property.1.1)).1 s rfl hs
  · intro s hs
    have h := (hN s.val.1 (hClock.trans s.property.1.1)).2 s rfl (P.layout s hs)
    refine ⟨h.1, ?_⟩
    exact (Nat.add_le_add_right (P.contact s hs).cutoff_le _).trans h.2

private theorem bodyRange (hτ : τ ∈ Ioc 0 (1/2048)) : 1 < C ∧ τ ∈ Ioc 0 (1/2048) :=
  ⟨(by norm_num : (1 : ℝ) < 392).trans (width_gt_ports k D (W k).count), hτ⟩

variable (hard : Fixed B p τ k D (W k).rate (W k).count
  (W k).exteriorRadius (W k).bound)

/-- On the unchanged early contact, the original port and mesh margins
supply the same stored assembly used by the selected chart. -/
def installed (assigned : Assigned x f) (hτ : τ ∈ Ioc 0 (1/2048)) (s : Live B)
    (hs : s.val.1 < floor) (data : PointData V P charts copy hf s) :
    Installed data.filling assigned (bodyRange (W := W) (k := k) (D := D) hτ) hard.hard := by
  obtain ⟨hPorts, hMesh, _⟩ := opening_bounds T (P.contact s hs)
    (P.family_input_early charts copy hf s hs) (W k).count
  exact Classical.choice (exists_installed data.filling assigned (bodyRange (W := W) (k := k) (D := D) hτ)
    (by linarith only [(bodyRange (W := W) (k := k) (D := D) hτ).1]) data.geometry hPorts hMesh hard.hard_physical)

/-- Mount the fixed-stage prefix and selected policy on the one shape chart.
The old front and dated exit are retained on the literal opening. -/
def mounting (assigned : Assigned x f) (hτ : τ ∈ Ioc 0 (1/2048))
    (front : ∀ s : Live B, Front incidents T s)
    (data : ∀ s : Live B, s.val.1 < floor → PointData V P charts copy hf s)
    (hExit : P.defaults.DatedExitReady) : Mounting V P.defaults charts copy hf incidents where
  assigned := assigned
  τRange := hτ
  front := front
  earlyBodies s hs :=
    let X := installed V P charts copy hf hard assigned hτ s hs (data s hs)
    ⟨X.stage.bodies, X.stage.assembly.install⟩
  earlyExit := hExit

/-- At an early key the assembled native feed uses the very same body
that supplies the isolated filling Gram. -/
theorem mounted_early (assigned : Assigned x f) (hτ : τ ∈ Ioc 0 (1/2048))
    (front : ∀ s : Live B, Front incidents T s)
    (data : ∀ s : Live B, s.val.1 < floor → PointData V P charts copy hf s)
    (hExit : P.defaults.DatedExitReady) (s : Live B) (hs : s.val.1 < floor) :
    let X := installed V P charts copy hf hard assigned hτ s hs (data s hs)
    let M := mounting V P charts copy hf hard assigned hτ front data hExit
    mountedInputs V P.defaults charts copy hf M s =
      inputs (front s) X.stage (PhysicalSelectedSource.datedExit V P.defaults charts copy hf hExit s) :=
  dite_eq_right (Nat.not_le.mpr hs)

variable [SFinite (a.released.placement (r 0)).labelMeasure]
  [∀ s : Live B, IsSeparable (a.released.placement (r s.val.1)).labelMeasure]
  [∀ s : Live B, SFinite (a.released.placement (r s.val.1)).labelMeasure]

local notation "nativeReads" => ReleasedClockResolution.nativeOpeningReads incidents

/-- The pointwise early clauses of the native-link admission for the default prefix on the
exact mounted chart. -/
theorem earlyAdmission (assigned : Assigned x f) (hτ : τ ∈ Ioc 0 (1/2048))
    (front : ∀ s : Live B, Front incidents T s)
    (data : ∀ s : Live B, s.val.1 < floor → PointData V P charts copy hf s)
    (hExit : P.defaults.DatedExitReady) (s : Live B) (_hs : s.val.1 < floor) :
    let M := mounting V P charts copy hf hard assigned hτ front data hExit
    let G := source nativeReads (mountedInputs V P.defaults charts copy hf M)
    PhysicalPolygonResidualSupport.Windows s.val (G s).bodies.C ∧ SameArmGram T s (G s) ∧
      ∀ m, m ≤ ((T).table.atKey s).initial → IdleLaw.threshold s.val < IdleLaw.mass s.val m →
        LargeBodyReads.Separation s.val (IdleLaw.mass s.val m) (G s).bodies.C := by
  intro M G
  let U := mountedInputs V P.defaults charts copy hf M
  let X := installed V P charts copy hf hard assigned hτ s _hs (data s _hs)
  let dated := PhysicalSelectedSource.datedExit V P.defaults charts copy hf hExit s
  have hU : U s = inputs (front s) X.stage dated :=
    mounted_early V P charts copy hf hard assigned hτ front data hExit s _hs
  have hAxes := (PhysicalSelectedFeed.source_axes nativeReads U (front s) X.stage dated hU).1
  have hC : (G s).bodies.C = C :=
    (congrArg (fun bodies : QG.Canonical.BH.IdleLaw.Bodies p ((T).table.atKey s) => bodies.C) hAxes).trans
      X.stage.bandBudget
  have hWin : PhysicalPolygonResidualSupport.Windows s.val (G s).bodies.C :=
    hC.symm ▸ windows_of_width charts hf s (data s _hs).widthBound
  have hDyad : 25 ≤ s.val.1 := (Nat.le_add_right 25 75).trans
    (charts.scalarFloor.trans (hf.trans s.property.1.1))
  exact ⟨hWin, source_sameArmGram nativeReads U (data s _hs).filling assigned (bodyRange (W := W) (k := k) (D := D) hτ)
    X (front s) dated hU (data s _hs).geometry hWin hDyad,
    fun m _ hm => hC.symm ▸ (data s _hs).geometry.separation ⟨m,hm⟩⟩

/-- The constructor supplies exactly the native terminal link's
admission predicate on the early prefix. -/
theorem defaultAdmission (assigned : Assigned x f) (hτ : τ ∈ Ioc 0 (1/2048))
    (front : ∀ s : Live B, Front incidents T s)
    (data : ∀ s : Live B, s.val.1 < floor → PointData V P charts copy hf s)
    (hExit : P.defaults.DatedExitReady) :
    PhysicalSelectedNativeLink.DefaultAdmission V P.defaults charts copy hf
      (mounting V P charts copy hf hard assigned hτ front data hExit) :=
  earlyAdmission V P charts copy hf hard assigned hτ front data hExit

/-- A clock floor beyond the fixed-stage threshold supplies the physical
bodies and dated exit for the original early contacts. The mounting
retains the given front and the same selected tail. -/
theorem exists_mounting_after_floor (assigned : Assigned x f) (hτ : τ ∈ Ioc 0 (1/2048))
    (front : ∀ s : Live B, Front incidents T s) :
    ∃ N : ℕ, N ≤ B.clock.s.floor →
      ∃ M : Mounting V P.defaults charts copy hf incidents,
        (∀ s : Live B, M.front s = front s) ∧
        PhysicalSelectedNativeLink.DefaultAdmission V P.defaults charts copy hf M := by
  obtain ⟨N, hN⟩ := fixedStage_cutoff V P charts copy hf hτ
  refine ⟨N, fun hFloor => ?_⟩
  obtain ⟨data, dates⟩ := hN hFloor
  let bodies (s : Live B) (hs : s.val.1 < floor) := Classical.choice (data s hs)
  obtain ⟨H⟩ := exists_fixed (B := B) p k D hτ.1 hτ.2 (W k).count_pos.le
    (W k).exteriorRadius_pos (W k).exteriorRadius_lt (rate := (W k).rate) (bd := (W k).bound)
  exact ⟨mounting V P charts copy hf H assigned hτ front bodies dates, fun _ => rfl,
    defaultAdmission V P charts copy hf H assigned hτ front bodies dates⟩

omit P in
/-- The stage-zero contact supplies its own dated exit. The one
stage-zero readiness bound suffices for the actual early bodies
on that table, including the full signed admission. -/
theorem exists_stageZero_mounting_at {D₀ : StageDesign}
    (P₀ : FixedStageEarlyContacts V.signed 0 D₀)
    (assigned : Assigned x f) (hτ : τ ∈ Ioc 0 (1/2048))
    (front : ∀ s : Live B, Front incidents (V.signed.family P₀.defaults charts copy hf) s)
    (ready : ∀ j ≥ B.clock.s.floor, (W 0).Ready D₀ j) :
    ∃ M : Mounting V P₀.defaults charts copy hf incidents,
      (∀ s : Live B, M.front s = front s) ∧
      PhysicalSelectedNativeLink.DefaultAdmission V P₀.defaults charts copy hf M := by
  let data (s : Live B) (hs : s.val.1 < floor) :=
    Classical.choice (pointData_of_ready V P₀ charts copy hf s hs (ready _ s.property.1.1))
  let dates := P₀.datedExitReady_stage_zero
  obtain ⟨H⟩ := exists_fixed (B := B) p 0 D₀ hτ.1 hτ.2 (W 0).count_pos.le
    (W 0).exteriorRadius_pos (W 0).exteriorRadius_lt (rate := (W 0).rate) (bd := (W 0).bound)
  exact ⟨mounting V P₀ charts copy hf H assigned hτ front data dates, fun _ => rfl,
    defaultAdmission V P₀ charts copy hf H assigned hτ front data dates⟩

/-- On the common design the stage-zero readiness of the selected
filling suffices for mounting the early contacts. -/
theorem exists_stageZero_mounting (P₀ : FixedStageEarlyContacts V.signed 0)
    (assigned : Assigned x f) (hτ : τ ∈ Ioc 0 (1/2048))
    (front : ∀ s : Live B, Front incidents (V.signed.family P₀.defaults charts copy hf) s)
    (ready : ∀ j ≥ B.clock.s.floor, (W 0).Ready (V.signed.design 0) j) :
    ∃ M : Mounting V P₀.defaults charts copy hf incidents,
      (∀ s : Live B, M.front s = front s) ∧
      PhysicalSelectedNativeLink.DefaultAdmission V P₀.defaults charts copy hf M :=
  exists_stageZero_mounting_at V charts copy hf P₀ assigned hτ front ready

end QG.Scalar.Microscopic.MountedDefaultAdmission
