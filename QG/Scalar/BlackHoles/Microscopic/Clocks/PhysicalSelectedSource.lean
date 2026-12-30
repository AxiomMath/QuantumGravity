import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSelectedTerminalBodies
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSelectedFeed
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryTravelCover

/-! A common native feed with the normalized body, stored partner
and the original admitted front at each selected opening. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Canonical.BH.IdleLaw (Feed Exit Live)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalSelectedSource

open PhysicalStationaryOpening (EarlyRoundedDefaults)
open PhysicalSelectedFilling (StageFilling)
open PhysicalSelectedTerminalBodies (Selected)
open PhysicalSelectedBodyWidth (width opening_bounds)
open PhysicalSelectedFeed (Front BodyInputs mount inputs source_axes source_sameArmGram)
open PhysicalStationaryLink (FeedInputs source)
open PhysicalStationaryPackedInsertion (SameArmGram)
open PhysicalPolygonResidualSupport (Windows)
open OpeningInactiveStore (ReleasedRead)
open QG.Scalar.Evaporation.TerminalSignedTable (StageTests)
open private eventually_roundedCutoffExponent_le from QG.Scalar.BlackHoles.Microscopic.Residence.RoundedStageTable

set_option autoImplicit false
set_option maxHeartbeats 1400000

universe u

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {b : Radius} {p : Body.Calibration b}
  {incidents : IncidentCalibration.OnInputs a}
  {τ A q maxTime : ℝ} {δ : ℕ → ℝ} {hmesh : mesh B.clock.s} {ready : ℕ → ℕ → Prop}
  {available : ℕ → PhysicalStationaryOpening.StageDesign → ℕ → Prop}
  {W : ∀ k, StageFilling B p τ k} {tests : StageTests.{u} B available} {hmax₀ : 0 < maxTime}
  (V : Selected (A := A) (q := q) (δ := δ) (hmesh := hmesh) (ready := ready) W tests hmax₀)
  (defaults : EarlyRoundedDefaults V.signed.tail) {copies : ℕ}
  (charts : PhysicalShapeDyads.Family B copies) (copy : Fin copies)
  (hf : charts.floor ≤ B.clock.s.floor)

local notation "T" => V.signed.family defaults charts copy hf
local notation "openingAt" => QG.Canonical.BH.IdleLaw.Table.atKey (PhysicalStationaryOpening.Family.table T)
local notation "stage" => V.signed.tail.stage
local notation "D" => V.signed.design
local notation "floor" => V.signed.tail.floor

/-- Decode the exact terminal bands of the same draw. Only the finite
default prefix requires a separate date certificate. -/
def datedExit (hEarly : defaults.DatedExitReady) (key : Live B) :
    Exit (openingAt key) :=
  V.signed.tail.datedExit defaults V.datedReady hEarly charts copy hf key

/-- Per-key witness of the filling, hard shell and full stored angular
partner selected on the exact opening of the signed tail. -/
structure MountedColumns (hfactors : Assigned x f) (key : Live B) where
  filling : PhysicalStationaryLevelFilling.MeshFilling p (openingAt key) τ
    (width (stage key.val.1) (D (stage key.val.1)) (W (stage key.val.1)).count / 2)
    (W (stage key.val.1)).rate (W (stage key.val.1)).count (W (stage key.val.1)).exteriorRadius
    (W (stage key.val.1)).bound
  range : 1 < width (stage key.val.1) (D (stage key.val.1)) (W (stage key.val.1)).count ∧
    τ ∈ Ioc 0 (1 / 2048)
  placed : PhysicalInstalledFillingBodies.Installed filling hfactors range (V.hard (stage key.val.1)).hard

/-- Choose the actual body and both partner banks on each selected late
opening. Every projection of `MountedColumns` refers to this one witness. -/
def columns (hfactors : Assigned x f) (hτ : τ ∈ Ioc 0 (1 / 2048)) (key : Live B) (hl : floor ≤ key.val.1) :
    MountedColumns V defaults charts copy hf hfactors key :=
  let h := PhysicalSelectedBodies.table_installed W V.signed V.hard defaults charts copy hf key hl
    (V.bodyReady key hl) hfactors hτ
  ⟨h.choose, h.choose_spec.choose, Classical.choice h.choose_spec.choose_spec⟩

/-- The front is supplied on the selected family itself. Both early and
late openings use their own decoded terminal bands. -/
structure Mounting (incidents : IncidentCalibration.OnInputs a) where
  assigned : Assigned x f
  τRange : τ ∈ Ioc 0 (1 / 2048)
  front : ∀ key : Live B, PhysicalSelectedFeed.Front incidents T key
  earlyBodies : ∀ key : Live B, key.val.1 < floor → PhysicalSelectedFeed.BodyInputs p T key
  earlyExit : defaults.DatedExitReady

variable (M : Mounting V defaults charts copy hf incidents)

local notation "cols" => columns V defaults charts copy hf M.assigned M.τRange
local notation "decode" => datedExit V defaults charts copy hf M.earlyExit

/-- Mount the physical selected body on the original front. The finite
earlier prefix mounts its supplied body on the same original front. -/
def mountedInputs (key : Live B) : FeedInputs (p := p) incidents T key :=
  if h : floor ≤ key.val.1 then
    PhysicalSelectedFeed.inputs (M.front key) (cols key h).placed.stage (decode key)
  else PhysicalSelectedFeed.mount (M.front key) (M.earlyBodies key (Nat.lt_of_not_le h)) (decode key)

local notation "U" => mountedInputs V defaults charts copy hf M

theorem mountedInputs_late (key : Live B) (hl : floor ≤ key.val.1) :
    U key = inputs (M.front key) (cols key hl).placed.stage (decode key) :=
  dite_eq_left hl

theorem mountedInputs_exit (key : Live B) : (U key).exit = decode key := by
  unfold mountedInputs
  split <;> rfl

theorem mountedInputs_sections (key : Live B) : (U key).sections = (M.front key).sections := by
  unfold mountedInputs
  split <;> rfl

variable [∀ key : Live B, IsSeparable (a.released.placement (r key.val.1)).labelMeasure]
  [∀ key : Live B, SFinite (a.released.placement (r key.val.1)).labelMeasure]
  (reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj)

local notation "G" => source reads U

/-- The late width and Gram on the actual source come from the same
normalized body on the original recoil and frame measure. -/
theorem mounted_late (key : Live B) (hl : floor ≤ key.val.1) :
    (G key).bodies.C = width (stage key.val.1) (D (stage key.val.1)) (W (stage key.val.1)).count ∧
    Windows key.val (G key).bodies.C ∧ SameArmGram T key (G key) ∧
    ∀ m, threshold key.val < mass key.val m → LargeBodyReads.Separation key.val (mass key.val m) (G key).bodies.C := by
  let X := cols key hl
  have hU := mountedInputs_late V defaults charts copy hf M key hl
  have hBody := (source_axes reads U (M.front key) X.placed.stage (decode key) hU).1
  have hC := (congrArg (fun L : QG.Canonical.BH.IdleLaw.Bodies p (openingAt key) => L.C) hBody).trans
    X.placed.stage.bandBudget
  obtain ⟨hw, hgeo⟩ := (V.bodyReady key hl).1.1.keys key rfl
  have hWin : Windows key.val (G key).bodies.C := hC.symm ▸ hw
  refine ⟨hC, hWin, source_sameArmGram reads U X.filling M.assigned X.range X.placed (M.front key) (decode key)
    hU hgeo hWin (V.bodyReady key hl).1.1.scalarFloor, ?_⟩
  intro m hm
  rw [hC]
  exact hgeo.separation ⟨m, hm⟩

/-- The selected widths supply the original subpower body band. -/
theorem mounted_bodyBandScale :
    ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ key : Live B, key.val.1 = j → (G key).bodies.C ≤ r j ^ ε := by
  intro ε hε
  filter_upwards [eventually_ge_atTop floor,
    eventually_roundedCutoffExponent_le V.signed.tail.cofinal hε] with j hj hExp key hk
  have hl : floor ≤ key.val.1 := hk.symm ▸ hj
  have hWidth := (V.bodyReady key hl).1.1.widthBound
  rw [(mounted_late V defaults charts copy hf M reads key hl).1]
  rw [hk] at hWidth ⊢
  exact hWidth.trans (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hExp)

/-- The same selected width covers the actual physical travel bands. -/
theorem mounted_cover :
    ∀ᶠ j in atTop, ∀ key : Live B, key.val.1 = j →
      let P := openingAt key
      TravelHeight.Covers P.d P.initial P.join.χ (G key).bodies.C := by
  apply PhysicalStationaryTravelCover.eventually_feed_cover T G
  filter_upwards [eventually_ge_atTop floor] with j hj key hk
  have hl : floor ≤ key.val.1 := hk.symm ▸ hj
  rw [(mounted_late V defaults charts copy hf M reads key hl).1]
  exact (opening_bounds T (V.signed.tail.select key hl).val
    (V.signed.family_input defaults charts copy hf key hl) (W (stage key.val.1)).count).2.2

/-- The mounted source keeps the original stored graph and its fixed
ordinary slice, uniformly on every selected live key at all fixed orders. -/
theorem mounted_interiors :
    ∀ σ > (0 : ℝ), ∀ q > (0 : ℝ), ∀ l : ℕ, ∀ᶠ j in atTop,
      ∀ key : Live B, key.val.1 = j → ∀ m, σ * r j ≤ mass key.val m →
        threshold key.val < mass key.val m → mass key.val m ≤ 2 * key.val.2.1 →
        BodyPlacement.InteriorGraph x ((G key).bodies.axis m)
          (dagger b.b * mass key.val m) (r j ^ (1/4 : ℝ)) (r j ^ (-q)) l ∧
        (G key).partner.interior m
          (dagger b.b * mass key.val m) (r j ^ (1/4 : ℝ)) (r j ^ (-q)) l := by
  let C k := width k (D k) (W k).count
  let rate k := (W k).rate
  let nCount k := (W k).count
  let ext k := (W k).exteriorRadius
  let bd k := (W k).bound
  let hard k := (V.hard k).hard
  have hReady : ∀ᶠ j in atTop, PhysicalScheduledStoredInterior.Ready B p τ
      (C (stage j)) (rate (stage j)) (nCount (stage j)) (ext (stage j))
      (bd (stage j)) (hard (stage j)) (stage j) j := by
    filter_upwards [eventually_ge_atTop floor] with j hj
    intro key hk
    subst j
    exact (V.bodyReady key hj).2.2 key rfl
  have hInstalled : ∀ᶠ j in atTop, ∀ key : Live B, key.val.1 = j →
      ∃ X : PhysicalInstalledStoredInterior.Stage p (openingAt key) τ
          (C (stage j)) (rate (stage j)) (nCount (stage j)) (ext (stage j))
          (bd (stage j)) (hard (stage j)),
        ∀ m, threshold key.val < mass key.val m →
          (G key).partner.axis m = X.assembly.install.axis m := by
    filter_upwards [eventually_ge_atTop floor] with j hj key hk
    subst j
    let X := (cols key hj).placed.stage
    have hU := mountedInputs_late V defaults charts copy hf M key hj
    exact ⟨X, fun m _ => (source_axes reads U (M.front key) X (decode key) hU).2 m⟩
  intro σ hσ q hq l
  filter_upwards [PhysicalScheduledStoredInterior.storedInterior_of_ready G
    V.signed.tail.cofinal hReady hInstalled σ hσ q hq l] with j hj key hk m hm ht hTop
  have h := hj key hk m hm ht hTop
  exact ⟨PhysicalStationaryInteriorSlice.bodyInterior (G key).partner h, h⟩

/-- Every late slot uses the native feed's verified Gram, residual windows,
and physical separation. For the early prefix these tests use the
actual fallback source with the same dated decoder. -/
theorem mounted_admission
    (earlyAdmission : ∀ key : Live B, key.val.1 < floor →
      Windows key.val (G key).bodies.C ∧ SameArmGram T key (G key) ∧
      ∀ m, m ≤ (openingAt key).initial → threshold key.val < mass key.val m →
        LargeBodyReads.Separation key.val (mass key.val m) (G key).bodies.C) :
    ∀ key : Live B,
      8 ≤ key.val.1 ∧ Windows key.val (G key).bodies.C ∧ SameArmGram T key (G key) ∧
      ∀ m, m ≤ (openingAt key).initial → threshold key.val < mass key.val m →
        LargeBodyReads.Separation key.val (mass key.val m) (G key).bodies.C := by
  intro key
  have hDyad : 8 ≤ key.val.1 :=
    (show 8 ≤ 100 by decide).trans (charts.scalarFloor.trans (hf.trans key.property.1.1))
  refine ⟨hDyad, ?_⟩
  by_cases hl : floor ≤ key.val.1
  · obtain ⟨_, hWindows, hGram, hSeparation⟩ :=
      mounted_late V defaults charts copy hf M reads key hl
    exact ⟨hWindows, hGram, fun m _ hm => hSeparation m hm⟩
  · exact earlyAdmission key (Nat.lt_of_not_le hl)

end QG.Scalar.Microscopic.PhysicalSelectedSource
