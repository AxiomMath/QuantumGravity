import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSelectedParityTerminal

/-! Mount the parity filling on the original selected source and dated exit. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Canonical.BH.IdleLaw (Feed Exit Live)
open QG.Scalar.Records (refiningMesh)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalSelectedParitySource

open PhysicalSelectedFilling (StageFilling)
open PhysicalSelectedBodyWidth (width width_gt_ports opening_bounds)
open PhysicalStationaryOpening (EarlyRoundedDefaults roundedCutoffExponent)
open PhysicalSelectedFeed (Front BodyInputs mount)
open PhysicalStationaryLink (FeedInputs source)
open PhysicalInstalledParityFilling (MountedLevel Installed)
open PhysicalStationaryPackedInsertion (SameArmGram)
open PhysicalPolygonResidualSupport (Windows)
open OpeningInactiveStore (ReleasedRead)
open QG.Scalar.Evaporation.TerminalSignedTable (StageTests)
open private relax_graph from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalScheduledStoredInterior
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
  (Z : Selection (A := A) (q := q) (δ := δ) (hmesh := hmesh) (ready := ready) W tests hmax₀)
  (defaults : EarlyRoundedDefaults Z.selected.signed.tail) {copies : ℕ}
  (charts : PhysicalShapeDyads.Family B copies) (copy : Fin copies)
  (hf : charts.floor ≤ B.clock.s.floor)

local notation "T" => Z.selected.signed.family defaults charts copy hf
local notation "openingAt" => QG.Canonical.BH.IdleLaw.Table.atKey (PhysicalStationaryOpening.Family.table T)
local notation "stage" => Z.selected.signed.tail.stage
local notation "design" => Z.selected.signed.design
local notation "floor" => Z.selected.signed.tail.floor
local notation "CAt" => fun j => parityWidth (W (stage j)) (design (stage j))

/-- The chosen late columns and their original attained mesh are on the
same selected opening and the same selected digit spaces. -/
structure MountedColumns (assigned : Assigned x f) (key : Live B) where
  original : OriginalMesh (W (stage key.val.1)) (design (stage key.val.1)) (openingAt key)
  filling : ParityMesh (W (stage key.val.1)) (design (stage key.val.1)) (openingAt key)
  compression : ∀ i, MountedLevel.FromCompression (original.level i) (filling.atLevel i)
  range : 1 < CAt key.val.1 ∧ τ ∈ Ioc 0 (1 / 2048)
  placed : Installed filling assigned range (Z.fixed (stage key.val.1)).hard

/-- The original selected mesh supplies the shell, and the parity readiness
supplies the single branch used by the base body and its full angular family. -/
theorem exists_columns (assigned : Assigned x f) (hτ : τ ∈ Ioc 0 (1 / 2048))
    (key : Live B) (hl : floor ≤ key.val.1) :
    Nonempty (MountedColumns Z defaults charts copy hf assigned key) := by
  let k := stage key.val.1
  let C := parityWidth (W k) (design k)
  have hC : 1 < C := (by norm_num : (1:ℝ) < 392).trans (width_gt_ports k (design k) ((W k).count+3))
  obtain ⟨old⟩ := PhysicalSelectedFilling.table_meshFilling W Z.selected.signed defaults charts copy hf key hl
    (Z.selected.bodyReady key hl).1
  have hRate : (openingAt key).d.rate ≤ (refiningMesh k).rate := by
    rw [Z.selected.signed.table_opening defaults charts copy hf key hl]
    exact le_rfl
  have hReady := Z.parityReady key hl
  obtain ⟨M, hCompression⟩ := hReady.mounted key rfl (openingAt key) hRate old
  obtain ⟨hPorts, hMesh, _⟩ := opening_bounds T (Z.selected.signed.tail.select key hl).val
    (Z.selected.signed.family_input defaults charts copy hf key hl) ((W k).count+3)
  have hHalf : C / 2 ≤ C := by linarith
  obtain ⟨I⟩ := PhysicalInstalledParityFilling.exists_installed M assigned ⟨hC, hτ⟩
    hHalf (hReady.geometry.keys key rfl).2 hPorts hMesh (Z.fixed k).physical
  exact ⟨⟨old, M, hCompression, ⟨hC, hτ⟩, I⟩⟩

variable (M : PhysicalSelectedSource.Mounting Z.selected defaults charts copy hf incidents)

noncomputable def mountedColumns (key : Live B) (hl : floor ≤ key.val.1) :
    MountedColumns Z defaults charts copy hf M.assigned key := by
  exact Classical.choice (exists_columns Z defaults charts copy hf M.assigned M.τRange key hl)

local notation "decode" => PhysicalSelectedSource.datedExit Z.selected defaults charts copy hf M.earlyExit

variable {Z defaults charts copy hf} in
def MountedColumns.bodyInputs {key : Live B} {assigned : Assigned x f}
    (C : MountedColumns Z defaults charts copy hf assigned key) : BodyInputs p T key :=
  ⟨PhysicalLowBodyRotation.bodies (openingAt key) C.placed.large assigned C.range, C.placed.assembly.install⟩

/-- Same selected front and exit, using the installed parity body in the late
branch and the original supplied finite-prefix body in the early branch. -/
def mountedInputs (key : Live B) : FeedInputs (p := p) incidents T key :=
  if h : floor ≤ key.val.1 then
    mount (M.front key) ((mountedColumns Z defaults charts copy hf M key h).bodyInputs) (decode key)
  else mount (M.front key) (M.earlyBodies key (Nat.lt_of_not_le h)) (decode key)

local notation "U" => mountedInputs Z defaults charts copy hf M

theorem mountedInputs_late (key : Live B) (hl : floor ≤ key.val.1) :
    U key = mount (M.front key) ((mountedColumns Z defaults charts copy hf M key hl).bodyInputs) (decode key) :=
  dite_eq_left hl

theorem mountedInputs_early (key : Live B) (he : key.val.1 < floor) :
    U key = PhysicalSelectedSource.mountedInputs Z.selected defaults charts copy hf M key := by
  simp only [mountedInputs, PhysicalSelectedSource.mountedInputs, dite_eq_right (not_le_of_gt he)]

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

/-- The frozen source at a key depends on the mounting input at that key. -/
theorem source_early (key : Live B) (he : key.val.1 < floor) :
    G key = source reads (PhysicalSelectedSource.mountedInputs Z.selected defaults charts copy hf M) key := by
  let atKey (V : FeedInputs (p := p) incidents T key) : Feed p (openingAt key) :=
    let completion := PhysicalFrozenChart.exists_onto_labels V.original
    PhysicalFrozenChart.feedBeforePlacement reads key (PhysicalStationaryOpening.Family.table T) completion.choose V.divide
      completion.choose_spec.2.1 V.bodies V.admission V.partner V.exit
  exact congrArg atKey (mountedInputs_early Z defaults charts copy hf M key he)

theorem source_axes (key : Live B) (hl : floor ≤ key.val.1) :
    (G key).bodies = (mountedColumns Z defaults charts copy hf M key hl).bodyInputs.bodies ∧
    ∀ m, (G key).partner.axis m = (mountedColumns Z defaults charts copy hf M key hl).placed.assembly.install.axis m := by
  change (U key).bodies = _ ∧ ∀ m, (U key).partner.axis m = _
  rw [mountedInputs_late Z defaults charts copy hf M key hl]
  exact ⟨rfl, fun _ => rfl⟩

/-- Literal identity on the high-level factor used by the mounted feed. -/
theorem mounted_filling_eq (key : Live B) (hl : floor ≤ key.val.1)
    (m : ℕ) (hm : 0 < m) (hh : threshold key.val < mass key.val m)
    (j : Fin (dimension (openingAt key).d m)) :
    ((G key).bodies.large m hm hh).filling j =
      let X := (mountedColumns Z defaults charts copy hf M key hl).filling.atLevel ⟨m, hh⟩
      PhysicalDoubleMarkerMount.parityColumn X.compressed.input X.room X.secondary X.even
        (X.compressed.coefficients (ket j)) :=
  (mountedColumns Z defaults charts copy hf M key hl).placed.feed_filling_eq (G key)
    (source_axes Z defaults charts copy hf M reads key hl).1 m hm hh j

theorem mounted_filling_fixed (key : Live B) (hl : floor ≤ key.val.1)
    (m : ℕ) (hm : 0 < m) (hh : threshold key.val < mass key.val m)
    (j : Fin (dimension (openingAt key).d m)) :
    x.θ.boundary.symmetry.sign (((G key).bodies.large m hm hh).filling j) =
      (((G key).bodies.large m hm hh).filling j) := by
  rw [mounted_filling_eq Z defaults charts copy hf M reads key hl m hm hh j]
  exact ((mountedColumns Z defaults charts copy hf M key hl).filling.atLevel ⟨m, hh⟩).fixed j

theorem mounted_late (key : Live B) (hl : floor ≤ key.val.1) :
    (G key).bodies.C = CAt key.val.1 ∧ Windows key.val (G key).bodies.C ∧
    SameArmGram T key (G key) ∧
    ∀ m, threshold key.val < mass key.val m →
      LargeBodyReads.Separation key.val (mass key.val m) (G key).bodies.C := by
  let X := mountedColumns Z defaults charts copy hf M key hl
  have hBody := (source_axes Z defaults charts copy hf M reads key hl).1
  have hC := congrArg (fun L : QG.Canonical.BH.IdleLaw.Bodies p (openingAt key) => L.C) hBody
  obtain ⟨hWin, hGeo⟩ := (Z.parityReady key hl).geometry.keys key rfl
  have hWindows : Windows key.val (G key).bodies.C := hC.symm ▸ hWin
  refine ⟨hC, hWindows, PhysicalInstalledParityFilling.installed_sameArmGram T key (G key)
    X.filling X.placed hGeo hBody hWindows (Z.parityReady key hl).geometry.scalarFloor, ?_⟩
  intro m hm
  rw [hC]
  exact hGeo.separation ⟨m, hm⟩

theorem mounted_bodyBandScale :
    ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ key : Live B, key.val.1 = j → (G key).bodies.C ≤ r j^ε := by
  intro ε hε
  filter_upwards [eventually_ge_atTop floor,
    eventually_roundedCutoffExponent_le (Z.selected.signed.tail).cofinal hε] with j hj hExp key hk
  have hl : floor ≤ key.val.1 := hk.symm ▸ hj
  have hWidth := (Z.parityReady key hl).geometry.widthBound
  rw [(mounted_late Z defaults charts copy hf M reads key hl).1]
  rw [hk] at hWidth ⊢
  exact hWidth.trans (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hExp)

theorem mounted_cover :
    ∀ᶠ j in atTop, ∀ key : Live B, key.val.1 = j →
      let P := openingAt key
      TravelHeight.Covers P.d P.initial P.join.χ (G key).bodies.C := by
  apply PhysicalStationaryTravelCover.eventually_feed_cover T G
  filter_upwards [eventually_ge_atTop floor] with j hj key hk
  have hl : floor ≤ key.val.1 := hk.symm ▸ hj
  rw [(mounted_late Z defaults charts copy hf M reads key hl).1]
  exact (opening_bounds T (Z.selected.signed.tail.select key hl).val (Z.selected.signed.family_input defaults charts copy hf key hl)
    ((W (stage key.val.1)).count+3)).2.2

/-- Relax the paid stage order, decay rate and mass floor on the same
cofinal selected stages and the same canonical partner and ordinary axes. -/
theorem mounted_interiors :
    ∀ σ > (0:ℝ), ∀ N > (0:ℝ), ∀ l : ℕ, ∀ᶠ j in atTop,
      ∀ key : Live B, key.val.1 = j → ∀ m, σ*r j ≤ mass key.val m →
        threshold key.val < mass key.val m → mass key.val m ≤ 2*key.val.2.1 →
        BodyPlacement.InteriorGraph x ((G key).bodies.axis m) (dagger b.b*mass key.val m)
          (r j^(1/4:ℝ)) (r j^(-N)) l ∧
        (G key).partner.interior m (dagger b.b*mass key.val m) (r j^(1/4:ℝ)) (r j^(-N)) l := by
  intro σ hσ N _ l
  obtain ⟨kσ, hkσ⟩ := exists_nat_ge (σ⁻¹)
  obtain ⟨kN, hkN⟩ := exists_nat_ge N
  filter_upwards [eventually_ge_atTop floor,
    (Z.selected.signed.tail).cofinal.eventually_ge_atTop (max (max kσ kN) l)] with j hj hk key hs m hm ht hTop
  have hl : floor ≤ key.val.1 := hs.symm ▸ hj
  have hStageσ : roundedCutoffExponent (stage j) ≤ σ := by
    unfold roundedCutoffExponent
    apply (div_le_iff₀ (by positivity)).mpr
    apply (inv_le_iff_one_le_mul₀' hσ).mp
    exact hkσ.trans ((Nat.cast_le.mpr ((le_max_left kσ kN).trans ((le_max_left _ _).trans hk))).trans
      (le_add_of_nonneg_right zero_le_one))
  have hStageN : N ≤ (stage j : ℝ) + 1 :=
    hkN.trans ((Nat.cast_le.mpr ((le_max_right kσ kN).trans ((le_max_left _ _).trans hk))).trans
      (le_add_of_nonneg_right zero_le_one))
  have hStagel : l ≤ stage j := (le_max_right _ _).trans hk
  have hr : 1 ≤ r j := by unfold r; exact one_le_pow₀ (by norm_num)
  have hr' : 0 ≤ r j := zero_le_one.trans hr
  have hMass := (mul_le_mul_of_nonneg_right hStageσ hr').trans hm
  rw [← hs] at hMass
  let X := mountedColumns Z defaults charts copy hf M key hl
  have h := (Z.parityReady key hl).graph key rfl m hMass ht hTop (openingAt key)
    X.filling M.assigned X.range X.placed
  have hFeed := X.placed.feed_interior (G key)
    (fun j a => congrFun (congrFun ((source_axes Z defaults charts copy hf M reads key hl).2 m) j) a) h
  have hStore : (G key).partner.interior m (dagger b.b*mass key.val m) (r j^(1/4:ℝ)) (r j^(-N)) l := by
    have hrKey : 1 ≤ r key.val.1 := by simpa only [hs] using hr
    have hlKey : l ≤ stage key.val.1 := by simpa only [hs] using hStagel
    have hNKey : N ≤ (stage key.val.1 : ℝ)+1 := by simpa only [hs] using hStageN
    unfold PartnerBody.Data.interior at hFeed ⊢
    have h := relax_graph hFeed hlKey (Real.rpow_nonneg (zero_le_one.trans hrKey) _)
      (Real.rpow_le_rpow_of_exponent_le hrKey (neg_le_neg hNKey))
    simpa only [hs] using h
  exact ⟨PhysicalStationaryInteriorSlice.bodyInterior (G key).partner hStore, hStore⟩

theorem mounted_admission
    (earlyAdmission : ∀ key : Live B, key.val.1 < floor →
      let early := source reads (PhysicalSelectedSource.mountedInputs Z.selected defaults charts copy hf M) key
      Windows key.val early.bodies.C ∧ SameArmGram T key early ∧
      ∀ m, m ≤ (openingAt key).initial → threshold key.val < mass key.val m →
        LargeBodyReads.Separation key.val (mass key.val m) early.bodies.C) :
    ∀ key : Live B, 8 ≤ key.val.1 ∧ Windows key.val (G key).bodies.C ∧
      SameArmGram T key (G key) ∧
      ∀ m, m ≤ (openingAt key).initial → threshold key.val < mass key.val m →
        LargeBodyReads.Separation key.val (mass key.val m) (G key).bodies.C := by
  intro key
  have hDyad : 8 ≤ key.val.1 :=
    (show 8 ≤ 100 by decide).trans (charts.scalarFloor.trans (hf.trans key.property.1.1))
  refine ⟨hDyad, ?_⟩
  by_cases hl : floor ≤ key.val.1
  · obtain ⟨_, hWindows, hGram, hSep⟩ := mounted_late Z defaults charts copy hf M reads key hl
    exact ⟨hWindows, hGram, fun m _ hm => hSep m hm⟩
  · have he := Nat.lt_of_not_le hl
    rw [source_early Z defaults charts copy hf M reads key he]
    exact earlyAdmission key he

end QG.Scalar.Microscopic.PhysicalSelectedParitySource
