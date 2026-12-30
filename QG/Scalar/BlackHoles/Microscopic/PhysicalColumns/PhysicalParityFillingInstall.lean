import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalParityFillingCrossGram
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalParityFillingInterior
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalInstalledFillingBodies

/-! Mount the parity-selected filling in the canonical high body and angular axes. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalInstalledParityFilling

open QG.Canonical.BH.IdleLaw (Bodies Feed Live)
open BodyPlacement (Hard nearestScale)
open PhysicalFillingGeometry (scale)
open PhysicalFillingOpening (HighLevel FillingAxes)
open PhysicalStationaryLevelFilling (MeshFilling)
open PhysicalInstalledPartnerBody (Assembly fixedIndex level)
open PhysicalBodyAxes (LargeAxes)
open PhysicalLargeBodyOpening (Geometry)
open PhysicalStationaryOpening (Family)
open PhysicalPolygonResidualSupport (Windows)
open PhysicalStationaryPackedInsertion (SameArmGram)
open private restore_origin from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryLevelFilling

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} {s : IdleLaw.Setting}
  {P : QG.Canonical.BH.IdleLaw.Opening B s}
  {τ C Cf rate count ext : ℝ} {bound : ℕ → ℝ} {hard : ℝ → x.H.E}

structure MountedMesh (p : Body.Calibration b) (P : QG.Canonical.BH.IdleLaw.Opening B s)
    (τ Cf rate count ext : ℝ) (bound : ℕ → ℝ) where
  atLevel : ∀ i : HighLevel s,
    MountedLevel (x := x) p (mass s i.1) τ rate count ext bound (dimension P.d i.1)
  count_le : max 2 (count+3) ≤ Cf
  mass_ge_one : ∀ i : HighLevel s, 1 ≤ mass s i.1
  narrow : 0 < τ ∧ τ ≤ 1/8
  cross : ∀ (i i' : HighLevel s), i ≠ i' → ∀ k k' (X Y : Space3),
    ⟪restore x 0 X ((atLevel i).vector k), restore x 0 Y ((atLevel i').vector k')⟫_ℂ = 0

variable (M : MountedMesh p P τ Cf rate count ext bound)

def MountedMesh.axes : FillingAxes p P τ Cf where
  column i := (M.atLevel i).vector
  filling i := by
    have ha : 1 ≤ nearestScale (mass s i.1) := by
      rw [← (M.atLevel i).compressed.input.scale_eq]
      exact one_le_pow₀ (by exact_mod_cast (M.atLevel i).compressed.input.bands.pos)
    exact (M.atLevel i).filling M.count_le (M.mass_ge_one i) ha M.narrow.1 M.narrow.2
  same i := (M.atLevel i).gram
  distinct i i' h k k' := by simpa only [restore_origin] using M.cross i i' h k k' 0 0

theorem MountedMesh.restore_inner_eq_zero {i i' : HighLevel s}
    {k : Fin (dimension P.d i.1)} {k' : Fin (dimension P.d i'.1)}
    (h : (i, k.val) ≠ (i', k'.val)) (X Y : Space3) :
    ⟪restore x 0 X (M.axes.column i k), restore x 0 Y (M.axes.column i' k')⟫_ℂ = 0 := by
  by_cases hi : i = i'
  · subst i'
    exact (M.atLevel i).restore_inner_eq_zero (fun hk => h (by rw [hk])) X Y
  · exact M.cross i i' hi k k' X Y

/-- A mounted level records exactly which compression of the original attained
shell supplies its coefficients and phase. -/
def MountedLevel.FromCompression {D : Mesh s} {i : ℕ} {rate' : ℝ}
    (L : PhysicalStationaryLevelFilling.Level (x := x) p (mass s i) τ rate count ext bound
      (dimension D i))
    (V : MountedLevel (x := x) p (mass s i) τ rate' count ext (fun n => Real.sqrt 2 * bound n)
      (dimension D i)) : Prop :=
  ∃ (C : PhysicalFillingParityRank.Compression L.input.shell) (hm : 0 < mass s i)
    (hMesh : D.rate ≤ rate')
    (hRank : rate' * mass s i ^ 2 + Real.log 2 ≤ rate * mass s i ^ 2)
    (hDim : 0 < Module.finrank ℂ L.input.shell.coefficients) (hBound : ∀ n, 0 ≤ bound n)
    (R : PhysicalDoubleMarkerMount.Room (C.toLevel hm hMesh hRank hDim hBound).input)
    (S : PhysicalSecondaryMarker.Triple x (nearestScale (mass s i)) τ),
      V = MountedLevel.ofCompression C hm hMesh hRank hDim hBound R S

/-- The actual attained shell and its stationary marker are shared with the
original mesh. At each high level the half-rank projection is taken before
its coefficient isometry, and the assembled Gram is on the mounted result. -/
theorem eventually_mount_mesh (p : Body.Calibration b) {rate' : ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) (hRate : 0 < rate) (hGap : rate' < rate)
    (hBound : ∀ n, 0 ≤ bound n) :
    ∀ᶠ j : ℕ in atTop, ∀ key : Live B, key.val.1 = j →
    ∀ (P : QG.Canonical.BH.IdleLaw.Opening B key.val), P.d.rate ≤ rate' →
    ∀ (M : MeshFilling p P τ Cf rate count ext bound) {Cpar : ℝ},
      max 2 (count+3) ≤ Cpar →
      ∃ V : MountedMesh p P τ Cpar rate' count ext (fun n => Real.sqrt 2 * bound n),
        ∀ i, MountedLevel.FromCompression (M.level i) (V.atLevel i) := by
  have hτ₈ : τ ≤ 1/8 := hτ'.trans (by norm_num)
  obtain ⟨m₀, h₀⟩ := PhysicalFillingParityRank.exists_mesh_mass_floor
    (x := x) (p := p) (τ := τ) (count := count) (ext := ext) hRate hGap hBound
  obtain ⟨m₁, h₁⟩ := eventually_atTop.mp (PhysicalDoubleMarkerMount.eventually_inputs
    (x := x) (p := p) (rate := rate') (count := count) (ext := ext)
    (bound := fun n => Real.sqrt 2 * bound n) hτ hτ₈)
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/10)).comp hr
  filter_upwards [ht.eventually_ge_atTop (max m₀ m₁),
    eventually_cross_restore (x := x) p hτ.le hτ'] with j hj hCross key hKey P hMesh M Cpar hCpar
  have mass_floor (i : HighLevel key.val) : max m₀ m₁ ≤ mass key.val i.1 := by
    have hf : max m₀ m₁ ≤ threshold key.val := by
      simpa only [Function.comp_apply, threshold, hKey] using hj
    exact hf.trans i.2.le
  have available (i : HighLevel key.val) :
      ∃ V : MountedLevel (x := x) p (mass key.val i.1) τ rate' count ext
        (fun n => Real.sqrt 2 * bound n) (dimension P.d i.1),
      MountedLevel.FromCompression (M.level i) V := by
    obtain ⟨C, hm, hrank, hdim, _⟩ := h₀ P.d i.1 ((le_max_left _ _).trans (mass_floor i)) hMesh (M.level i)
    obtain ⟨R, ⟨S⟩⟩ := h₁ (mass key.val i.1) ((le_max_right _ _).trans (mass_floor i))
      (C.toLevel hm hMesh hrank hdim hBound).input
    exact ⟨MountedLevel.ofCompression C hm hMesh hrank hdim hBound R S,
      C, hm, hMesh, hrank, hdim, hBound, R, S, rfl⟩
  let atLevel (i : HighLevel key.val) := Classical.choose (available i)
  exact ⟨⟨atLevel, hCpar, M.mass_ge_one, ⟨hτ, hτ₈⟩, fun i i' hne =>
    hCross key.val hKey (hKey ▸ key.property.2.1) i i' hne (atLevel i) (atLevel i')⟩,
    fun i => Classical.choose_spec (available i)⟩

variable {M}

/-- Retain the original low and vacuum axes and install the chosen filling
in the ordinary high product with the same hard family and partner slice. -/
structure Installed (M : MountedMesh p P τ Cf rate count ext bound)
    (hf : Assigned x f) (hr : 1 < C ∧ τ ∈ Ioc 0 (1/2048)) (hard : ℝ → x.H.E) where
  large : LargeAxes P p τ C
  stored : PhysicalInstalledStoredFrame.Family P τ C
  assembly : Assembly (PhysicalLowBodyRotation.bodies P large hf hr) stored Cf
  hard_eq : ∀ i : HighLevel s, (level (PhysicalLowBodyRotation.bodies P large hf hr) i).hard =
    hard (mass s i.1)
  filling_eq : ∀ m hh j, (large.large m hh).filling j = M.axes.column ⟨m, hh⟩ j

theorem exists_installed (M : MountedMesh p P τ Cf rate count ext bound)
    (hf : Assigned x f) (hr : 1 < C ∧ τ ∈ Ioc 0 (1/2048))
    (hNarrow : Cf ≤ C) (geometry : Geometry (s := s) τ C Cf)
    (hPorts : 7 * P.ports.C < C) (hMesh : P.d.C < C)
    (hHard : ∀ m > 0, Hard x b m τ C (hard m)) :
    Nonempty (Installed M hf hr hard) := by
  obtain ⟨T⟩ := PhysicalInstalledStoredFrame.exists_family (P := P) (τ := τ) hPorts hMesh
  obtain ⟨U, hH, hU⟩ := PhysicalHighFillingGram.install_axes_with_hard M.axes
    (T.baseStored p (fixedIndex P)) geometry hNarrow hard hHard
  let L := PhysicalLowBodyRotation.lowAxes B.H s x
  have hFill (i : HighLevel s) : (U.large i.1 i.2).filling = M.axes.column i :=
    funext fun j => (hU i.1 i.2 j).1
  let A := PhysicalStoredBodyTransport.assembly_of_largeAxes L U hf hr (T := T) M.axes
    geometry hNarrow hFill (fun i j => (hU i.1 i.2 j).2)
  refine ⟨⟨U, T, A, ?_, fun m hh j => (hU m hh j).1⟩⟩
  intro i
  exact ((PhysicalStoredBodyTransport.level_assemble_reads L U hf hr i).2.1).trans (hH i.1 i.2)

variable {hf : Assigned x f} {hr : 1 < C ∧ τ ∈ Ioc 0 (1/2048)}
  (I : Installed M hf hr hard)

theorem Installed.bodies_filling_eq (m : ℕ) (hm : 0 < m) (hh : threshold s < mass s m)
    (k : Fin (dimension P.d m)) :
    ((PhysicalLowBodyRotation.bodies P I.large hf hr).large m hm hh).filling k =
      (M.atLevel ⟨m, hh⟩).vector k := by
  let i : HighLevel s := ⟨m, hh⟩
  have hR := (PhysicalStoredBodyTransport.level_assemble_reads
    (PhysicalLowBodyRotation.lowAxes B.H s x) I.large hf hr i).1
  exact (congrFun hR k).trans (I.filling_eq m hh k)

theorem Installed.feed_filling_eq (G : Feed p P)
    (hBodies : G.bodies = PhysicalLowBodyRotation.bodies P I.large hf hr)
    (m : ℕ) (hm : 0 < m) (hh : threshold s < mass s m) (k : Fin (dimension P.d m)) :
    (G.bodies.large m hm hh).filling k =
      let V := M.atLevel ⟨m, hh⟩
      PhysicalDoubleMarkerMount.parityColumn V.compressed.input V.room V.secondary V.even
        (V.compressed.coefficients (ket k)) := by
  rw [hBodies]
  exact I.bodies_filling_eq m hm hh k

theorem installed_sameArmGram (A : Family B) (key : Live B)
    (G : Feed p (A.table.atKey key))
    (M : MountedMesh p (A.table.atKey key) τ Cf rate count ext bound)
    (I : Installed M hf hr hard)
    (geometry : Geometry (s := key.val) τ C Cf)
    (hBodies : G.bodies = PhysicalLowBodyRotation.bodies (A.table.atKey key) I.large hf hr)
    (hWindows : Windows key.val G.bodies.C) (hDyad : 25 ≤ key.val.1) :
    SameArmGram A key G :=
  PhysicalStationaryBodyGram.sameArmGram_of_axes A key G M.axes
    (fun h X Y => M.restore_inner_eq_zero h X Y) I.large hf hr hBodies
    I.filling_eq geometry hWindows hDyad

end QG.Scalar.Microscopic.PhysicalInstalledParityFilling
