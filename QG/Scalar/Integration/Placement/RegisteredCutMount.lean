import QG.Scalar.Integration.Shapes.RegisteredNativeCopies
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalParityFillingInstall

/-! The mounted parity mesh has a common tail across the restricted cuts. -/

noncomputable section

open Filter
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation
open Canonical.BodyPlacement (nearestScale)
open Canonical.BH.IdleLaw (Live Opening)
open QG.Scalar.Microscopic.PhysicalFillingOpening (HighLevel)
open QG.Scalar.Microscopic.PhysicalFillingLevelReads (Input)
open QG.Scalar.Microscopic.PhysicalStationaryLevelFilling (MeshFilling)
open QG.Scalar.Microscopic.PhysicalInstalledParityFilling (MountedLevel MountedMesh eventually_cross_restore)
open QG.Scalar.Microscopic.PhysicalFillingParityRank (eventually_rank_budget exists_compression)
open QG.Scalar.Microscopic.PhysicalDoubleMarkerMount (Room eventually_inputs)
open QG.Scalar.Microscopic.PhysicalSecondaryMarker (Triple)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {axes : WeightedAxes} {m : ℕ → ℕ}
  (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws axes m)
  (o : OperatingData completedHilbert) {ρ : ℝ}
  (hs : 0 < ρ) (hr : ρ ≤ (finalCut F plan o).Q.cutoff.chart.radius)

local notation "X₀" => (elementaryInputs c).witness
local notation "X" => ChartRestriction.cut (finalCut F plan o) hs hr

variable {b : Radius} {p : Body.Calibration b} {massValue τ rate count ext : ℝ}
  {bound : ℕ → ℝ} {d : ℕ}

private def inputOnElementary (A : Input X p massValue τ rate count ext bound) :
    Input X₀ p massValue τ rate count ext bound :=
  { A with shell := { A.shell with } }

private def mountedOnElementary (V : MountedLevel (x := X) p massValue τ rate count ext bound d) :
    MountedLevel (x := X₀) p massValue τ rate count ext bound d :=
  { V with
    compressed := { V.compressed with input := inputOnElementary F plan o hs hr V.compressed.input }
    room := { V.room with }
    secondary := { V.secondary with } }

private theorem restoreMountedOnElementary
    (V : MountedLevel (x := X) p massValue τ rate count ext bound d) (k : Fin d) (y : Space3) :
    restore X 0 y (V.vector k) =
      restore X₀ 0 y ((mountedOnElementary F plan o hs hr V).vector k) := rfl

/-- The elementary mass and restored-Gram tails suffice for the parity installation at
every restricted cut. Each mounted level comes from compression of the actual mesh level. -/
theorem eventually_mount_cut_mesh (c : Constants) (p : Body.Calibration b)
    {τ Cf rate rate' count ext : ℝ} {bound : ℕ → ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) (hRate : 0 < rate) (hGap : rate' < rate)
    (hBound : ∀ n, 0 ≤ bound n) :
    ∀ᶠ j : ℕ in atTop,
      ∀ {axes : WeightedAxes} {m : ℕ → ℕ}
        (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws axes m)
        (o : OperatingData completedHilbert) {ρ : ℝ} (hs : 0 < ρ)
        (hr : ρ ≤ (finalCut F plan o).Q.cutoff.chart.radius),
        let x := ChartRestriction.cut (finalCut F plan o) hs hr
        ∀ {w : Field x} {f : Factors x} {J : ℝ} {H : Barrier}
          (B : Canonical.BH.System w f J H), ∀ key : Live B, key.val.1 = j →
        ∀ (P : Opening B key.val), P.d.rate ≤ rate' →
        ∀ (M : MeshFilling p P τ Cf rate count ext bound) {Cpar : ℝ},
          max 2 (count + 3) ≤ Cpar →
          ∃ V : MountedMesh p P τ Cpar rate' count ext (fun n => Real.sqrt 2 * bound n),
            ∀ i, MountedLevel.FromCompression (M.level i) (V.atLevel i) := by
  let x₀ := (elementaryInputs c).witness
  have hτ₈ : τ ≤ 1/8 := hτ'.trans (by norm_num)
  obtain ⟨m₀, h₀⟩ := eventually_atTop.mp
    ((eventually_rank_budget (x := x₀) (p := p) (τ := τ) (count := count) (ext := ext)
      (bound := bound) hRate hGap).and (eventually_gt_atTop (0 : ℝ)))
  obtain ⟨m₁, h₁⟩ := eventually_atTop.mp (eventually_inputs
    (x := x₀) (p := p) (rate := rate') (count := count) (ext := ext)
    (bound := fun n => Real.sqrt 2 * bound n) hτ hτ₈)
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9/10)).comp hr
  filter_upwards [ht.eventually_ge_atTop (max m₀ m₁), eventually_cross_restore (x := x₀) p hτ.le hτ']
    with j hj hCross
  intro axes m F plan o ρ hs hr x w f J H B key hKey P hMesh M Cpar hCpar
  have mass_floor (i : HighLevel key.val) : max m₀ m₁ ≤ mass key.val i.1 := by
    have hf : max m₀ m₁ ≤ threshold key.val := by
      simpa only [Function.comp_apply, threshold, hKey] using hj
    exact hf.trans i.2.le
  have available (i : HighLevel key.val) :
      ∃ V : MountedLevel (x := x) p (mass key.val i.1) τ rate' count ext
        (fun n => Real.sqrt 2 * bound n) (dimension P.d i.1),
      MountedLevel.FromCompression (M.level i) V := by
    obtain ⟨hBudget, hm⟩ := h₀ (mass key.val i.1) ((le_max_left _ _).trans (mass_floor i))
    obtain ⟨hRank, hDim⟩ := hBudget (inputOnElementary F plan o hs hr (M.level i).input).shell
    obtain ⟨C⟩ := exists_compression (M.level i).input.shell
    let A := (C.toLevel hm hMesh hRank hDim hBound).input
    obtain ⟨R, ⟨S⟩⟩ := h₁ (mass key.val i.1) ((le_max_right _ _).trans (mass_floor i))
      (inputOnElementary F plan o hs hr A)
    let R' : Room A := { R with }
    let S' : Triple x (nearestScale (mass key.val i.1)) τ := { S with }
    exact ⟨MountedLevel.ofCompression C hm hMesh hRank hDim hBound R' S',
      C, hm, hMesh, hRank, hDim, hBound, R', S', rfl⟩
  let atLevel (i : HighLevel key.val) := Classical.choose (available i)
  refine ⟨⟨atLevel, hCpar, M.mass_ge_one, ⟨hτ, hτ₈⟩, ?_⟩,
    fun i => Classical.choose_spec (available i)⟩
  intro i i' hne k k' y y'
  rw [restoreMountedOnElementary, restoreMountedOnElementary]
  exact hCross key.val hKey (hKey ▸ key.property.2.1) i i' hne
    (mountedOnElementary F plan o hs hr (atLevel i))
    (mountedOnElementary F plan o hs hr (atLevel i')) k k' y y'

end QG.Scalar.Integration.RegisteredEmission
