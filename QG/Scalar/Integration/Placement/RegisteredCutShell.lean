import QG.Scalar.Integration.Placement.RegisteredCutStages
import QG.Scalar.Integration.Shapes.RegisteredShapeLateMount

/-! Use one physical hard family for the original mesh and the eventual
interior estimates. The shell and its parity compression are chosen
together at the two rates before installation. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation
open QG.Scalar.Microscopic.PhysicalStationaryOpening (StageDesign)
open QG.Scalar.Microscopic.PhysicalSelectedBodyWidth (width width_gt_ports filling_le_half_width)
open QG.Scalar.Microscopic.PhysicalInstalledParityFilling (MountedLevel)
open Records (refiningMesh)
open ShapeGrid (OriginalMount eventually_originalMount)

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- Stage data used by both the original signal and the registered graph. -/
structure OriginalStage where
  rate : ℝ
  count : ℝ
  exteriorRadius : ℝ
  bound : ℕ → ℝ
  hard : ℝ → completedHilbert.E

namespace OriginalStage

variable {c : Constants} {b : Radius}

/-- Retain the whole compression at every high digit, including the
attained level from which the compressed column came. -/
structure Mounted (A : OriginalStage) (p : Body.Calibration b)
    {s : IdleLaw.Setting} {d : Mesh s} {H : Null.Harmonics} {F : Barrier}
    {μ : Measure Mat3} {D : Canonical.PartnerFrame.Data s μ}
    (P : Canonical.PartnerPorts.Data (elementaryInputs c).witness H F d D) (τ : ℝ) (k : ℕ) (C : ℝ) where
  levels : OriginalLevels (elementaryInputs c).witness p d τ A.rate A.count A.exteriorRadius A.bound
  mount : OriginalMount p P τ C (refiningMesh k).rate A.count A.exteriorRadius
    (fun n => Real.sqrt 2 * A.bound n) A.hard
  compression : ∀ i, MountedLevel.FromCompression (levels.level i) (mount.level i)

/-- The same shell choice works at every allowed layout on the dyad. -/
def Ready (A : OriginalStage) (c : Constants) (p : Body.Calibration b)
    (τ : ℝ) (k : ℕ) (D : StageDesign) (j : ℕ) : Prop :=
  let C := width k D (A.count + 3)
  ∀ s : IdleLaw.Setting, s.1 = j → s.2.1 ∈ Canonical.Aperture.massRange j →
    ∀ d : Mesh s, d.rate ≤ (refiningMesh k).rate →
    ∀ {H : Null.Harmonics} {F : Barrier} {μ : Measure Mat3} {L : Canonical.PartnerFrame.Data s μ}
      (P : Canonical.PartnerPorts.Data (elementaryInputs c).witness H F d L),
      uniformFrames μ → 7 * P.C < C → d.C < C → Nonempty (A.Mounted p P τ k C)

theorem eventually_ready (A : OriginalStage) (c : Constants) (p : Body.Calibration b)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) (k : ℕ) (D : StageDesign)
    (rate : (refiningMesh k).rate < A.rate) (bd : ∀ n, 0 ≤ A.bound n)
    (physical : ∀ m > 0, Canonical.BodyPlacement.Hard (elementaryInputs c).witness
      b m τ (width k D (A.count + 3)) (A.hard m))
    (levels : ∀ᶠ j in atTop, ∀ s : IdleLaw.Setting, s.1 = j →
      s.2.1 ∈ Canonical.Aperture.massRange j → ∀ d : Mesh s, d.rate ≤ (refiningMesh k).rate →
        Nonempty (OriginalLevels (elementaryInputs c).witness p d τ
          A.rate A.count A.exteriorRadius A.bound)) :
    ∀ᶠ j in atTop, A.Ready c p τ k D j := by
  have hC := (show (22 : ℝ) ≤ 392 by norm_num).trans (width_gt_ports k D (A.count + 3)).le
  have mount := eventually_originalMount (elementaryInputs c).witness p hτ hτ'
    ((refiningMesh k).positive.2.2.2.2.2.1.trans rate) rate bd hC
    (filling_le_half_width k D (A.count + 3)) A.hard physical A.exteriorRadius
  filter_upwards [levels, mount] with j hj hm
  intro s hs hr d hd H F μ L P hu hp hc
  obtain ⟨W⟩ := hj s hs hr d hd
  obtain ⟨U, hU⟩ := hm s hs hr d hd W.level P hu hp hc
  exact ⟨⟨W, U, hU⟩⟩

end OriginalStage

end QG.Scalar.Integration.RegisteredEmission
