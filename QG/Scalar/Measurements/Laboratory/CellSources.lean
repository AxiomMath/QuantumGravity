import QG.Scalar.Measurements.Laboratory.CellCut
import QG.Scalar.Measurements.Laboratory.SwapWindows
import QG.Scalar.Measurements.Laboratory.CompressedSpatial
import QG.Scalar.Measurements.Laboratory.ProjectionSource
import QG.Scalar.Measurements.Laboratory.ProjectionBinding
import QG.Scalar.Measurements.Laboratory.PatchInsert

/-! Every active upper cell has a physical recoil source and its own
disjoint bank of target patches. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory.ElementaryPlan

open ScalarModel Boson Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open QG.Scalar.Binding.BindingPhysicalSource (SourceAtRadius)
open QG.Scalar.Binding.BindingPhysicalInsert (PlansAtRadius embedding)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {c : Constants} {P Q : ℕ → JointPrice} (Y : ElementaryPlan c P Q) {M : UpperMesh}

theorem cutStar (j : ℕ) : IsStarProjection (Y.cut j) :=
  ⟨(Y.project j).2, (Y.project j).1⟩

def part (M : UpperMesh) (j : ℕ) (hj : Y.start ≤ j) (l : ℕ) : Op completedHilbert :=
  (Y.request j hj).piece (Y.cutStar j) M l

theorem part_below (M : UpperMesh) (j : ℕ) (hj : Y.start ≤ j) (l : ℕ) :
    (Y.part M j hj l).range ≤ (Y.cut j).range :=
  (Y.request j hj).piece_below (Y.cutStar j) M l

theorem part_spatial (M : UpperMesh) (j : ℕ) (hj : Y.start ≤ j) (l : ℕ) :
    Canonical.CellFrame.spatiallyEquivariant (base c) (Y.part M j hj l) :=
  compressed_spatial (x := base c) (E := M.cell l) (Y.cutStar j) (Y.request j hj).bounded
    (Y.tests hj).2.2.1 (Y.tests hj).2.2.2 measurableSet_Ico

variable (G : ∀ j, Y.start ≤ j → Bins M j)

abbrev Slot := {a : ℕ × ℕ // ∃ h : Y.start ≤ a.1, a.2 ∈ (G a.1 h).cells}

def source (a : Y.Slot G) : SourceAtRadius (x := base c) 2 :=
  let hj := a.property.choose
  projectionSource (Y.tests hj).1 (Y.part M a.val.1 hj a.val.2)
    (Y.part_below M _ hj _) (Y.part_spatial M _ hj _)

def target (a : Y.Slot G) : PlansAtRadius 2 :=
  Patches.plans M a.val ((G _ a.property.choose).high a.property.choose_spec)

theorem source_below (a : Y.Slot G) :
    (Y.source G a).space ≤ (Y.cut a.val.1).range :=
  Y.part_below M _ a.property.choose _

theorem source_clean (a : Y.Slot G) (v : (Y.source G a).space) :
    QG.Scalar.Binding.MovingCompatibility.NoScalarVacancyWaves (base c) v.val := by
  obtain ⟨u, hu⟩ := Y.source_below G a v.property
  have e : Y.cut a.val.1 u = v.val := hu
  exact (congrArg (QG.Scalar.Binding.MovingCompatibility.NoScalarVacancyWaves (base c)) e).mp
    (projection_noVacancy (Y.tests a.property.choose).1 u)

private theorem orthogonal_ranges {H : Hilbert} {R S : Op H}
    (hR : IsSelfAdjoint R) (h : R * S = 0) {u v : H.E}
    (hu : u ∈ R.range) (hv : v ∈ S.range) : ⟪u,v⟫_ℂ = 0 := by
  obtain ⟨w,rfl⟩ := hu
  obtain ⟨z,rfl⟩ := hv
  have hZero : R (S z) = 0 := DFunLike.congr_fun h z
  change ⟪R w, S z⟫_ℂ = 0
  rw [← ContinuousLinearMap.adjoint_inner_right, hR.adjoint_eq, hZero, inner_zero_right]

theorem source_disjoint {a b : Y.Slot G} (hne : a ≠ b)
    (v : (Y.source G a).space) (w : (Y.source G b).space) :
    ⟪v.val, w.val⟫_ℂ = 0 := by
  by_cases h : a.val.1 = b.val.1
  · rcases a with ⟨⟨j,l⟩,hj⟩
    rcases b with ⟨⟨k,m⟩,hk⟩
    change j = k at h
    subst k
    have hl : l ≠ m := by rintro rfl; exact hne rfl
    exact (Y.request j hj.choose).piece_inner (Y.cutStar j) M hl v.property w.property
  · exact orthogonal_ranges (Y.project a.val.1).1 (Y.disjoint _ _ h)
      (Y.source_below G a v.property) (Y.source_below G b w.property)

theorem target_reads (a : Y.Slot G) (v : (Y.source G a).space) :
    (Patches.patch (base c) M a.val).reads (embedding (Y.target G a) (Y.source G a) v) :=
  Patches.reads M a.val ((G _ a.property.choose).high a.property.choose_spec) (Y.source G a) v

end QG.Scalar.Measurements.Laboratory.ElementaryPlan
