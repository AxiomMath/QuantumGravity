import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCosine
import QG.Canonical.BlackHoles.PolygonView

/-! Projected-axis screen frames on the normalized momentum patches of the splitting shell.
-/

noncomputable section

open Filter Set Metric
open scoped Topology ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel
open QG.Canonical.PolygonView (unit cross)

set_option maxHeartbeats 1000000

/-- Projection of the fixed pole into the plane perpendicular to the momentum. -/
def wickVertexFramePole (w k : Space3) : Space3 :=
  w - (⟪k, w⟫_ℝ / ‖k‖^2) • k

/-- The two real linear tensor polarizations. The corresponding scalar mode has
constant frame component one. -/
def wickVertexFrameEntry (w : Space3) (spin : Bool) (ij : Axis × Axis) (k : Space3) : ℝ :=
  let u := unit (wickVertexFramePole w k)
  let v := cross (unit k) u
  if spin then (u ij.1 * v ij.2 + v ij.1 * u ij.2) / Real.sqrt 2
  else (u ij.1 * u ij.2 - v ij.1 * v ij.2) / Real.sqrt 2

private theorem wickVertexFramePole_smooth (w : Space3) {k : Space3} (hk : k ≠ 0) :
    ContDiffAt ℝ ∞ (wickVertexFramePole w) k := by
  have hN : ContDiffAt ℝ ∞ (fun z : Space3 => ‖z‖ ^ 2) k :=
    (contDiffAt_id.norm ℝ hk).pow 2
  have hInner : ContDiffAt ℝ ∞ (fun z : Space3 => ⟪z, w⟫_ℝ) k :=
    contDiffAt_id.inner ℝ contDiffAt_const
  exact contDiffAt_const.sub ((hInner.div hN (pow_ne_zero _ (norm_ne_zero_iff.mpr hk))).smul
    contDiffAt_id)

private theorem wickVertexFrame_unit_smooth {k : Space3} (hk : k ≠ 0) :
    ContDiffAt ℝ ∞ unit k :=
  ((contDiffAt_id.norm ℝ hk).inv (norm_ne_zero_iff.mpr hk)).smul contDiffAt_id

private theorem wickVertexFrame_cross_smooth {u v : Space3 → Space3} {k : Space3}
    (hu : ContDiffAt ℝ ∞ u k) (hv : ContDiffAt ℝ ∞ v k) :
    ContDiffAt ℝ ∞ (fun z => cross (u z) (v z)) k := by
  have hU (i : Axis) : ContDiffAt ℝ ∞ (fun z => u z i) k :=
    (contDiffAt_piLp_apply 2 (i := i)).comp k hu
  have hV (i : Axis) : ContDiffAt ℝ ∞ (fun z => v z i) k :=
    (contDiffAt_piLp_apply 2 (i := i)).comp k hv
  apply (contDiffAt_piLp 2).2
  intro i
  fin_cases i
  · exact ((hU 1).mul (hV 2)).sub ((hU 2).mul (hV 1))
  · exact ((hU 2).mul (hV 0)).sub ((hU 0).mul (hV 2))
  · exact ((hU 0).mul (hV 1)).sub ((hU 1).mul (hV 0))

/-- The transverse-pole condition is the only angular regularity needed. -/
theorem wickVertexFrameEntry_smooth (w : Space3) (spin : Bool) (ij : Axis × Axis)
    {k : Space3} (hk : k ≠ 0) (hw : wickVertexFramePole w k ≠ 0) :
    ContDiffAt ℝ ∞ (wickVertexFrameEntry w spin ij) k := by
  have hu : ContDiffAt ℝ ∞ (fun z => unit (wickVertexFramePole w z)) k :=
    (wickVertexFrame_unit_smooth hw).comp k (wickVertexFramePole_smooth w hk)
  have hv := wickVertexFrame_cross_smooth (wickVertexFrame_unit_smooth hk) hu
  have hU (i : Axis) : ContDiffAt ℝ ∞ (fun z => unit (wickVertexFramePole w z) i) k :=
    (contDiffAt_piLp_apply 2 (i := i)).comp k hu
  have hV (i : Axis) : ContDiffAt ℝ ∞ (fun z => cross (unit z) (unit (wickVertexFramePole w z)) i) k :=
    (contDiffAt_piLp_apply 2 (i := i)).comp k hv
  cases spin
  · exact (((hU ij.1).mul (hU ij.2)).sub ((hV ij.1).mul (hV ij.2))).div_const _
  · exact (((hU ij.1).mul (hV ij.2)).add ((hV ij.1).mul (hU ij.2))).div_const _

private theorem wickVertexFramePole_scale (w k : Space3) {s : ℝ} (hs : 0 < s) :
    wickVertexFramePole w (s • k) = wickVertexFramePole w k := by
  by_cases hk : k = 0
  · subst k
    simp
  have h : (s * ⟪k, w⟫_ℝ / (s * ‖k‖) ^ 2) * s = ⟪k, w⟫_ℝ / ‖k‖^2 := by
    field_simp [hs.ne', norm_ne_zero_iff.mpr hk]
  rw [wickVertexFramePole, wickVertexFramePole, real_inner_smul_left, norm_smul,
    Real.norm_of_nonneg hs.le, smul_smul, h]

private theorem wickVertexFrame_unit_scale (k : Space3) {s : ℝ} (hs : 0 < s) :
    unit (s • k) = unit k := by
  by_cases hk : k = 0
  · subst k
    simp
  unfold QG.Canonical.PolygonView.unit
  rw [norm_smul, Real.norm_of_nonneg hs.le, smul_smul]
  congr 1
  field_simp [hs.ne', norm_ne_zero_iff.mpr hk]

/-- Dilation from the template ring to the actual ring leaves the orthogonal
frame unchanged. -/
theorem wickVertexFrameEntry_scale (w k : Space3) (spin : Bool) (ij : Axis × Axis)
    {s : ℝ} (hs : 0 < s) :
    wickVertexFrameEntry w spin ij (s • k) = wickVertexFrameEntry w spin ij k := by
  simp only [wickVertexFrameEntry, wickVertexFramePole_scale w k hs, wickVertexFrame_unit_scale k hs]

end QG.Scalar.Fields
