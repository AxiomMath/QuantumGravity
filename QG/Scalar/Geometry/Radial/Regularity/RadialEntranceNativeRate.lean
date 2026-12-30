import QG.Scalar.Geometry.Radial.Regularity.RadialEntranceStress

/-! Strong spatial differentiation of the actual native ADM entrance rows. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow QG.Approximation

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- For a fixed date and any smooth direction, the native scalar and tensor
momentum and each Cartesian configuration gradient have a smooth physical
Lebesgue L² lift on the literal affine entrance ray near its centre. The
derivative of the lift agrees almost everywhere with the derivative of the
same native row at every point, before the tensor TT projection. -/
theorem radial_affine_native_row_hasDerivAt
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w)
    (c : ScalarModel.Component) (q : Option Axis) :
    ∃ F : ℝ → RealL2, ∃ d : Function3, ∃ hd : MemLp d 2 volume,
      (∀ᶠ s in 𝓝 0, ⇑(F s) =ᵐ[volume] radialAffineRow A t w c q s) ∧
      HasDerivAt F (hd.toLp d) 0 ∧
      ∀ x, HasDerivAt (fun s => radialAffineRow A t w c q s x) (d x) 0 := by
  obtain ⟨C,_,hDirection⟩ := radial_selected_direction_on_compact A
    (isCompact_singleton (x := t))
  obtain ⟨r,ht,hw'⟩ := hDirection t (mem_singleton t) w hw
  rw [← ht, ← hw']
  apply EntrancePhysical.SmoothRay.derivative
  rcases c with ⟨i,j⟩ | ⟨⟩
  · cases q with
    | none => exact EntrancePhysical.tensor_momentum isCompact_singleton r i j
    | some a => exact EntrancePhysical.tensor_metric_gradient isCompact_singleton r a i j
  · cases q with
    | none => exact EntrancePhysical.scalar isCompact_singleton r none
    | some a => exact EntrancePhysical.scalar isCompact_singleton r (some a)

end QG.Scalar.Geometry.Dirichlet
