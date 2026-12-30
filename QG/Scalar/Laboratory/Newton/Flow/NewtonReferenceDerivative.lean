import QG.Scalar.Laboratory.Newton.Flow.NewtonTrialCentres

/-! The signed reference curve in order-two coordinates. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Canonical.BH.RegularFlow
open private newton_strong_centre_coordinates from QG.Scalar.Laboratory.Newton.Shear.NewtonStrongCentre

set_option autoImplicit false

/-- The forward shear differentiates on the signed entrance interval,
including both endpoints, with the two bilinear contributions. -/
theorem newton_reference_derivative {c : Constants} {C : Chart c} {e : Canonical.Evolution C}
    {S : History → Tangent} {z : Label} {δ T : ℝ} (h : Geometry.ShortSignedEntrance e S z δ T)
    {s : ℝ} (hs : |s| ≤ T) :
    let u := e.flow (energyData c z)
    let x := fun r => newtonStrongCentre c (u r)
    let p := coordinates 2 (u s)
    let v := coordinates 2 (vectorField (e.grad (u s)))
    HasDerivAt (fun r => coordinates 2 (x r))
      (v + trialEinsteinStrongShear c v p + trialEinsteinStrongShear c p v) s := by
  intro u x p v
  let a (r : ℝ) := coordinates 2 (u r)
  let B := trialEinsteinStrongShear c
  have ha : HasDerivAt a v s := (h.derivatives hs).1 2
  have hQuad := B.hasDerivAt_of_bilinear (fun _ => ha) (fun _ => ha)
  have hd : HasDerivAt (fun r => a r + B (a r) (a r)) (v + B v p + B p v) s := by
    have hSum := ha.add hQuad
    change HasDerivAt (fun r => a r + B (a r) (a r)) (v + (B (a s) v + B v (a s))) s at hSum
    rw [add_comm (B (a s) v) (B v (a s)), ← add_assoc] at hSum
    exact hSum
  refine hd.congr_of_eventuallyEq ?_
  have hNear := abs_lt.mp (hs.trans_lt h.horizon.2)
  filter_upwards [Ioo_mem_nhds hNear.1 hNear.2] with r hr
  have hX : X 2 (u r) := (h.solves.2 r (Ioo_subset_Icc_self hr)).2.1 2
  exact (newton_strong_centre_coordinates c hX).2

/-- The full signed family of fitted centres is compact in order-two coordinates. -/
theorem newton_reference_compact {c : Constants} {C : Chart c} {e : Canonical.Evolution C}
    {S : History → Tangent} {z : Label} {δ T : ℝ} (h : Geometry.ShortSignedEntrance e S z δ T) :
    IsCompact (coordinates 2 '' newtonTrialCentres e z T) := by
  rw [newtonTrialCentres, Set.image_image]
  apply isCompact_Icc.image_of_continuousOn
  intro s hs
  exact (newton_reference_derivative h (abs_le.mpr hs)).continuousAt.continuousWithinAt

end QG.Scalar.Laboratory
