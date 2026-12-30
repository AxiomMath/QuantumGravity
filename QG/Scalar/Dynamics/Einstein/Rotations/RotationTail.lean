import QG.Scalar.Dynamics.Einstein.Opening.OpeningTail
import QG.Scalar.Dynamics.Einstein.Rotations.RotationOccupied
import QG.Scalar.Dynamics.Einstein.Rotations.RotationConversion
import QG.Scalar.Dynamics.Einstein.Rotations.RotationRestore

/-! The displaced rotation of the installed occupied pair and conversion. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering Witness Radiation
open QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSpeciesCompression QG.Scalar.Integration.RegisteredSpeciesBlocks QG.Scalar.Integration.RegisteredSplitting
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

/-- The two orientations of the installed physical tail give rotation cuts
at the same laboratory frame. -/
theorem rotation_tail {c : Constants} {A : CollisionData}
    {S : RadialRegistration.Selection c A} {n j₀ visible : ℕ} {η δ : ℝ}
    {cube : WickVertexCubeFamily n} {Z : Choice c cube 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D D' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y motion s first D D' shell)
    {L b : ℕ → ℝ} {x : ℕ → Amp} (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hx : BroadEntry c L b x) (sign : Bool) :
    let V := (Q.Sa.map.trans Q.Ss.map).symm.trans Q.R.map.symm
    let u := broadFrameLabel c L x
    RotationCut c L u u (fun _ => if sign then V else V.symm) := by
  obtain ⟨hy, hi⟩ := hx.labels hL hb S.design.windows
  have hSa (σ : Bool) := rotation_identity (rotation_occupied hL hy hi Q.Sa.map Q.anchor.sandwich σ)
  have hSs (σ : Bool) := rotation_identity (rotation_occupied hL hy hi Q.Ss.map Q.slow.sandwich σ)
  have hR (σ : Bool) := rotation_identity (rotation_conversion hL hy Q.conversion
    (half_pos (mul_pos (mass_pos c) (radialDyad_pos visible))) Q.lastPosition σ)
  cases sign
  · exact (((hR true).trans (hSa true) hL).trans (hSs true) hL).congr
      EventuallyEq.rfl EventuallyEq.rfl (Eventually.of_forall fun _ _ => by
        simp [LinearIsometryEquiv.symm_trans]
        rfl)
  · exact (((hSs false).trans (hSa false) hL).trans (hR false) hL).congr
      EventuallyEq.rfl EventuallyEq.rfl (Eventually.of_forall fun _ _ => by
        simp [LinearIsometryEquiv.symm_trans]
        rfl)

end QG.Scalar.Dynamics.Einstein
