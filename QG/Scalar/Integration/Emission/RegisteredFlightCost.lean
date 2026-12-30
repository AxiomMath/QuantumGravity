import QG.Scalar.Integration.Emission.RegisteredFlightEarly

/-! The logical test on a separated opening is a sum over the
ordinary prefix instrument. It is independent of the background
realization used to take the physical record. -/

noncomputable section

open MeasureTheory Set
open scoped Classical ComplexOrder ENNReal Matrix Topology

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.IdleLaw
open QG.Scalar.Microscopic QG.Scalar.Microscopic.StationaryFirstZeroTrace QG.Scalar.Microscopic.StationaryFirstZeroSelection
open private installTuple_mix from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

/-- Changing the physical realization and harmonic coordinates has
no effect on the finite logical menu at these original levels. -/
theorem flight_logical_eq {c : Constants} (x y : Realized c) (H H' : Harmonics)
    {s : IdleLaw.Setting} {d : Mesh s} (A : Allocation d) {F : Barrier} {initial : ℕ}
    (root : UpperLevel (d := d) initial) (G : StationaryContactData d)
    (E : ExteriorFallbackMargins d) (J : Finset ℕ)
    (hJ : ∀ m : UpperLevel (d := d) initial, m.val ∈ J)
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → EuclideanSpace ℂ (Fin (dimension d root.val))) :
    logicalMenuError x H A root (F := F) G E J hJ v =
      logicalMenuError y H' A root (F := F) G E J hJ v := by
  funext z
  let w := restrictMenuTuple (d := d) J hJ z
  unfold logicalMenuError logicalResidenceError
  refine congrArg (fun f : ι → ℝ => Finset.univ.sup' Finset.univ_nonempty f) ?_
  funext i
  exact (logicalQuadratic_eq_prefix x H A root (F := F) G E hsep (root.val+1)
    (WithLp.ofLp (v i)) w (installTuple G w) (installTuple_mix G w)).trans
      (logicalQuadratic_eq_prefix y H' A root (F := F) G E hsep (root.val+1)
        (WithLp.ofLp (v i)) w (installTuple G w) (installTuple_mix G w)).symm

end QG.Scalar.Integration.RegisteredEmission
