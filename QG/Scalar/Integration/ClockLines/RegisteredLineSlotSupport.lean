import QG.Scalar.Integration.Emission.RegisteredPolygonSlots
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighRestTransfer

/-! Support of the zeroth polygon copy before registration. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredEmission.RawCopies

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw
open Canonical.PolygonView (Occupied)
open private supportedSpace supportedSpace_closed from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighRestTransfer

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {IZ : Iso x.H x.H} {C₀ : ℝ} {N : ℕ}
  (D : RawCopies x IZ C₀ N)

/-- The closed span of the original copy lies in the zeroth wave span
on its dyad and retains occupation on its own chart. -/
theorem lineSlotSupport (q : D.Key) (v : x.H.E)
    (hv : v ∈ closure (Submodule.span ℂ ((D.copies q).generators 0) : Set x.H.E)) :
    v ∈ closure (Submodule.span ℂ (D.waves 0 (D.s q).1) : Set x.H.E) ∧
      QG.Scalar.Microscopic.PhysicalPolygonRead.IsOccupied (x := x) (D.chart q) v := by
  have hWaves : (D.copies q).generators 0 ⊆ D.waves 0 (D.s q).1 :=
    fun u hu => ⟨q, rfl, hu⟩
  refine ⟨closure_mono (Submodule.span_mono hWaves) hv, ?_⟩
  let S := supportedSpace x (fun _ k σ => Occupied (D.chart q) c k σ)
  change v ∈ (S : Set x.H.E)
  have hSpan : Submodule.span ℂ ((D.copies q).generators 0) ≤ S := by
    apply Submodule.span_le.mpr
    rintro u ⟨F, _, z, f, _, hPlaced⟩
    exact hPlaced.1
  have hClosed : IsClosed (S : Set x.H.E) := supportedSpace_closed _
  exact closure_minimal hSpan hClosed hv

end QG.Scalar.Integration.RegisteredEmission.RawCopies
