import QG.Scalar.Scattering.Reserves.ReserveProjectionDecay

/-! The free decay of every canonical lane, including its named projection. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellReserve Canonical.LogMass Canonical.RadialDelay CellProfiles

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff} {j n : ℕ}

/-- Exact membership alone identifies the lane's projection with the one
controlled by the radial coefficient bound. -/
theorem reserveLane_decays {p : Profile c M ϑ j} {shapes : Space3 → Set (Shell (2+n))}
    (L : Lane x p shapes) :
    letI := L.closed.completeSpace_coe
    Canonical.CellFrame.decaysOnFree x L.range.starProjection := by
  let K := reserveRange x p shapes
  have hK : L.range = K := Submodule.ext L.exactRange
  have h : ∀ (G : Submodule ℂ x.H.E) (hG : IsClosed (G : Set x.H.E)), G = K →
      letI := hG.completeSpace_coe
      Canonical.CellFrame.decaysOnFree x G.starProjection := by
    intro G hG h
    subst G
    exact reserveProjection_decays x p shapes
  exact h L.range L.closed hK

theorem fourReserve_decays (x : Realized c) (M : UpperMesh) (ϑ : Cutoff) (j : ℕ) :
    let L := (fourReserve x M ϑ j).lane
    letI := L.closed.completeSpace_coe
    Canonical.CellFrame.decaysOnFree x L.range.starProjection :=
  reserveLane_decays (n := 2) (fourReserve x M ϑ j).lane

end QG.Scalar.Scattering
