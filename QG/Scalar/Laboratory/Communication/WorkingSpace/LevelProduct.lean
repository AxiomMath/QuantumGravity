import QG.Scalar.Laboratory.Communication.WorkingSpace.LevelRise
import QG.Scalar.Laboratory.Communication.WorkingSpace.SingleTransfer

/-! Products of the exact one-plane rises and vacuum projections
for a supplied list of occupation axes. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Approximation Oscillator Recognition Fields Canonical.InstalledSupply
open QG.Scalar.Binding.ReceiptPrecursorSwapComparison (vacuumProjection)

variable {H : Hilbert} {ι : Type}

/-- The product uses the supplied list order, with the tail acting first. -/
def levelRiseProduct (A : ι → PlaneAction H (1 + 0)) (B : Resolution 1 0)
    (axes : List ι) (a : ι → ℕ) : Op H :=
  (axes.map (fun i => levelRise (A i) B (a i))).prod

def levelVacuumProduct (A : ι → PlaneAction H (1 + 0)) (axes : List ι) : Op H :=
  (axes.map (fun i => vacuumProjection (A i))).prod

variable {c : Constants} {x : Realized c} {K : Hilbert}
  (D : Columns x.H (ι → ℕ)) (A : ι → PlaneAction x.H (1 + 0)) (B : Resolution 1 0)
  (U : K.E ≃ₗᵢ[ℂ] Osc (1 + 0)) (ht : Total (ket one_pos B U))
  {Q P : ι → Spectrum x.H}
  (hD : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (Q i) (P i) i)
  (hQ : ∀ i, Stone (Q i) fun t => (A i).W (PlaneAction.point B (t • axisKick B 0)))
  (hP : ∀ i, Stone (P i) fun t => (A i).W (PlaneAction.point B (t • phaseTurn (axisKick B 0))))

include B U ht hD hQ hP

theorem levelRiseProduct_apply_zero (axes : List ι) (hAxes : axes.Nodup)
    (hCover : ∀ i, i ∈ axes) (a : ι → ℕ) (v : D.rem.E) :
    levelRiseProduct A B axes a (D.V 0 v) = D.V a v :=
  singlePlane_changeProduct D A B U ht hD hQ hP a (fun i => levelRise (A i) B (a i))
    (fun i => levelRise_vacuum (A i) B (a i) U ht) axes hAxes hCover v

theorem levelVacuumProduct_eq (axes : List ι) (hCover : ∀ i, i ∈ axes) :
    levelVacuumProduct A axes = projector (D.V 0) :=
  singlePlane_vacuumProduct D A B U ht hD hQ hP axes hCover

end QG.Scalar.Measurements.Laboratory
