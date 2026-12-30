import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockCompensated
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingOpeningWait
import QG.Scalar.Fields.Returns.Closing.RareReturnInstalledFactors

/-! Eliminate the fixed low prefix on the exact opening and its signed flight. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Scattering
open private closing_nonlinear_lab_inputs from QG.Scalar.Fields.Returns.Closing.RareReturnClosingNonlinearQuadratic
open private opening_band_edge_eventually opening_cut_free_commutes from QG.Scalar.Fields.Returns.Closing.RareReturnClosingOpeningWait

variable {c : Constants} {x : Realized c}

/-- The opening correction in the physical clock involves only the
regular and radial factors once the original occupied opening sectors
enter the fixed laboratory window of the registered prefix. This holds
also at the endpoint of the signed flight and uses the exact derivative
rather than a graph premise on that derivative. -/
theorem rareReturn_closing_clock_opening_factors {f : Factors x}
    (hAssigned : Assigned x f) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (hscalar : ScalarOnly (amplitude c.hbar z))
    (T : ℝ) {d : ℝ} (hd : 0 < d)
    (hPrefix : ∀ v, boundedEnergy x d v →
      f.placement (f.binding (f.clockRotation.symm (f.occupied (f.emission v)))) = v) :
    ∀ᶠ L : ℝ in atTop,
      let g := L • dilate L (amplitude c.hbar z)
      let opening := deriv (fun β : ℝ => A.W S B ((β : ℂ) • g) S.vac) 0
      let t := L*T
      let U := x.J.trans x.energyMap
      let D := (x.F.scaling L).symm
      let V := U.trans D
      let P := f.regular.trans f.radial
      let pair := D.symm (rareReturn_centeredFreeColumn A S B z T L)
      rareReturn_exitDerivative w (closingPulse c T z hz) L - V pair =
        D (x.F.free t (P opening) - P (x.F.free t opening)) := by
  obtain ⟨δ, M, hδ, hδM, hf⟩ := hz.2.2
  have hM := (hδ.trans hδM).le
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    opening_band_edge_eventually (c := c) hδ hM hd] with L hL hEdge
  intro g opening t U D V P pair
  obtain ⟨hg, _, hBand, _, _, _⟩ := closing_nonlinear_lab_inputs hz.1 hf T hL
  obtain ⟨hOpening, hDeriv, _⟩ :=
    rareReturn_closing_clock_compensated_identity hAssigned w A S B hx z hz hscalar T hL
  have hCap : boundedEnergy x d opening :=
    rareReturn_closing_opening_energy_cap hAssigned w A S B hx
      hδ hM hL hg hBand hOpening hEdge
  have hFreeCap : boundedEnergy x d (x.F.free t opening) := by
    change x.F.energy.P (Iic d) (x.F.free t opening) = _
    rw [opening_cut_free_commutes, show x.F.energy.P (Iic d) opening = opening from hCap]
  have hTail (v : x.H.E) (hv : boundedEnergy x d v) : U v = P v := by
    change x.energyMap (x.J v) = f.radial (f.regular v)
    rw [rareReturn_assigned_energy_order hAssigned, hPrefix v hv]
  change rareReturn_exitDerivative w (closingPulse c T z hz) L =
    V pair + D (x.F.free t (U opening) - U (x.F.free t opening)) at hDeriv
  rw [hDeriv, add_sub_cancel_left, hTail opening hCap, hTail _ hFreeCap]

end QG.Scalar.Fields
