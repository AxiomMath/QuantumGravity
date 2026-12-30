import QG.Scalar.Integration.SlowRows.RegisteredOrderedTrial
import QG.Scalar.Integration.SlowRows.RegisteredAnnularFit

/-! Compare the original rows at the two fine-cell edges of the ordered trial. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Integration

open ScalarModel Recognition Spectral Fields Scattering
open Canonical Canonical.RadialDelay Canonical.RadialGroup Canonical.UpperClock

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
  {d : Design c M} {V : CellReserve.Data x M ϑ}
  {scale price : ℝ}

local notation "edge(" e ")" => c.mass * M.edge e

/-- Use the same ordered summands at the two compressed edges and in the
fine joint trial. The signed limits use the actual reserve and fitted map. -/
theorem registeredOrderedTrial_annular_fit
    (A : ℕ → MovingOrderedWaitShell x.H)
    (D : TrialShellBounds x.F.energy (fun k => (A k).interaction ((2 : ℝ)^k)) scale price)
    {R : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower}
    (T : RegisteredShellFineTrial (d := d) (V := V) R D)
    (F : Fit d V) (hFlat : F.flat = T.joint) (j : ℕ) (m : Option ℕ)
    (sLower sUpper : ℝ)
    (spatial : ∀ e ∈ ({j, j+1} : Finset ℕ), ∀ k ∈ coarseBoundaryShells D edge(e),
      Commute (coarseBoundaryShell x (fun k => (A k).interaction ((2 : ℝ)^k)) edge(e) k)
        (coarseSpatialCut x edge(e)))
    (rows : ∀ e ∈ ({j, j+1} : Finset ℕ), ∀ k ∈ coarseBoundaryShells D edge(e),
      AnnularShellDecay x (coarseBoundaryShell x (fun k => (A k).interaction ((2 : ℝ)^k)) edge(e) k))
    (hMatch :
      let hl := shellBoundaryTests_of_annularRows D edge(j) (spatial j (by simp)) (rows j (by simp))
      let hu := shellBoundaryTests_of_annularRows D edge(j+1) (spatial (j+1) (by simp)) (rows (j+1) (by simp))
      let P := F.X * upperCountClass x V.blocks j m
      P * (installedUpperJointCut F edge(j+1) - (registeredShellBoundary D M (j+1) sUpper hu).cut) =
      P * (installedUpperJointCut F edge(j) - (registeredShellBoundary D M j sLower hl).cut))
    {massFloor high a : ℝ} (hm : M.B < massFloor) (hh : M.B < high)
    (hres : 1 ≤ V.blocks.Eres) (hTrial : TrialCellReserve F j m) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hPolar :
      let X := fittedTrialWithoutReserve F j m
      let Z := fittedFreeWithoutReserve F j m
      let hX := fittedTrialWithoutReserve_projection F hres j m hTrial
      let hZ := fittedFreeWithoutReserve_projection F hres j m
      unitaryOp F.map * goodOverlap X Z hX hZ a = fittedPartial X Z hX hZ a) :
    ∃ B : RegisteredRoundedCell F j m,
      (let P := F.X * upperCountClass x V.blocks j m
       P * T.joint.P {p | max p.1 ‖p.2‖ ∈ Ico edge(j) edge(j+1)} =
         P * (B.upper.cut - B.lower.cut)) ∧
      ∀ (out : Bool) (v : x.H.E), registeredUpperFreeClass F j m v = v →
        Tendsto (fun t => freeTranslate x F.map t v - v) (times out) (𝓝 0) ∧
        Tendsto (fun t => freeTranslate x F.map.symm t v - v) (times out) (𝓝 0) := by
  let B := registeredAnnularRoundedCell D F j m sLower sUpper spatial rows hMatch
  exact ⟨B, registeredAnnularRoundedCell_physicalEdges D F j m B T hFlat,
    registeredRounded_fit_tendsto F hm hh j m B hres hTrial ha hPolar⟩

end QG.Scalar.Integration
