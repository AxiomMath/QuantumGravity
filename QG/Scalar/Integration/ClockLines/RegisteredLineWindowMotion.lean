import QG.Canonical.BlackHoles.RegularEnergy
import QG.Scalar.Fields.Occupation.GuardDiagonals
import QG.Scalar.Fields.Operators.PlateauFit
import QG.Scalar.Scattering.Radial.RadialMotionCore

/-! Radial motion preserves the active-energy and number windows of the
canonical regular compression. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Recognition Canonical
open Scattering (RadialMotion wave_extensionality)
open Scattering.FittedRoundedSymmetry (bounded_real_commutes)
open Fields (activeObservable plateauWindow_borel)
open private shellMask_spatiallyEquivariant from QG.Scalar.Scattering.Reserves.PhysicalFibreFreeSymmetry

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}
  {b : Guard.Cut x s J} (W : Canonical.BH.Windows b) (M : RadialMotion)

/-- The shell formula for the actual active energy reduces each measurable
event to a permutation-invariant and rotation-invariant shell projection. -/
theorem lineActiveEnergy_event_motion (j : ℕ) (E : Set ℝ) (hE : MeasurableSet E) :
    Function.Commute ((W.activeEnergy j).P E) (M.act x) := by
  let a := activeObservable c (s.band j) (r j)
  let A (n : ℕ) := a.value n ⁻¹' E
  have hA (n : ℕ) : MeasurableSet (A n) := a.measurable n hE
  have hPerm (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Shell n) : k ∘ σ ∈ A n ↔ k ∈ A n := by
    simp only [A, mem_preimage, a.perm]
  have hProjection :
      (W.activeEnergy j).P E = CellRegion.shellSetProjection x A hA hPerm := by
    apply ContinuousLinearMap.ext
    intro v
    apply wave_extensionality x.F
    intro n
    filter_upwards [W.low j E hE n v, CellRegion.shellSetProjection_wave x A hA hPerm n v]
      with k hLow hShell
    rw [hShell]
    funext i
    change _ = (if a.value n k ∈ E then x.F.wave n v k else 0) i
    rw [hLow i]
    change (if a.value n k ∈ E then x.F.wave n v k i else 0) = _
    split <;> rfl
  rw [hProjection]
  refine M.op_commute (shellMask_spatiallyEquivariant x A hA hPerm ?_)
  intro R n k
  change sumEnergy c (R ∘ k) (scaledEdge (s.band j) (r j)) ∈ E ↔
    sumEnergy c k (scaledEdge (s.band j) (r j)) ∈ E
  simp only [sumEnergy, frequency, Function.comp_apply, R.norm_map]

/-- Radial motion commutes with the active-energy plateau of the canonical windows. -/
theorem lineEnergyWindow_motion (j : ℕ) :
    Function.Commute (W.energy.window (W.activeEnergy j) j 1) (M.act x) := by
  have hEvents (E : Set ℝ) (hE : MeasurableSet E) :
      Function.Commute ((W.activeEnergy j).P E) (M.realAction x) := by
    intro v
    simpa only [M.realAction_apply x] using lineActiveEnergy_event_motion W M j E hE v
  have hComm := bounded_real_commutes (M.realAction x) (W.activeEnergy j) hEvents
    (plateauWindow_borel W.energy j 1)
  intro v
  simpa only [Plateau.window, M.realAction_apply x] using hComm v

/-- Radial motion commutes with the count plateau at the canonical squared scale. -/
theorem lineCountWindow_motion (j : ℕ) :
    Function.Commute (W.counts.window x.F.number j ((r j) ^ 2)) (M.act x) := by
  have hEvents (E : Set ℝ) (hE : MeasurableSet E) :
      Function.Commute (x.F.number.P E) (M.realAction x) := by
    intro v
    simpa only [M.realAction_apply x] using M.number_commute (x := x) hE v
  have hComm := bounded_real_commutes (M.realAction x) x.F.number hEvents
    (plateauWindow_borel W.counts j ((r j) ^ 2))
  intro v
  simpa only [Plateau.window, M.realAction_apply x] using hComm v

end QG.Scalar.Integration.RegisteredClockBlocks
