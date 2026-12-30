import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalEnergy
import QG.Scalar.Laboratory.Newton.Flow.NewtonDilationTranslation
import QG.Scalar.Laboratory.Newton.Flow.NewtonMassTranslation
import QG.Scalar.Laboratory.Newton.Densities.NewtonGramTranslation

/-! Spatial translation invariance of the physical rows and their fixed sum. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open _root_.QG.Scalar.Geometry (X_translate)
open Canonical.CellRegion (scale)
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private pairAmp_translate_self from QG.Scalar.Geometry.Dirichlet.PositionOrbit

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- The free energy is constant under physical spatial translations. -/
theorem newton_strong_free_translate {y : Amp} (hy : X 2 y) (v : Space3) :
    strongFree (trialStrongPoint (X_translate hy v)) = strongFree (trialStrongPoint hy) := by
  simp only [strongFree_weakNorm, weakNorm_physical, normAmp, pairAmp_translate_self]

private theorem physical_edge_translate (c : Constants) (a : ℝ) {j : ℕ} (hj : 3 ≤ j)
    {β : ℝ} (hb : 0 < β) (hbj : β ≤ (j:ℝ)^18) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {y : Amp} (hy : X 2 y) (v : Space3) :
    newtonPhysicalEdge c a hj hb hbj hℓ (trialStrongPoint (X_translate hy v)) =
      newtonPhysicalEdge c a hj hb hbj hℓ (trialStrongPoint hy) := by
  funext q
  by_cases hq : 1 ≤ q
  · simp only [newtonPhysicalEdge, dite_eq_left hq]
    refine Prod.ext (newton_center_mass_translate _ c a j (j^4-2) v hy) ?_
    exact Prod.ext (newton_center_gram_translate _ _ _ v hy)
      (newton_center_gram_translate _ _ _ v hy)
  · simp only [newtonPhysicalEdge, dite_eq_right hq]

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)

private theorem physical_middle_translate (j : {j : ℕ // P.first ≤ j})
    {y : Amp} (hy : X 2 y) (v : Space3) :
    newtonPhysicalMiddle d P j (trialStrongPoint (X_translate hy v)) =
      newtonPhysicalMiddle d P j (trialStrongPoint hy) := by
  unfold newtonPhysicalMiddle
  rw [physical_edge_translate c a _ _ _ _ hy v]

/-- Every physical row is spatially invariant on all order-two amplitudes. -/
theorem newton_physical_row_translate {L : ℝ} (hL : 0 < L) (i : ℕ)
    {y : Amp} (hy : X 2 y) (v : Space3) :
    newtonPhysicalRow d P hL i (trialStrongPoint (X_translate hy v)) =
      newtonPhysicalRow d P hL i (trialStrongPoint hy) := by
  by_cases hi : m ≤ i
  · simp only [newtonPhysicalRow, dite_eq_left hi]
    rw [newton_strong_free_translate hy v, newton_phase_dilation_translate _ hy v,
      newtonPhaseDilation_apply, physical_middle_translate d P]
  · simp only [newtonPhysicalRow, dite_eq_right hi]

/-- The finite Hamiltonian on a fixed set of dyads is spatially invariant. -/
theorem newton_physical_energy_translate {L : ℝ} (hL : 0 < L) (I : Finset ℕ)
    {y : Amp} (hy : X 2 y) (v : Space3) :
    newtonPhysicalEnergy d P hL I (trialStrongPoint (X_translate hy v)) =
      newtonPhysicalEnergy d P hL I (trialStrongPoint hy) := by
  unfold newtonPhysicalEnergy
  rw [newton_strong_free_translate hy v]
  exact congrArg (strongFree (trialStrongPoint hy) + ·)
    (Finset.sum_congr rfl fun i _ => newton_physical_row_translate d P hL i hy v)

end QG.Scalar.Laboratory
