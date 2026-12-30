import QG.Scalar.Laboratory.Newton.Flow.NewtonDilationTruncation
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalEnergy

/-! The finite physical energy as a function of total mass and a bounded band. -/

noncomputable section

open Filter

namespace QG.Scalar.Laboratory

open ScalarModel Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet (freeSpace)
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

private abbrev E := ↥freeSpace

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)

/-- The finite energy with the free energy supplied as a separate scalar
in the first term and the mass profile of each row. -/
def newtonBandEnergy {L : ℝ} (hL : 0 < L) (I : Finset ℕ) (e : ℝ) (z : E) : ℝ :=
  e + ∑ i ∈ I, if hi : m ≤ i then
    let j := ⟨d.windows.stage (scale i), (P.onset i hi).choose⟩
    let D := newtonPhaseDilation (div_pos hL (by unfold scale; positivity : 0 < scale i))
    scale i / L * movingOrderedWaitTaylorMassProfile c a (L / scale i * e) ^ 2 *
      newtonPhysicalMiddle d P j (D z)
  else 0

/-- For a fixed finite dyad list and positive scale, one cutoff threshold
suffices for the exact energy split at every strong phase point. -/
theorem newton_energy_truncation {L : ℝ} (hL : 0 < L) (I : Finset ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ z : E,
      newtonPhysicalEnergy d P hL I z =
        newtonBandEnergy d P hL I (strongFree z) (newtonCut N z) := by
  have hRows : ∀ᶠ N : ℕ in atTop, ∀ i ∈ I, ∀ hi : m ≤ i, ∀ z : E,
      let j := ⟨d.windows.stage (scale i), (P.onset i hi).choose⟩
      let D := newtonPhaseDilation (div_pos hL (by unfold scale; positivity : 0 < scale i))
      newtonPhysicalMiddle d P j (D (newtonCut N z)) = newtonPhysicalMiddle d P j (D z) := by
    apply (eventually_all_finset I).mpr
    intro i _
    by_cases hi : m ≤ i
    · let j : {j : ℕ // P.first ≤ j} := ⟨d.windows.stage (scale i), (P.onset i hi).choose⟩
      have hr : 0 < scale i := by unfold scale; positivity
      filter_upwards [newton_dilation_truncation d P j (div_pos hL hr)] with N hN _ z
      exact hN z
    · exact Eventually.of_forall fun _ hi' => False.elim (hi hi')
  filter_upwards [hRows] with N hN z
  unfold newtonPhysicalEnergy newtonBandEnergy
  apply congrArg (strongFree z + ·)
  apply Finset.sum_congr rfl
  intro i hiI
  by_cases hi : m ≤ i
  · simp only [newtonPhysicalRow, dite_eq_left hi]
    rw [hN i hiI hi z]
  · simp only [newtonPhysicalRow, dite_eq_right hi]

end QG.Scalar.Laboratory
