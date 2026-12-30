import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadTrialEnergy
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadTrialLine

/-! A single bank describes the signed energy locally at every date of its live path. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open Scattering.RadialRegistration (base before)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

open Canonical.CellRegion (scale)

/-- The mass collar has strict room on both sides. This gives a germ of
the full signed sum even at a boundary point of the moving 1/32 band. -/
theorem broad_trial_line {l d : ℝ} {y v : Amp} {B : Finset ℕ}
    (hl : 0 ≤ l) (hy : Amplitude y) (hv : Amplitude v)
    (hd : 0 < d) (hB : HighLive (c.mass*S.blocks.a) d B)
    (hBand : l*xNorm 0 y^2 ∈ Icc (31/32*d) (33/32*d)) :
    ∀ᶠ r : ℝ in 𝓝 0,
      broadTrialEnergy S trial l (y + r • v) = normAmp (y + r • v)^2 +
        ∑ i ∈ B, newtonSignedValue S.design trial.stages (toAmp c (y + r • v)) l i := by
  have hOpen : Icc (30/31*d) (32/31*d) ∈ 𝓝 (l * xNorm 0 (y + (0:ℝ) • v)^2) := by
    rw [zero_smul,add_zero]
    exact Icc_mem_nhds (by linarith only [hd,hBand.1]) (by linarith only [hd,hBand.2])
  filter_upwards [(continuous_trial_line l hy hv).continuousAt.eventually_mem hOpen] with r hr
  unfold broadTrialEnergy
  congr 1
  apply tsum_eq_sum
  intro i hi
  apply high_mass_miss_value S.design trial.stages l hl
  change l*xNorm 0 (y + r • v)^2 ≤ 9/16*(c.mass*S.blocks.a)*scale i ∨
    15/8*(c.mass*S.blocks.a)*scale i ≤ l*xNorm 0 (y + r • v)^2
  by_cases h : 17/32*(c.mass*S.blocks.a)*scale i < d
  · have hUpper : 31/16*(c.mass*S.blocks.a)*scale i ≤ d :=
      le_of_not_gt fun h' => hi ((hB i).mpr ⟨h,h'⟩)
    exact Or.inr (by linarith only [hr.1,hUpper])
  · have hLower : d ≤ 17/32*(c.mass*S.blocks.a)*scale i := le_of_not_gt h
    exact Or.inl (by linarith only [hr.2,hLower,hd])

end QG.Scalar.Dynamics.Radiation
