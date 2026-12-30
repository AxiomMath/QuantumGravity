import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialRows
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadTrialHighScale

/-! A direct application of the small-ball row estimate at the common
physical solver, including orders below six. -/

noncomputable section

open Filter Set
open scoped Topology Polynomial

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open Canonical.CellRegion (scale)

open QG.Scalar.Geometry (lower_X xNorm_nonneg)

open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

/-- Form needed from the strong spatial energy argument of `sp:II:dy:fit`. A row may be
represented only locally near the centre. -/
def BroadTrialPhysicalRows : Prop :=
  ∀ m : ℕ, 6 ≤ m → ∃ D ≥ (0:ℝ), ∃ ε > (0:ℝ), ∀ᶠ i : ℕ in atTop,
    ∀ {l : ℝ}, 0 < l → 1 ≤ l/scale i →
      ∀ {y : Amp} (hy : SmoothEnergy y), xNorm m y ≤ ε →
        l/scale i*xNorm 0 y^2 ∈ Icc (c.mass*S.blocks.a/2) (2*(c.mass*S.blocks.a)) →
        BroadTrialSymbol c (hy 2) m (fun f => newtonSignedValue S.design trial.stages f l i)
          (D*xNorm m y^2)

theorem broad_trial_physical_rows (hW : TrialOnsets S.design.windows)
    (h : BroadTrialPhysicalRows S trial) : BroadTrialRows S trial := by
  intro m
  let k := max m 6
  obtain ⟨D,hD,ε,hε,rows⟩ := h k (le_max_right _ _)
  obtain ⟨i₀,hRows⟩ := eventually_atTop.1 rows
  refine ⟨k,(by dsimp [k]; omega),D,hD,min ε 1,lt_min hε zero_lt_one,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),broad_trial_high_scale hW trial.bounds.scale_pos i₀ 0]
    with l hl scaleBound y hy hSmall hSize hFloor hClock B hB i hi
  obtain ⟨hY,hUnit⟩ := le_min_iff.mp hSmall
  obtain ⟨hi₀,_,_,hs,_,hLo,hHi⟩ := scaleBound (xNorm_nonneg _ _)
    ((lower_X (Nat.zero_le _) (hy k)).2.trans hUnit) hSize hFloor hClock hB i hi
  obtain ⟨V,⟨hV,g,hg,he,hPrice⟩,agree⟩ := hRows i hi₀ hl hs hy hY ⟨hLo,hHi⟩
  exact ⟨V,⟨hV,g,hg,he,((lower_X (le_max_left m 6) (hg k)).2.trans hPrice)⟩,agree⟩

theorem broad_trial_estimate_of_physical_rows (hW : TrialOnsets S.design.windows)
    (h : BroadTrialPhysicalRows S trial) : BroadTrialEstimate S trial :=
  broad_trial_estimate_of_rows S trial hW (broad_trial_physical_rows S trial hW h)

end QG.Scalar.Dynamics.Radiation
