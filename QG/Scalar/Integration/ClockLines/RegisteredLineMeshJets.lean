import QG.Scalar.Integration.ClockLines.RegisteredLineMeshEnergy
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

/-! Derivative prices for the pullback of the installed collar to the Gaussian mesh. -/

noncomputable section

open Filter
open scoped ContDiff

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Fields
open Geometry.NativeAntiWickCoherent (MeshSpace)
open private tubeRatio_subpower_mul tubeRatio_subpower_pow
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

set_option autoImplicit false

/-- The installed collar has nonnegative subpower derivative prices through
order four after pulling back to the original Gaussian mesh. -/
theorem lineMesh_jets {s : Schedule} {J : ℝ} {a : Canonical.BH.Pair J}
    {V : RegisteredFractionInstallation a s} {F : ℕ → Amp → ℝ}
    (B : NativeCollarInstallationThrough 4 a V F) :
    let g (j : ℕ) : MeshSpace (V.stage j).modes → ℝ :=
      B.extension j ∘ lineMeshEnergy (V.stage j)
    ∃ D : ℕ → ℕ → ℝ,
      (∀ j k, 0 ≤ D j k) ∧ (∀ k, subpower atTop r (fun j => D j k) 0) ∧
      (∀ j, ContDiff ℝ 4 (g j)) ∧
      ∀ j m, m ≤ 4 → ∀ p, ‖iteratedFDeriv ℝ m (g j) p‖ ≤ D j m := by
  intro g
  let D (j k : ℕ) := |B.price j k| * ‖lineMeshEnergy (V.stage j)‖ ^ k
  refine ⟨D, ?_, ?_, fun j => (lineMeshEnergy_pullback B j).1, ?_⟩
  · intro j k
    exact mul_nonneg (abs_nonneg _) (pow_nonneg (norm_nonneg _) _)
  · intro k
    have hPrice : subpower atTop r (fun j => |B.price j k|) 0 := by
      intro ε hε
      simpa only [abs_abs] using B.slow k ε hε
    exact tubeRatio_subpower_mul hPrice
      (tubeRatio_subpower_pow (lineMeshEnergy_subpower V.stage) k)
  · intro j m hm p
    exact ((lineMeshEnergy_pullback B j).2 m hm p).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (norm_nonneg _) _))

end QG.Scalar.Integration.RegisteredClockBlocks
