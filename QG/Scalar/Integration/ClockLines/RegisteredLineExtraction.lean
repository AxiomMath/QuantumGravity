import QG.Scalar.Integration.ClockLines.RegisteredLineMasks
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedExtract

/-! Extract the original travelling coefficient from the raw signed Fourier line. -/

noncomputable section

open ContinuousLinearMap MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH
open Canonical.MovingProduct (Cell)
open QG.Scalar.Binding.MovingCellInternal (complement split)
open QG.Scalar.Binding.MovingReleaseFibre (extension)
open QG.Scalar.Binding.OccupiedScreen (Carrier screen screen_norm_le)
open QG.Scalar.Binding.OccupiedReindex (reindex)
open QG.Scalar.Binding.OccupiedPack (pack pack_norm)
open QG.Scalar.Binding.MovingCellCoefficients (State)

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} (x : Realized c) (μ : Measure Front.Fine) [SFinite μ]
    (S : Split x.H x.H x.H) (a : Cell) (b : ℝ)

private def lineSection :
    Carrier x μ →L[ℂ] Lp (Lp x.H.E 2 (μ.prod (volume : Measure ℝ))) 2
      (volume : Measure (ℝ × Space3)) :=
  (reindex μ x.H a b).toContinuousLinearMap.comp ((screen x S a μ).comp (lineMask x μ a))

private theorem lineSection_norm_le (u : Carrier x μ) :
    ‖lineSection x μ S a b u‖ ≤ ‖lineMask x μ a u‖ := by
  change ‖reindex μ x.H a b (screen x S a μ (lineMask x μ a u))‖ ≤ _
  rw [LinearIsometry.norm_map]
  simpa only [one_mul] using
    (screen x S a μ).le_of_opNorm_le (screen_norm_le x S a μ) (lineMask x μ a u)

variable {N : ℕ}
    (read : (complement N).E →ₗᵢ[ℂ] Lp x.H.E 2 (μ.prod (volume : Measure ℝ)))

/-- Mask and screen the joint field, then reindex, read the complementary
axis by the adjoint of its extension, and pack the travelling coefficient. -/
def lineCoefficient (first : ℕ) : Carrier x μ →L[ℂ] State a c first N :=
  (pack x a first N).comp
    (((extension (split x.H N) S read).toContinuousLinearMap.adjoint.compLpL
      2 (volume : Measure (ℝ × Space3))).comp (lineSection x μ S a b))

private theorem lineCoefficient_le (first : ℕ) (u : Carrier x μ) :
    ‖lineCoefficient x μ S a b read first u‖ ≤
      ‖((extension (split x.H N) S read).toContinuousLinearMap.adjoint.compLpL
        2 (volume : Measure (ℝ × Space3))) (lineSection x μ S a b u)‖ := by
  simpa only [one_mul, lineCoefficient, comp_apply] using
    (pack x a first N).le_of_opNorm_le (pack_norm x a first N)
      (((extension (split x.H N) S read).toContinuousLinearMap.adjoint.compLpL
        2 (volume : Measure (ℝ × Space3))) (lineSection x μ S a b u))

/-- Orthogonal parity reads share the cost of one joint release mask. -/
theorem lineCoefficient_parity
    (read' : (complement N).E →ₗᵢ[ℂ] Lp x.H.E 2 (μ.prod (volume : Measure ℝ)))
    (apart : ∀ u v, ⟪read u, read' v⟫_ℂ = 0) (first : ℕ) (u : Carrier x μ) :
    ‖lineCoefficient x μ S {a with parity := false} b read first u‖ ^ 2 +
      ‖lineCoefficient x μ S {a with parity := true} b read' first u‖ ^ 2 ≤
        ‖lineMask x μ a u‖ ^ 2 := by
  apply le_trans (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (lineCoefficient_le x μ S _ b read first u) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (lineCoefficient_le x μ S _ b read' first u) 2))
  exact (QG.Scalar.Binding.OccupiedAxes.adjoint_outer_sq_le (split x.H N) S read (split x.H N) read'
    apart (lineSection x μ S a b u)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (lineSection_norm_le x μ S a b u) 2)

/-- On the installed measure and residual split this is the original extraction map. -/
theorem lineCoefficient_installed {f : Factors x} {w : Field x} {J : ℝ} {F : Barrier}
    {A : Canonical.BH.System w f J F} (I : Canonical.BH.Inputs A) (j : ℕ)
    [SFinite (I.released.placement (r j)).labelMeasure] (a : Cell) (b : ℝ)
    {N : ℕ} (read : QG.Scalar.Binding.OccupiedExtract.Read I j N) (first : ℕ) :
    lineCoefficient x (I.released.placement (r j)).labelMeasure
      (I.released.placement (r j)).residual a b read first =
        QG.Scalar.Binding.OccupiedExtract.coefficient I j read b a first := rfl

end QG.Scalar.Integration.RegisteredClockBlocks
