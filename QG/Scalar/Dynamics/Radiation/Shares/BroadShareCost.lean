import QG.Scalar.Dynamics.Radiation.Shares.BroadShareStage
import QG.Scalar.Dynamics.Einstein.Opening.OpeningArc

/-! Weighted coefficient price after insertion of the logarithmic profile. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

def broadShareCost (W : Windows) (δ a : ℝ) (L b : ℕ → ℝ) (n : ℕ) : ℝ :=
  1 + broadShare W δ a (L n) (b n) * (broadShareStage W (L n))^(1/128:ℝ)

theorem broad_share_cost (W : Windows) (δ a : ℝ) (L b : ℕ → ℝ) (n : ℕ) :
    1 ≤ broadShareCost W δ a L b n :=
  le_add_of_nonneg_right (mul_nonneg (broad_share_unit W δ a (L n) (b n)).1
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Relative to the quadratic scale, in each fixed smooth label norm. -/
structure BroadSmall (b : ℕ → ℝ) (x : ℕ → Amp) : Prop where
  valid : ∀ n, Amplitude (x n)
  weighted : ∀ n m, Amplitude (weightAmp (labelWeight m) (x n))
  small : ∀ m, ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
    normAmp (weightAmp (labelWeight m) (x n)) ≤ ε * (b n)^2

end QG.Scalar.Dynamics.Radiation
