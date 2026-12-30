import QG.Scalar.Dynamics.Radiation.Shares.BroadHigh
import QG.Scalar.Scattering.RadialRegistration

/-! High-frequency energy support under scalar shell masks. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.Boson QG.Recognition
open QG.Canonical.BodyPlacement
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 4096

/-- A scalar multiplier in the original sector waves preserves the support cap. -/
theorem BroadHighCap.mask {c : Constants} {P : Op completedHilbert} {h A : ℝ}
    {v : completedHilbert.E} (hv : BroadHighCap (base c) h A v) (M : ∀ n, Shell n → ℂ)
    (hP : ∀ n v, ∀ᵐ k ∂volume,
      completedSectors.wave n (P v) k = M n k • completedSectors.wave n v k) :
    BroadHighCap (base c) h A (P v) := by
  unfold BroadHighCap Supported at hv ⊢
  intro n
  filter_upwards [hP n v, hv n] with k hk hCap σ hσ
  apply hCap σ
  intro hzero
  apply hσ
  change completedSectors.wave n (P v) k σ = 0
  change completedSectors.wave n v k σ = 0 at hzero
  rw [hk, Pi.smul_apply, hzero, smul_zero]

end QG.Scalar.Dynamics.Radiation
