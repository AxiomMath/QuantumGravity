import QG.Scalar.Fields.Newton.Readings.HighScreenFlow
import QG.Scalar.Fields.Newton.Readings.HighScreenRate
import QG.Scalar.Fields.Operators.FreeFlightDerivative
import QG.Scalar.Laboratory.Newton.Flow.NewtonFreeFlight

/-! Bounds on the screened clock and the weighted energy error in its free frame. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral
open QG.Scalar.Geometry (AmpCore x_smul xNorm_smul xNorm_add_le xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (x_sub)
open QG.Scalar.Laboratory (newtonSignedLabel newton_free_flight_xNorm)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

local notation "J[" c "]" => completedSectors.jointEnergy (Constants.hbar c) 1
local notation "EndJ[" c "]" => Module.End ℂ (movingEnergyCore J[c])
local notation "Auto" => Unitary completedHilbert completedHilbert

/-- Relative energy errors control the accumulated clock shift and the
weighted residual on the corresponding free orbit. -/
theorem HighScreenFlow.distance {c : Constants} {t : ℝ} {A : ℝ → EndJ[c]} {V : Auto}
    (h : HighScreenFlow c t A V) {ε : ℝ} (hε : 0 ≤ ε) {S : ℝ → Amp → Amp}
    (hS : ∀ s ∈ uIcc 0 t, ∀ x, SmoothEnergy x → SmoothEnergy (S s x))
    (hEq : ∀ s ∈ uIcc 0 t, ∀ x, ∀ hx : AmpCore c x,
      newtonSignedLabel c (S s x) =ᵐ[volume]
        h.rate s • newtonSignedLabel c x + h.R s ⟨toAmp c x, hx.2⟩)
    (hNear : ∀ s ∈ uIcc 0 t, ∀ x, SmoothEnergy x →
      normAmp (S s x - x) ≤ ε * normAmp x)
    (hWeighted : ∀ s ∈ uIcc 0 t, ∀ z, SmoothEnergy z →
      xNorm 1 (S s z - z) ≤ 7 * ε * xNorm 1 z) :
    |h.p t - t| ≤ ε * |t| ∧
      ∀ y, SmoothEnergy y → ∀ s ∈ uIcc 0 t,
        let z := freeFlight (h.p s) y
        xNorm 1 (S s z - h.rate s • z) ≤ 8 * ε * xNorm 1 y := by
  have hRate (s : ℝ) (hs : s ∈ uIcc 0 t) : |h.rate s - 1| ≤ ε :=
    high_screen_rate hs h.differential c (hS s hs) (hEq s hs) (hNear s hs)
  constructor
  · have hDer (s : ℝ) (hs : s ∈ uIcc 0 t) :
        HasDerivWithinAt (fun q => h.p q - q) (h.rate s - 1) (uIcc 0 t) s :=
      ((h.derivative s hs).sub (hasDerivAt_id s)).hasDerivWithinAt
    have hDist := (convex_uIcc (𝕜 := ℝ) 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
      hDer (fun s hs => by simpa only [Real.norm_eq_abs] using hRate s hs)
      left_mem_uIcc right_mem_uIcc
    simpa only [h.initial, sub_zero, Real.norm_eq_abs] using hDist
  · intro y hy s hs
    let z := freeFlight (h.p s) y
    change xNorm 1 (S s z - h.rate s • z) ≤ 8 * ε * xNorm 1 y
    have hz : SmoothEnergy z := fun m => freeFlight_X (h.p s) (hy m)
    have hSplit : S s z - h.rate s • z = (S s z - z) + (1 - h.rate s) • z := by
      rw [sub_smul, one_smul, sub_add_sub_cancel]
    have hRate' : |1 - h.rate s| ≤ ε := by
      rw [abs_sub_comm]
      exact hRate s hs
    calc
      _ ≤ xNorm 1 (S s z - z) + xNorm 1 ((1 - h.rate s) • z) := by
        rw [hSplit]
        exact xNorm_add_le (x_sub (hS s hs z hz 1) (hz 1)) (x_smul _ (hz 1))
      _ ≤ 7 * ε * xNorm 1 z + ε * xNorm 1 z := by
        rw [xNorm_smul _ (hz 1)]
        exact add_le_add (hWeighted s hs z hz)
          (mul_le_mul_of_nonneg_right hRate' (xNorm_nonneg 1 z))
      _ = 8 * ε * xNorm 1 z := by ring
      _ ≤ 8 * ε * xNorm 1 y :=
        mul_le_mul_of_nonneg_left (newton_free_flight_xNorm 1 (h.p s) y).le
          (mul_nonneg (by norm_num) hε)

end QG.Scalar.Fields
