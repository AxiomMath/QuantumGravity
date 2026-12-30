import QG.Scalar.Dynamics.Radiation.Trials.BroadHistory
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadTimeSteps

/-! Fitted dynamics used in the inverse-subpower case. The inputs are tested at each
regular factor, each radial wait and at the final time insertion. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c}

/-- A single path supplies both the leading and the corrected comparisons.
The endpoint comparison refers to the classical history before extracting
its second coefficient. -/
def BroadFittedPath (e : Canonical.Background x) (f : Factors x) (S : Sectors x.H)
    (A : Shear c) (d : History) (L b : ℕ → ℝ) : Prop :=
  ∃ (y : ℕ → Amp) (grad : ℕ → ℝ → Amp) (F : ℝ → Amp → ℝ),
    FittedReturn e d b y ∧
    (∀ᶠ n in atTop, F (L n) 0 = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => F (L n) (u • y n)) (2 * (pairAmp (grad n t) (y n)).re) t) ∧
    (∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      X m (grad n t - t • y n) ∧ xNorm m (grad n t - t • y n) ≤ C * |b n| ^ 4) ∧
    BroadHistory f S A L b d 0 (fun n => L n • toAmp c (y n)) ∧
    BroadTimeSteps f S L b y (fun n => grad n 1) (fun n => F (L n) (y n))

theorem BroadFittedPath.prices (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    {f : Factors x} (hx : x.θ.boundary = A.boundary S B) (ha : Assigned x f)
    (hBounds : Canonical.FactorBounds f)
    {R : ℝ} (hR : 0 < R) (hFix : ∀ v, QG.Scalar.Integration.SquareCap x R v → pulsePrefix f v = v)
    (hPart : ∀ v, boundedEnergy x 1 v → f.particle v = v)
    {e : Canonical.Background x} {d : History} {r : Amp} {L b : ℕ → ℝ}
    (hd : closing c d) (hr : Canonical.ReturnWave e d r)
    (hs : SmallSignal L b) (ht : Tendsto (countScale L b) atTop atTop)
    (hb : subpower atTop L (fun n => |b n|⁻¹) 0)
    (h : BroadFittedPath e f S A d L b) :
    ∃ y grad fit, FittedEndpoint e d L b y grad fit ∧
      FittedChargePrices w f S d L b y grad fit ∧ FittedMomentPrices w f S d L b y grad fit := by
  have hF : x.F = S.fock c.hbar := by change x.θ.boundary.fock = _; rw [hx]; rfl
  obtain ⟨y,grad,F,hEnd,hRay,hGrad,hPath,hTime⟩ := h
  obtain ⟨hBand,hGraph⟩ := hTime.prices hF hs.1
  exact ⟨y,fun n => grad n 1,F,broadHistory_fitted_prices w A S B hx ha hBounds
    hR hFix hPart hd hr hs ht hb hEnd hRay hGrad hPath hBand hGraph⟩

end QG.Scalar.Dynamics.Radiation
