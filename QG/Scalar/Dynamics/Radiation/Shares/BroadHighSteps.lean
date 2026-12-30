import QG.Scalar.Dynamics.Radiation.Shares.BroadShareSteps

/-! The lower-clock test at the incident label of a single wait. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open Recognition hiding duration
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {N j₀ : ℕ} {W : Windows} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {δ a : ℝ} {L b : ℕ → ℝ}
    {x y : ℕ → Amp} {u : Amp} {v : ℕ → Amp} {B : Shear c}
    {X : Realized c} {f : Factors X} {S : Sectors X.H} {s : History}
    {P : (ℕ → Amp) → Prop}


/-- The comparison with the free radial clock uses the actual energy at
the cut, which can be quadratically small at a vanishing partial sum. -/
def BroadLowClock (c : Constants) (W : Windows) (L : ℕ → ℝ) (x : ℕ → Amp) : Prop :=
  Tendsto (fun n => xNorm 1 (toEnergy c (x n))^2 * (1+(W.stage ((L n)^5):ℝ))) atTop (𝓝 0)

/-- After free flight the high energy contributes a fraction of the
cubic response in the shear coordinates. The pulse here is the fixed
classical pulse with the running annular label. -/
def BroadHighWaits {Y : Realized c} (e : Canonical.Background Y) (B : Shear c) (W : Windows)
    (δ a : ℝ) (f : Factors X) (S : Sectors X.H) (L b : ℕ → ℝ)
    (P : (ℕ → Amp) → Prop) : Prop :=
  ∀ {x u v}, P x → BroadShareExpansion c W δ a L b x u v → ¬ BroadLowClock c W L x →
    ∀ T : ℝ, T ≠ 0 → ∀ (z : Label) (hz : Annular (amplitude c.hbar z)), amplitude c.hbar z = u →
    ∀ p : Amp, Canonical.ReturnWave e (closingPulse c T z hz) p →
    ∃ y q : ℕ → Amp, P y ∧ BroadEntry c L b y ∧
      BroadMotion X S L (broadFrameLabel c L x) (broadFrameLabel c L y)
        (fun n => pulseRadialWait f (L n*T)) ∧
      MiddleInput (broadShareCost W δ a L b) q ∧
      BroadSmall b (fun n => y n - freeFlight T (x n) - (b n)^2 • q n) ∧
      BroadCoefficientError c (fun n => toEnergy c (q n - (1-broadShare W δ a (L n) (b n)) •
        (p - (freeFlight T (broadFreeDrift B (L n) u) - broadFreeDrift B (L n) (freeFlight T u)))))

end QG.Scalar.Dynamics.Radiation
