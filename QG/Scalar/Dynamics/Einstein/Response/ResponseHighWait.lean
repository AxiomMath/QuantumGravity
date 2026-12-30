import QG.Scalar.Dynamics.Einstein.Response.ResponsePrimitiveLimit
import QG.Scalar.Dynamics.Einstein.Response.ResponseAdvance
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadActiveWait

/-! `sp:II:dy:gradient-share`. The upper wait is priced after subtracting the free motion.
Its leading source uses the second derivative of the canonical gradient on the free ray. -/

noncomputable section

open Filter
open scoped Interval Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Dynamics.Radiation QG.Scalar.Dynamics.Einstein
open Canonical.BH.RegularFlow
open Canonical.RadialDelay (Windows)

set_option autoImplicit false

variable {c : Constants} {X Y : Realized c}

def responseFlightSource (e : Canonical.Background X) (u : Amp) (T : ℝ) : Phase :=
  (2 : ℝ)⁻¹ • ∫ s in 0..T, flightSpeed (T-s)
    (iteratedDeriv 2 (fun b : ℝ =>
      coordinates 2 (e.grad (b • freeFlight s (toEnergy c u)))) 0)

def responseDriftPart (c : Constants) (l : ℝ) (u : Amp) (T : ℝ) : Phase :=
  let D := broadFreeDrift (lateShear c) l
  coordinates 0 (toEnergy c (freeFlight T (D u) - D (freeFlight T u)))

def ResponseHighWait (e : Canonical.Background X) (W : Windows) (δ a : ℝ)
    (f : Factors Y) (S : Sectors Y.H) (L b : ℕ → ℝ) (P : (ℕ → Amp) → Prop)
    (x : ℕ → Amp) (u : Amp) (T : ℝ) : Prop :=
  ∃ y : ℕ → Amp, P y ∧ OpeningIntervals c L y ∧
    BroadTransfer Y S L (broadFrameLabel c L x) (broadFrameLabel c L y)
      (fun n => pulseRadialWait f (L n*T)) ∧
    MiddleInput (fun n => broadShareCost W δ a L b n * (b n)^2)
      (fun n => y n - freeFlight T (x n)) ∧
    Tendsto (fun n =>
      coordinates 0 (toEnergy c (((b n)^2)⁻¹ • (y n - freeFlight T (x n)))) -
        (1 - broadShare W δ a (L n) (b n)) •
          (responseFlightSource e u T - responseDriftPart c (L n) u T)) atTop (𝓝 0)

end QG.Scalar.Fields
