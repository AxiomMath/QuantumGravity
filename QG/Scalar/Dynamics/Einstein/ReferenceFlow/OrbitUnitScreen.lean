import QG.Scalar.Fields.Newton.Cubic.HighOrbitCut
import QG.Scalar.Dynamics.Einstein.Transport.OrbitHighFlight

/-! `sp:II:dy:fit-theorem`. The quadratic coefficient and the endpoint tangent refer to the
same signed prefix of the solved arc. -/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Scattering Radiation QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (AmpCore TangentBound xNorm_nonneg)
open QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

local notation "EndJ[" c "]" =>
  Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy (Constants.hbar c) 1))
local notation "Auto" => Unitary completedHilbert completedHilbert

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

/-- The implementing screen and its generator on the entire prefix. -/
def OrbitUnitScreen (L : ℕ → ℝ) (B : ℕ → Finset ℕ) (z : ℕ → ℝ → Amp)
    (s : ℕ → ℝ) (W : ℕ → Tangent) : Prop :=
  ∃ (Q : ℕ → ℝ → EndJ[c]) (V : ℕ → Auto),
    (∀ᶠ n in atTop, ∀ q ∈ uIcc 0 (s n), HighSecond c (toAmp c (z n q))
      (fun f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) (Q n q)) ∧
    ∀ᶠ n in atTop, ∃ H : HighScreenFlow c (s n) (fun q => highFreeEnergy c + Q n q) (V n),
      W n = H.tangent

/-- Before cutting at a date, control all weighted orders. After the
cut, read the same tangent on each annular vector, and the inverse
kick at the actual exit label when the limiting mass is positive. -/
structure OrbitUnitMotion (H : Shear c) {L : ℕ → ℝ} (hl : ∀ n, 0 < L n)
    (B : ℕ → Finset ℕ) (T : ℝ) (y z : ℕ → ℝ → Amp) (u v : Amp) (t : ℝ) : Prop where
  orders : ∀ m, ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ T → xNorm m (y n s) ≤ C
  exit : ∀ {s : ℕ → ℝ} {p : ℕ → Amp} {W : ℕ → Tangent}, Tendsto s atTop (𝓝 t) →
    BroadEntry c L (fun _ => 1) p → (∀ᶠ n in atTop, p n = toAmp c (y n (s n))) →
    OrbitUnitScreen S trial L B z s W →
    (∀ᶠ n in atTop, TangentBound 2 (W n)) ∧
    (xNorm 6 u = 0 → ∀ g, Annular g →
      Tendsto (fun n => normAmp ((W n).direct g - freeFlight (s n) g)) atTop (𝓝 0)) ∧
    (0 < xNorm 6 u → OrbitAnnular H hl W u v t ∧
      Tendsto (fun n => xNorm 2 (toEnergy c (responseUndo H (L n) (p n)) - v)) atTop (𝓝 0))

end QG.Scalar.Dynamics.Einstein
