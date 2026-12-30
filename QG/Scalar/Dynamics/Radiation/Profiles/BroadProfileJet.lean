import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadPowers
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicSandwich

/-! The two nonconstant coefficients of the ordered pair. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {H : Hilbert} {E : Spectrum H}

local notation "EndE" => Module.End ℂ (movingEnergyCore E)

def broadProfileFirst (χ ψ : ℝ → ℝ) (a b : ℝ) (R S : EndE) : EndE :=
  newtonProfileConstantCoefficient E χ a * newtonProfileLinearCoefficient ψ b S +
    newtonProfileLinearCoefficient χ a R * newtonProfileConstantCoefficient E ψ b

def broadProfileSecond (χ ψ : ℝ → ℝ) (a b : ℝ) (A R B S : EndE) : EndE :=
  newtonProfileConstantCoefficient E χ a * newtonProfileQuadraticCoefficient ψ b B S +
    newtonProfileLinearCoefficient χ a R * newtonProfileLinearCoefficient ψ b S +
    newtonProfileQuadraticCoefficient χ a A R * newtonProfileConstantCoefficient E ψ b

theorem broad_profile_jet (χ ψ : ℝ → ℝ) (a b ε : ℝ) (A R B S : EndE) :
    newtonProfilePairJet χ ψ a b ε A R B S =
      ((χ a*ψ b:ℝ):ℂ) • (1 : EndE) + (ε:ℂ) • broadProfileFirst χ ψ a b R S +
        (ε:ℂ)^2 • broadProfileSecond χ ψ a b A R B S := by
  simp only [newtonProfilePairJet,broadProfileFirst,broadProfileSecond,
    newtonProfileConstantCoefficient,smul_mul_smul_comm,one_mul,Complex.ofReal_mul]

end QG.Scalar.Dynamics.Radiation
