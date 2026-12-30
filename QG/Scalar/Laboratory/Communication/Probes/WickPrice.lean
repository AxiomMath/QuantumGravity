import QG.Scalar.Laboratory.Communication.Probes.SplitValues
import QG.Boson.FreeFlight

/-! The remaining estimate is in cut coordinates, before any placement.
The ordinary pair is removed from the matrix test, leaving the terms
with one and two quadratic Wick factors. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral
open Canonical.AppliedStress (timeBump centerBump)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants} {H : Hilbert} (a : Shear c) (S : Sectors H) (b : WhiteBasis)

/-- The correction is tested only on exponential vectors in the
energy graph. All labels use the same time offset and spatial cut.
The final argument of W is the third shifted energy graph value. -/
def WickEntries (R : Smoothing) (ρ : ℝ) (r : Space3) (j : Index) (W : ℕ → Op H) : Prop :=
  let E := (S.fock c.hbar).energy
  ∀ (n : ℕ) (f g : Amp), Amplitude f → Amplitude g →
    ∀ y z, Graph (E.power 3) (S.expVec f) y → Graph (E.power 3) (S.expVec g) z →
      ∃ d : ℝ × Space3 → ℂ,
        (∀ (p : ℝ × Space3)
          (U : SplitValues a S b (S.expVec (freeFlight p.1 f)))
          (V : SplitValues a S b (S.expVec (freeFlight p.1 g)))
          (O : SplitValues a S b S.vac),
          let q := labSplitAxes c 1 (labSplitBump R n p.2)
          d p = U.residual V O (Complex.exp (pairAmp f g)) (q 0) (q j)) ∧
        ⟪S.expVec f, W n z⟫_ℂ =
          ∫ p : ℝ × Space3, ((timeBump R ρ p.1 * centerBump R ρ r p.2 : ℝ) : ℂ) * d p

/-- A uniform energy estimate at each width and strong convergence
on fifth, with one logarithmic price for all large widths. -/
def WickPrice (R : Smoothing) : Prop :=
  ∃ B ≥ (0 : ℝ), ∀ ρ > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ (r : Space3) (j : Index),
    ∃ W : ℕ → Op H, WickEntries a S b R ρ r j W ∧ (∀ n, ‖W n‖ ≤ M) ∧
      ∀ v y z : H.E, Graph ((S.fock c.hbar).energy.power 3) v y →
        Graph ((S.jointEnergy c.hbar 1).power 5) v z →
        ∃ w, Tendsto (fun n => W n y) atTop (𝓝 w) ∧
          (2 ≤ ρ → ‖w‖ ≤ B * ρ^(-3:ℤ) * (1 + Real.log ρ)^B * ‖z‖)

end QG.Scalar.Measurements.Laboratory
