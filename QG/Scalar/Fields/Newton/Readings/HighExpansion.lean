import QG.Scalar.Fields.Newton.Spin.HighBall
import QG.Scalar.Fields.Newton.Readings.HighRegularPower
import QG.Scalar.Fields.Newton.Readings.NewtonJetLine
import QG.Scalar.Dynamics.Einstein.Transport.OrbitLabels
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadHamiltonian
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphClock
import QG.Scalar.Scattering.RadialRegistration

/-! The two precisions of the displaced ordered Hamiltonian, `sp:II:dy:high-expansion` and
`sp:II:ball-control`. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable (c : Constants)
local notation "J" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "E" => (completedSectors.fock c.hbar).energy
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core

/-- The price is paid before any incident columns. On the free side
the radius can grow. Joint corrections need the unit radius only. -/
def HighOrder (I : Set ℝ) (L : ℕ → ℝ) (k : ℕ) (A : ℕ → ℝ → EndJ) : Prop :=
  ∀ m : ℕ, ∃ b : ℕ, ∀ ξ > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ I,
    ∀ (G : Spectrum completedHilbert) (R : ℝ),
      ((G = E ∧ 1 ≤ R) ∨ (G = J ∧ R = 1)) → R ≤ (L n)^(41/100:ℝ) →
      ∀ {D : ℝ}, ∀ v : Core, HighBall G b R D v.val →
        HighBall G m R ((L n)^ξ * ((L n)⁻¹ * Real.sqrt R)^k * D) (A n s v).val

/-- Norm error after applying the physical operator on the original
column, at arbitrary dates and on every cofinal subsequence. -/
def HighApprox (I : Set ℝ) (L : ℕ → ℝ) (y : ℕ → ℝ → Amp)
    (T : ℕ → Op completedHilbert) (k : ℕ) (A : ℕ → ℝ → EndJ) : Prop :=
  ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ s : ℕ → ℝ, (∀ᶠ n in atTop, s n ∈ I) →
    QG.Scalar.Dynamics.Einstein.OrbitLabels c (L ∘ φ) (fun n => y (φ n) (s n)) →
    ∀ (R D : ℕ → ℝ) (v : ℕ → Core),
      BroadInputs (base c) (L ∘ φ) R D (fun n => (v n).val) →
    ∀ ξ > (0:ℝ), ∀ᶠ n in atTop,
      let l := L (φ n)
      let V : Unitary completedHilbert completedHilbert :=
        pulseLabFrame (base c) completedSectors l (l • toAmp c (y (φ n) (s n)))
      ‖T (φ n) (V (v n).val) - V (A (φ n) (s n) (v n)).val‖ ≤
        l^ξ * (l⁻¹ * Real.sqrt (R n))^k * D n

/-- The first and second coefficients stay fixed at every accuracy.
The part after the second can depend on the precision. The growth
allowed for the forms is measured against log L before integration. -/
structure HighExpansion (I : Set ℝ) (L : ℕ → ℝ) (y : ℕ → ℝ → Amp)
    (T : ℕ → Op completedHilbert) (t : ℕ → Amp → ℝ)
    (B Q : ℕ → ℝ → EndJ) : Prop where
  op : subpower atTop L (fun n => ‖T n‖) 0
  scalar : ∃ C : ℕ → ℝ, subpower atTop (Real.log ∘ L) C 0 ∧
    ∀ᶠ n in atTop, ∀ s ∈ I, |t n (toAmp c (y n s))| ≤ C n
  continuous : ∀ᶠ n in atTop, ContinuousOn (fun s => t n (toAmp c (y n s))) I
  line : ∃ C : ℕ → ℕ → ℝ, (∀ p, subpower atTop (Real.log ∘ L) (fun n => C n p) 0) ∧
    ∀ᶠ n in atTop, ∀ s ∈ I, ∃ g : Amp,
      NewtonJetLine completedSectors (toAmp c (y n s)) (t n) g (B n s) (C n 321) ∧
      ∀ p, normAmp (weightAmp (labelWeight p) g) ≤ C n p
  regular : ∀ᶠ n in atTop, BroadRegular J I 1 (B n)
  quadratic : ∀ᶠ n in atTop, BroadHamiltonian J I (Q n)
  form : ∀ p : ℕ, 1 ≤ p → ∃ C : ℕ → ℝ, subpower atTop (Real.log ∘ L) C 0 ∧
    ∀ᶠ n in atTop, ∀ s ∈ I, ∀ G : Spectrum completedHilbert, G = J ∨ G = E →
      BroadImaginary J G p (Q n s) (C n)
  first : HighOrder c I L 1 (fun n s => (((L n)⁻¹:ℝ):ℂ) • B n s)
  second : HighOrder c I L 2 (fun n s => (((L n)⁻¹:ℝ):ℂ)^2 • Q n s)
  expansion : ∀ k : ℕ, 3 ≤ k → ∃ P : ℕ → ℝ → EndJ,
    (∀ᶠ n in atTop, ∃ b : ℕ, BroadRegular J I b (P n)) ∧
    HighOrder c I L 3 (fun n s =>
      let e : ℂ := ((L n)⁻¹:ℝ)
      P n s - ((t n (toAmp c (y n s)):ℂ) • 1 + e • B n s + e^2 • Q n s)) ∧
    HighApprox c I L y T k P

end QG.Scalar.Fields
