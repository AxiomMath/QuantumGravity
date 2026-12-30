import QG.Scalar.Fields.Newton.Readings.HighArcDerivative
import QG.Scalar.Laboratory.Newton.Shear.NewtonLabelDerivative

/-! Identifying the first Stone line and both label derivatives from the
signed Hamilton equation in the first label weight. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering
open Scattering.RadialRegistration (base before)
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Constants}
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "CoreJ" => movingEnergyCore Jc
local notation "EndJ" => Module.End ℂ CoreJ
local notation "Auto" => Unitary completedHilbert completedHilbert

/-- At one date the field variation represents the derivative of the
interaction symbol. The label solves the full equation, with the free
term and the original sign of the time parameter. -/
def HighArcAt (c : Constants) (l : ℝ) (y : ℝ → Amp) (a : Amp → ℝ) (q : ℝ) (D : Amp) : Prop :=
  Amplitude D ∧
    (∀ u : Amp, Amplitude u → (∀ k, Amplitude (weightAmp (labelWeight k) u)) →
      HasDerivAt (fun r : ℝ => a (toAmp c (y q) + r • u)) (-2 * (pairAmp D u).im) 0) ∧
    HasDerivAt (fun s => ampLp (weightAmp (labelWeight 1) (broadLabel c l y s)))
      (ampLp (weightAmp (labelWeight 1) (highVelocity c l (y q) D))) q

variable {l q : ℝ} {y : ℝ → Amp} {D : Amp} {a : Amp → ℝ} {B : Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))} {K : ℝ}

theorem HighArcAt.labels (h : HighArcAt c l y a q D)
    (hy : SmoothEnergy (y q)) (hf : ∀ s, Amplitude (toAmp c (y s)))
    (hw : ∀ s, Amplitude (weightAmp (labelWeight 1) (toAmp c (y s))))
    (hD : NewtonJetLine completedSectors (toAmp c (y q)) a D B K) :
    let g := highVelocity c l (y q) D
    HasDerivAt (fun u => ampLp (broadLabel c l y u)) (ampLp g) q ∧
      (∀ u, Amplitude (weightAmp (labelWeight 1) (broadLabel c l y u - broadLabel c l y q))) ∧
      HasDerivAt (fun u => ampLp (weightAmp (labelWeight 1) (broadLabel c l y u - broadLabel c l y q)))
        (ampLp (weightAmp (labelWeight 1) g)) q := by
  intro g
  obtain ⟨hg₀,hgW⟩ := high_free_line c hy (hf q)
  have hg : Amplitude g := line_valid (amplitude_add hg₀ h.1) _
  have hwg : Amplitude (weightAmp (labelWeight 1) g) := by
    dsimp only [g,highVelocity]
    rw [weightAmp_real_smul,weighted_amp_add]
    exact line_valid (amplitude_add (hgW 1) (hD.weighted 1)) _
  have hU (u : ℝ) : Amplitude (weightAmp (labelWeight 1) (broadLabel c l y u)) := by
    rw [broadLabel,weightAmp_real_smul]
    exact line_valid (hw u) l
  refine ⟨(QG.Scalar.Laboratory.newton_label_derivative c (L := l) hf hw hg hwg h.2.2).1,?_,?_⟩
  · intro u
    rw [weightAmp_sub]
    exact amplitude_sub (hU u) (hU q)
  · have e := h.2.2.sub_const (ampLp (weightAmp (labelWeight 1) (broadLabel c l y q)))
    refine e.congr_of_eventuallyEq (.of_forall fun u => ?_)
    dsimp only
    rw [weightAmp_sub,ampLp_sub (hU u) (hU q)]

/-- Fix the physical velocity once for every date and use it for
the same first coefficient as in the expansion at every order. -/
theorem HighExpansion.arc_line {I : Set ℝ} {L : ℕ → ℝ} {y : ℕ → ℝ → Amp}
    {T : ℕ → Op completedHilbert} {a : ℕ → Amp → ℝ} {B Q : ℕ → ℝ → EndJ}
    (h : HighExpansion c I L y T a B Q)
    {D : ℕ → ℝ → Amp} (hd : ∀ᶠ n in atTop, ∀ q ∈ I, HighArcAt c (L n) (y n) (a n) q (D n q)) :
    ∀ᶠ n in atTop, ∀ q ∈ I, ∃ K : ℝ,
      NewtonJetLine completedSectors (toAmp c (y n q)) (a n) (D n q) (B n q) K := by
  obtain ⟨_,_,hLine⟩ := h.line
  filter_upwards [hd,hLine] with n hn ht q hq
  obtain ⟨_,hg,_⟩ := ht q hq
  exact ⟨_,hg.representative (hn q hq).1 (hn q hq).2.1⟩

end QG.Scalar.Fields
