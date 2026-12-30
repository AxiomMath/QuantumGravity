import QG.Scalar.Fields.Newton.Readings.NewtonJetLine
import QG.Scalar.Laboratory.Newton.Shear.NewtonLabelSeparation

/-! Identifying and summing first variations of the calibration bank. -/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants}
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "EndJ" => Module.End ℂ (movingEnergyCore Jc)

/-- A weighted amplitude giving the same directional derivatives represents the
same first variation, including its weighted bound and Stone action. -/
theorem orbit_calibration_direction {f u g : Amp} {t : Amp → ℝ} {B : EndJ} {C : ℝ}
    (h : NewtonJetLine completedSectors (J := Jc) f t u B C)
    (hg : Amplitude g) (hw : ∀ p, Amplitude (weightAmp (labelWeight p) g))
    (hD : ∀ v : Amp, Amplitude v → (∀ k, Amplitude (weightAmp (labelWeight k) v)) →
      HasDerivAt (fun r : ℝ => t (f + r • v)) (-2 * (pairAmp g v).im) 0) :
    NewtonJetLine completedSectors (J := Jc) f t g B C := by
  have hEq : u =ᵐ[volume] g := by
    apply QG.Scalar.Laboratory.newton_label_separation c.quantum h.valid hg
    intro z
    have hz := amplitude_valid c.quantum z
    have hzWeighted (k : ℕ) := weighted_amplitude_valid k c.quantum z
    have hDeriv := (h.deriv (amplitude c.hbar z) hz hzWeighted).unique
      (hD (amplitude c.hbar z) hz hzWeighted)
    linarith only [hDeriv]
  refine ⟨hg, hw, ?_, ?_, hD⟩
  · have hWeight : weightAmp (labelWeight 321) u =ᵐ[volume] weightAmp (labelWeight 321) g :=
      hEq.mono fun k hk => by simp only [weightAmp, hk]
    rw [← ampLp_norm (hw 321), ← ampLp_congr (h.weighted 321) (hw 321) hWeight,
      ampLp_norm (h.weighted 321)]
    exact h.price
  · intro X hX v
    have hDisp : (fun r : ℝ => completedSectors.displacement (r • u)) =
        (fun r : ℝ => completedSectors.displacement (r • g)) := by
      funext r
      exact completedSectors.displacement_congr (line_valid h.valid r) (line_valid hg r)
        (hEq.const_smul r)
    rw [← hDisp] at hX
    exact h.stone X hX v

/-- Finite sums of first variations at a common centre admit a first variation. -/
theorem orbit_calibration_line_sum {f : Amp} (D : Finset ℕ)
    (t : ℕ → Amp → ℝ) (B : ℕ → EndJ)
    (h : ∀ d ∈ D, ∃ g C, NewtonJetLine completedSectors (J := Jc) f (t d) g (B d) C) :
    ∃ g C, NewtonJetLine completedSectors (J := Jc) f (∑ d ∈ D, t d) g (∑ d ∈ D, B d) C := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, ?_⟩
    rw [Finset.sum_empty, Finset.sum_empty]
    exact NewtonJetLine.const (J := Jc) completedSectors f 0
  | insert d D hd ih =>
    obtain ⟨g, C, hHead⟩ := h d (Finset.mem_insert_self d D)
    obtain ⟨g', C', hTail⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨g + g', C + C', ?_⟩
    simpa only [Finset.sum_insert hd] using hHead.add hTail

end QG.Scalar.Dynamics.Einstein
