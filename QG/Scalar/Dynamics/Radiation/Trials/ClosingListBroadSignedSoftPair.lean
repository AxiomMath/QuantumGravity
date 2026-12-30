import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadSignedSoft
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel
import QG.Scalar.Fields.Operators.MomentumFlights
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut
import QG.Scalar.Fields.Operators.Continuity
import QG.Scalar.Fields.Operators.MarkedMovingDisplacement
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor

/-! The signed row derivative has zero real pairing on the soft band. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay Canonical.CellFrame
  QG.Scalar.Laboratory
open Canonical.CellRegion (scale)
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private weightAmp_indicator from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private trialLength_pos from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor

set_option autoImplicit false

/-- An imaginary perturbation supported below every incoming cutoff gives an even
signed sum. Its derivative at zero forces the real pairing on that set to vanish. -/
theorem broad_signed_soft_pair {c : Constants} {x : Realized c} {M : UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)
    {L : ℝ} {B : Finset ℕ} {f D : Amp} (hL : 0 < L)
    (hband : ∀ i ∈ B, let j := d.windows.stage (scale i)
      1 ≤ ℓ j ∧ scale i / L * c.length * L^(-1/16:ℝ) < Real.exp (-(j:ℝ)^4))
    (hf : Amplitude f) (hw : ∀ p, Amplitude (weightAmp (labelWeight p) f))
    (hd : ∀ u : Amp, Amplitude u → (∀ k, Amplitude (weightAmp (labelWeight k) u)) →
      HasDerivAt (fun r : ℝ => ∑ i ∈ B, newtonSignedValue d P (f + r • u) L i)
        (-2 * (pairAmp D u).im) 0)
    (V : Set Space3) (hV : MeasurableSet V) (hsub : V ⊆ {k : Space3 | ‖k‖ < L^(-1/16:ℝ)}) :
    (pairAmp D (V.indicator f)).re = 0 := by
  let u : Amp := Complex.I • V.indicator f
  have hu : Amplitude u := amplitude_smul _ (amplitude_indicator hf hV)
  have huW (p : ℕ) : Amplitude (weightAmp (labelWeight p) u) := by
    have hWeight : weightAmp (labelWeight p) u =
        Complex.I • weightAmp (labelWeight p) (V.indicator f) := by
      funext k i
      simp only [u, weightAmp, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hWeight, weightAmp_indicator]
    exact amplitude_smul _ (amplitude_indicator (hw p) hV)
  have hLine (r : ℝ) : Amplitude (f + r • u) := amplitude_add hf (line_valid hu r)
  have hEnergy (r : ℝ) : X 2 (toEnergy c (f + r • u)) := by
    have hWeight : weightAmp (labelWeight 3) (f + r • u) =
        weightAmp (labelWeight 3) f + weightAmp (labelWeight 3) (r • u) := by
      funext k i
      simp only [weightAmp, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add]
    have hWeighted : Amplitude (weightAmp (labelWeight 3) (f + r • u)) := by
      rw [hWeight, weightAmp_real_smul]
      exact amplitude_add (hw 3) (line_valid (huW 3) r)
    exact (newton_energy_label c 2 (hLine r) hWeighted).1
  have hOutside {k : Space3} (hk : k ∉ V) (r : ℝ) : (f + r • u) k = f k := by
    simp [u, hk]
  have hMagnitude (r : ℝ) (k : Space3) (p : Component) :
      ‖(f + (-r) • u) k p‖ = ‖(f + r • u) k p‖ := by
    by_cases hk : k ∈ V
    · have hInside (s : ℝ) : (f + s • u) k p = (1 + (s : ℂ) * Complex.I) * f k p := by
        simp only [u, Pi.add_apply, Pi.smul_apply, indicator_of_mem hk, Complex.real_smul,
          smul_eq_mul, add_mul, one_mul, mul_assoc]
      rw [hInside, hInside, norm_mul, norm_mul]
      congr 1
      simp only [Complex.norm_def, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
        zero_add, add_zero, neg_mul, mul_neg, neg_neg]
    · rw [hOutside hk, hOutside hk]
  let F (r : ℝ) := ∑ i ∈ B, newtonSignedValue d P (f + r • u) L i
  have hEven : Function.Even F := by
    intro r
    dsimp only [F]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hWidth, hCut⟩ := hband i hi
    apply broad_signed_soft d P hL i hWidth (hLine (-r)) (hLine r)
      (hEnergy (-r)) (hEnergy r) (hMagnitude r)
    intro k hk
    have hOutsideCut : k ∉ V := by
      intro hMem
      have hScale : 0 ≤ scale i := by unfold scale; positivity
      have hCoeff := mul_nonneg (div_nonneg hScale hL.le) (trialLength_pos (c := c)).le
      have hBelow : ‖k‖ < L^(-1/16:ℝ) := hsub hMem
      exact (not_lt_of_ge hk) ((mul_le_mul_of_nonneg_left hBelow.le hCoeff).trans_lt hCut)
    rw [hOutside hOutsideCut, hOutside hOutsideCut]
  have hNeg : (fun r => F (-r)) = F := funext hEven
  have hZero := deriv_comp_neg F 0
  rw [hNeg, neg_zero] at hZero
  have hDeriv : deriv F 0 = -2 * (pairAmp D u).im := (hd u hu huW).deriv
  rw [hDeriv] at hZero
  simp only [u, pair_smul_right, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add] at hZero
  linarith

end QG.Scalar.Dynamics.Radiation
