import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedRow
import QG.Scalar.Fields.Newton.Readings.NewtonJetLine
import QG.Boson.Cyclic
import QG.Boson.LabelBounds
import QG.Scalar.Fields.Returns.Laws.ScalarParity

/-! The derivative determines the first variation of a signed row. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false

/-- A physical first variation need only be given in ordinary L².
Approximate the imaginary difference by label tests and transfer all
weights and the Stone graph from the displaced column. -/
theorem newton_signed_row_of_derivative {H : Hilbert} {c : Constants} {S : Sectors H}
    {T : Op H} {L M : ℝ} {f : Amp} {t : Amp → ℝ} {D : Amp}
    (h : ∃ D' : Amp, QG.Scalar.Laboratory.NewtonSignedRow c S T L M (t f) f D' ∧
      (∀ u, Amplitude (weightAmp (labelWeight u) D')) ∧
      ∀ g : Amp, Amplitude g → (∀ u, Amplitude (weightAmp (labelWeight u) g)) →
        HasDerivAt (fun r : ℝ => t (f + r • g)) (-2 * (pairAmp D' g).im) 0)
    (hd : Amplitude D)
    (d : ∀ g : Amp, Amplitude g → (∀ u, Amplitude (weightAmp (labelWeight u) g)) →
      HasDerivAt (fun r : ℝ => t (f + r • g)) (-2 * (pairAmp D g).im) 0) :
    QG.Scalar.Laboratory.NewtonSignedRow c S T L M (t f) f D ∧
      ∀ u, Amplitude (weightAmp (labelWeight u) D) := by
  obtain ⟨D', ⟨hd', _, hPrice', hExpand⟩, hw', d'⟩ := h
  let δ := D - D'
  let g : Amp := Complex.I • δ
  have hδ : Amplitude δ := amplitude_sub hd hd'
  have hg : Amplitude g := amplitude_smul Complex.I hδ
  obtain ⟨z,hz⟩ := label_approx c.quantum hg
  let p (n : ℕ) := amplitude c.hbar (z n)
  have hp (n : ℕ) : Amplitude (p n) := amplitude_valid c.quantum _
  have hDifferenceLp : ampLp δ = ampLp D - ampLp D' := ampLp_sub hd hd'
  have hTests (n : ℕ) : (pairAmp δ (p n)).im = 0 := by
    have hw (k : ℕ) := weighted_amplitude_valid k c.quantum (z n)
    have hDeriv := (d (p n) (hp n) hw).unique (d' (p n) (hp n) hw)
    rw [← ampLp_inner hδ (hp n), hDifferenceLp, inner_sub_left, ampLp_inner hd (hp n),
      ampLp_inner hd' (hp n), Complex.sub_im]
    linarith only [hDeriv]
  have hIm : (pairAmp δ g).im = 0 := by
    have hLim := pair_tendsto (fun _ => hδ) hp hδ hg tendsto_const_nhds hz
    exact tendsto_nhds_unique_of_forall (Complex.continuous_im.continuousAt.tendsto.comp hLim)
      tendsto_const_nhds hTests
  have hNormSq : normAmp δ ^ 2 = 0 := by
    change (pairAmp δ (Complex.I • δ)).im = 0 at hIm
    rwa [pair_smul_right, Complex.I_mul_im, pair_norm_sq hδ, ← Complex.ofReal_pow, Complex.ofReal_re] at hIm
  have hLp : ampLp D = ampLp D' := by
    apply sub_eq_zero.mp
    rw [← hDifferenceLp, ← norm_eq_zero, ampLp_norm hδ]
    exact sq_eq_zero_iff.mp hNormSq
  have hEq : D =ᵐ[volume] D' := by
    refine (frameRep_ampLp hd).symm.trans ?_
    rw [hLp]
    exact frameRep_ampLp hd'
  have hEqWeight (u : ℕ) : weightAmp (labelWeight u) D =ᵐ[volume] weightAmp (labelWeight u) D' :=
    hEq.mono fun q hq => congrArg (fun z => (labelWeight u q : ℂ) • z) hq
  have hw (u : ℕ) := (amplitude_congr (hEqWeight u)).mpr (hw' u)
  have hPrice : normAmp (weightAmp (labelWeight 17) D) ≤ L ^ (1/2 : ℝ) := by
    rw [← ampLp_norm (hw 17), ampLp_congr (hw 17) (hw' 17) (hEqWeight 17), ampLp_norm (hw' 17)]
    exact hPrice'
  have hDisp : (fun r : ℝ => S.displacement (r • D)) =
      (fun r : ℝ => S.displacement (r • D')) := by
    funext r
    apply S.displacement_congr (line_valid hd r) (line_valid hd' r)
    exact hEq.mono fun q hq => congrArg (fun z => r • z) hq
  refine ⟨⟨hd, hw 17, hPrice, ?_⟩, hw⟩
  dsimp only
  intro v y hv hy hNorm G hStone z hz
  exact hExpand v y hv hy hNorm G (hDisp ▸ hStone) z hz

end QG.Scalar.Fields
