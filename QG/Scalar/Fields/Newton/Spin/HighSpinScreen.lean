import QG.Scalar.Fields.Newton.Spin.HighSpinTwo
import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
import QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability
import QG.Scalar.Fields.Newton.Spin.NewtonSpinBudget
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

/-! Linear and quadratic spin sectors after dilation and restriction to the physical annulus. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open private spin_one_norm_sub from QG.Scalar.Fields.Newton.Spin.HighSpinTwo
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
open private annulus_indicator_contracts from QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability
open private dilate_add_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private theorem spin_one_add {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    newtonSpinProduct 1 (amplitude_add hf hg) = newtonSpinProduct 1 hf + newtonSpinProduct 1 hg := by
  apply Lp.ext
  filter_upwards [newtonSpinProduct_ae_eq 1 (amplitude_add hf hg), newtonSpinProduct_ae_eq 1 hf,
    newtonSpinProduct_ae_eq 1 hg, Lp.coeFn_add (newtonSpinProduct 1 hf) (newtonSpinProduct 1 hg)]
    with q hsum hfq hgq hAdd
  apply PiLp.ext
  intro k
  rw [hAdd]
  simp only [Pi.add_apply, PiLp.add_apply, hsum, hfq, hgq, Fin.prod_univ_one]

/-- Annular restriction of the dilated label preserves the one-spin addition
law and the two-spin expansion, with continuous coefficients along amplitude paths. -/
theorem high_spin_screen (c : Constants) (j : ℕ) {u : ℝ} (hu : 0 < u) :
    let X := fun (i : ℕ) (x : ValidAmp) => newtonSpinProduct i
      (newton_indicator_amp (trialPhysicalAnnulus_measurable c j 1) (dilate_valid hu x.2))
    ∃ P : ValidAmp → NewtonSpin 1 →L[ℂ] NewtonSpin 2,
      (∀ x z : ValidAmp, X 1 ⟨x.1 + z.1, amplitude_add x.2 z.2⟩ = X 1 x + X 1 z) ∧
      (∀ x z : ValidAmp, X 2 ⟨x.1 + z.1, amplitude_add x.2 z.2⟩ =
        X 2 x + X 2 z + P x (X 1 z)) ∧
      (∀ x, P x (X 1 x) = (2 : ℂ) • X 2 x) ∧
      ∀ (I : Set ℝ) (x : ℝ → ValidAmp), ContinuousOn (fun s => ampLp (x s).1) I →
        ContinuousOn (fun s => P (x s)) I ∧ ContinuousOn (fun s => X 1 (x s)) I := by
  intro X
  let V := trialPhysicalAnnulus c j 1
  let hV := trialPhysicalAnnulus_measurable c j 1
  let cut (x : ValidAmp) : ValidAmp :=
    ⟨V.indicator (dilate u x.1), newton_indicator_amp hV (dilate_valid hu x.2)⟩
  have hAdd (x z : ValidAmp) : cut ⟨x.1 + z.1, amplitude_add x.2 z.2⟩ =
      ⟨(cut x).1 + (cut z).1, amplitude_add (cut x).2 (cut z).2⟩ := by
    apply Subtype.ext
    change V.indicator (dilate u (x.1 + z.1)) = V.indicator (dilate u x.1) + V.indicator (dilate u z.1)
    rw [dilate_add_amp]
    exact Set.indicator_add V (dilate u x.1) (dilate u z.1)
  have hDiff (x z : ValidAmp) :
      ‖ampLp (cut x).1 - ampLp (cut z).1‖ ≤ ‖ampLp x.1 - ampLp z.1‖ := by
    rw [← ampLp_sub (cut x).2 (cut z).2, ← ampLp_sub x.2 z.2,
      ampLp_norm (amplitude_sub (cut x).2 (cut z).2), ampLp_norm (amplitude_sub x.2 z.2)]
    have hScale : dilate u (x.1 - z.1) = dilate u x.1 - dilate u z.1 := by
      apply eq_sub_of_add_eq
      rw [← dilate_add_amp, sub_add_cancel]
    change normAmp (V.indicator (dilate u x.1) - V.indicator (dilate u z.1)) ≤ normAmp (x.1 - z.1)
    have hRestrict : V.indicator (dilate u x.1 - dilate u z.1) =
        V.indicator (dilate u x.1) - V.indicator (dilate u z.1) :=
      Set.indicator_sub V (dilate u x.1) (dilate u z.1)
    rw [← hRestrict, ← hScale]
    exact (annulus_indicator_contracts hV (dilate_valid hu (amplitude_sub x.2 z.2))).trans_eq
      (normAmp_dilate hu _)
  obtain ⟨P, hQuad, hDiag, hPCont⟩ := high_spin_two
  refine ⟨fun x => P (cut x), ?_, ?_, fun x => hDiag (cut x), ?_⟩
  · intro x z
    change newtonSpinProduct 1 (cut ⟨x.1 + z.1, amplitude_add x.2 z.2⟩).2 =
      newtonSpinProduct 1 (cut x).2 + newtonSpinProduct 1 (cut z).2
    rw [hAdd]
    exact spin_one_add (cut x).2 (cut z).2
  · intro x z
    change newtonSpinProduct 2 (cut ⟨x.1 + z.1, amplitude_add x.2 z.2⟩).2 =
      newtonSpinProduct 2 (cut x).2 + newtonSpinProduct 2 (cut z).2 +
        P (cut x) (newtonSpinProduct 1 (cut z).2)
    rw [hAdd]
    exact hQuad (cut x) (cut z)
  · intro I x hc
    have hCut : ContinuousOn (fun s => ampLp (cut (x s)).1) I := by
      intro s hs
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      exact squeeze_zero (fun _ => norm_nonneg _) (fun q => hDiff (x q) (x s))
        (tendsto_iff_norm_sub_tendsto_zero.mp (hc s hs))
    refine ⟨hPCont I (fun s => cut (x s)) hCut, ?_⟩
    change ContinuousOn (fun s => newtonSpinProduct 1 (cut (x s)).2) I
    intro s hs
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp_rw [spin_one_norm_sub (cut (x _)) (cut (x s))]
    exact tendsto_iff_norm_sub_tendsto_zero.mp (hCut s hs)

end QG.Scalar.Fields
