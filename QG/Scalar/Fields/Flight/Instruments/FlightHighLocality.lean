import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
import QG.Scalar.Fields.Returns.Sharp.SharpReturnLocalKick
import QG.Scalar.Dynamics.Einstein.MarkedWords.ShellBound
import QG.Scalar.Dynamics.Einstein.MarkedWords.ShellStretch

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition

open QG.Scalar.Dynamics.Einstein (legLoss shellStretch shellStretch_power)
open private shear_contraction_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnShearKernel
open private shearKick_commutes_of_support shift_preserves_zeros
  from QG.Scalar.Fields.Returns.Sharp.SharpReturnLocalKick
open private shellStretch_one stretched_shell_support from QG.Scalar.Dynamics.Einstein.MarkedWords.ShellBound

set_option autoImplicit false

/-- The upper part of the dilated label is local above the lower frequency.
Both thresholds here are in the original comoving variables. -/
theorem flight_high_commutes {H : Hilbert} {c : Constants} (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ᵐ k ∂volume, ‖k‖ ≤ L^(1/16 : ℝ) → f k = 0) →
      ∀ g : Amp, Amplitude g →
      (∀ᵐ k ∂volume, k ∈ {p : Space3 | L^(1/32 : ℝ) < ‖p‖} → g k = 0) →
      ∀ v, (S.scaling L).symm
        (A.W S B (dilate L f) (S.scaling L (S.displacement g v))) =
        S.displacement g ((S.scaling L).symm (A.W S B (dilate L f) (S.scaling L v))) := by
  obtain ⟨C, _, hPower⟩ := shellStretch_power 1 (by norm_num : (0 : ℝ) < 1/64)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/64)).eventually_ge_atTop C]
    with L hL hC
  intro f hf hf₀ g hg hg₀ v
  have hL₀ := zero_lt_one.trans_le hL
  let P : Set Space3 := {q | L^(1/16 : ℝ) < ‖L • q‖}
  let V : Set Space3 := {q | L^(1/32 : ℝ) < ‖L • q‖}
  have hPV : P ⊆ V := fun _ h =>
    (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1/32 : ℝ) ≤ 1/16)).trans_lt h
  have hDilate := Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL₀.ne'
  have hfP : ∀ᵐ q ∂volume, q ∉ P → dilate L f q = 0 := by
    filter_upwards [hDilate.ae hf₀] with q hq hnot
    have hZero : f (L • q) = 0 := hq (le_of_not_gt hnot)
    funext i
    simp [dilate, hZero]
  have hgV : ∀ᵐ q ∂volume, q ∈ V → dilate L g q = 0 := by
    filter_upwards [hDilate.ae hg₀] with q hq hqV
    have hZero : g (L • q) = 0 := hq hqV
    funext i
    simp [dilate, hZero]
  have hfD := dilate_valid hL₀ hf
  have hgD := dilate_valid hL₀ hg
  have hSymP (q : Space3) : -q ∈ Pᶜ ↔ q ∈ Pᶜ := by simp [P, smul_neg]
  have hSymV (q : Space3) : -q ∈ V ↔ q ∈ V := by simp [V, smul_neg]
  have hfShift := shift_preserves_zeros hfD hSymP hfP
  have hgShift := shift_preserves_zeros hgD hSymV hgV
  have hBand (k : Shell 3) (hw : A.cut.weight k ≠ 0) (hk : k 0 ∈ P) : k 1 ∈ V := by
    let q : Shell 3 := fun j => L • k j
    let r := ‖q 0‖
    have hBack : (fun j => L⁻¹ • q j) = k := by
      funext j
      dsimp only [q]
      rw [smul_smul, inv_mul_cancel₀ hL₀.ne', one_smul]
    have hw' : A.cut.weight (fun j => L⁻¹ • q j) ≠ 0 := by rwa [hBack]
    have hrHi : L^(1/16 : ℝ) < r := hk
    have hr : 1 ≤ r := (Real.one_le_rpow hL (by norm_num)).trans hrHi.le
    have hLoss : legLoss r = 1 := by
      unfold legLoss
      apply max_eq_left
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (-1/4 : ℝ) ≤ 0)
    have hStretch : shellStretch r L ≤ L^(1/32 : ℝ) := by
      have h := hPower (zero_lt_one.trans_le hr) hL
      rw [pow_one, hLoss, mul_one] at h
      refine h.trans ?_
      calc
        _ ≤ L^(1/64 : ℝ) * L^(1/64 : ℝ) :=
          mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hL₀.le _)
        _ = _ := by rw [← Real.rpow_add hL₀]; norm_num
    have hShell : r / shellStretch r L ≤ ‖q 1‖ :=
      ((stretched_shell_support A.cut hL₀ q hw').2 1).1
    change L^(1/32 : ℝ) < ‖q 1‖
    refine lt_of_lt_of_le ?_ hShell
    apply (lt_div_iff₀ (zero_lt_one.trans_le (shellStretch_one r L))).mpr
    calc
      _ ≤ L^(1/32 : ℝ) * L^(1/32 : ℝ) :=
        mul_le_mul_of_nonneg_left hStretch (Real.rpow_nonneg hL₀.le _)
      _ = L^(1/16 : ℝ) := by rw [← Real.rpow_add hL₀]; norm_num
      _ < r := hrHi
  have hAnn (u : realFrameSpace) :
      A.A (shift (dilate L f)) (shift (dilate L g)) u = 0 :=
    shear_contraction_support A hBand _ _ u hfShift hgShift
  have hCommute := shearKick_commutes_of_support (S := S) (B := B) hfD hgD
    (hfP.mono fun _ hq h => hq (fun hP => h (hPV hP))) hgV hAnn (S.scaling L v)
  apply (S.scaling L).injective
  simpa only [(S.scaling L).apply_symm_apply, S.scaling_displacement hL₀ hg] using hCommute

end QG.Scalar.Fields
