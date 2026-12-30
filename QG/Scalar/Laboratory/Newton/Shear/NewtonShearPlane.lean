import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearJets
import QG.Scalar.Fields.Returns.Closing.RareReturnWickPairDilation

/-! The installed shear on the momentum plane in dilated coordinates. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields QG.Scalar.Evaporation.TerminalActualShearSymbol QG.Scalar.Evaporation.TerminalActualShearJets
open private integral_firstLeg from QG.Boson.Removal.Spin
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Dilation leaves an inverse-scale factor in the installed trilinear
form and evaluates its cutoff at the inverse-dilated plane momenta. -/
theorem newton_shear_plane {c : Constants} (A : Shear c) {L : ℝ} (hL : 0 < L)
    (u v w : realFrameSpace) :
    L * A.A (dilationFrame hL u) (dilationFrame hL v) (dilationFrame hL w) =
      (∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2)
        (fun k => (A.cut.weight (L⁻¹ • k) : ℂ) * uncutWhiteSymbol c k a)
        (frameRep u) (frameRep v) (frameRep w) p).re := by
  obtain ⟨B, _, hK, hForm, _⟩ := exists_actualShear A
  have hEval := B.eval (dilationFrame hL u) (dilationFrame hL v) (dilationFrame hL w)
  rw [hK, hForm] at hEval
  have hRep : dilate L⁻¹ (frameRep (dilationFrame hL u)) =ᵐ[volume] frameRep u := by
    have hUndo : dilate L⁻¹ (dilate L (frameRep u)) = frameRep u := by
      simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hL) (frameRep u)
    exact (dilate_congr_amp (inv_pos.mpr hL) (dilationFrame_rep hL u)).trans
      (EventuallyEq.of_eq hUndo)
  have hNonzero : ∀ᵐ p : Space3 × Space3 ∂volume, ∀ j, planeTriple p j ≠ 0 :=
    ae_all_iff.mpr fun j : Fin 3 => (plane_leg_quasiMeasurePreserving j).ae
      (Measure.ae_ne (volume : Measure Space3) 0)
  have hScale : L * L ^ (-3 / 2 : ℝ) * L⁻¹ ^ (-1 / 2 : ℝ) = 1 := by
    rw [Real.inv_rpow hL.le, ← Real.rpow_neg hL.le, mul_assoc, ← Real.rpow_add hL,
      show (-3 / 2 : ℝ) + -(-1 / 2) = -1 by norm_num, Real.rpow_neg_one, mul_inv_cancel₀ hL.ne']
  have hScaleC : (L : ℂ) * (↑(L ^ (-3 / 2 : ℝ)) : ℂ) * (↑(L⁻¹ ^ (-1 / 2 : ℝ)) : ℂ) = 1 := by
    exact_mod_cast hScale
  have hSymbol (k : Shell 3) (hk : ∀ j, k j ≠ 0) (a : Spins 3) :
      (L : ℂ) * rareReturn_dilatedShell L (fun z => actualSymbol c A.cut z a) k =
        (A.cut.weight (L⁻¹ • k) : ℂ) * uncutWhiteSymbol c k a := by
    change (L : ℂ) * ((↑(L ^ (-3 / 2 : ℝ)) : ℂ) * actualSymbol c A.cut (L⁻¹ • k) a) = _
    rw [actualSymbol_eq_cut_smul, uncutWhiteSymbol_dilation c (inv_pos.mpr hL) k hk a]
    simp only [Complex.real_smul]
    calc
      _ = ((L : ℂ) * (↑(L ^ (-3 / 2 : ℝ)) : ℂ) * (↑(L⁻¹ ^ (-1 / 2 : ℝ)) : ℂ)) *
          ((A.cut.weight (L⁻¹ • k) : ℂ) * uncutWhiteSymbol c k a) := by ring
      _ = _ := by rw [hScaleC, one_mul]
  rw [hEval, ← Complex.re_ofReal_mul, Finset.mul_sum]
  apply congrArg Complex.re
  apply Finset.sum_congr rfl
  intro a _
  rw [rareReturn_dilated_pair_symbol hL, integral_firstLeg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hNonzero, (plane_leg_quasiMeasurePreserving 0).ae hRep] with p hp hu
  change dilate L⁻¹ (frameRep (dilationFrame hL u)) p.1 = frameRep u p.1 at hu
  simp only [spinTriple, hu, ← mul_assoc, hSymbol (planeTriple p) hp a]

end QG.Scalar.Laboratory
