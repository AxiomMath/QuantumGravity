import QG.Scalar.Scattering.Products.MarkLine
import QG.Scalar.Scattering.Products.MarkSingle
import QG.Scalar.Scattering.Products.PoleAnnularEstimate

/-! Uniform and annular estimates for the complexified cut vacuum derivative. -/

noncomputable section

open Filter

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

variable {c : Constants} {x : Realized c}

theorem cutMark_small (p : Packets x) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (j : MarkKind) {g : Amp} (hg : Amplitude g) :
    ‖cutMark (lateShear c) S B j g - p.single g‖ ≤ (1/16 : ℝ) * normAmp g := by
  have h := markComplex_sub_le (cutLine (lateShear c) S B) p.single
    (C := 1/32) (fun f hf => cut_derivative_small p S B hF f hf _
      (cutLine_spec (lateShear c) S B hf).1) (by norm_num) j hg
  simpa only [cutMark, markComplex_single p j hg, show (2 : ℝ) * (1/32) = 1/16 by norm_num] using h

theorem cutMark_norm (p : Packets x) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (j : MarkKind) {g : Amp} (hg : Amplitude g) :
    ‖cutMark (lateShear c) S B j g‖ ≤ (17/16 : ℝ) * normAmp g := by
  calc
    _ = ‖(cutMark (lateShear c) S B j g - p.single g) + p.single g‖ := by rw [sub_add_cancel]
    _ ≤ ‖cutMark (lateShear c) S B j g - p.single g‖ + ‖p.single g‖ := norm_add_le _ _
    _ ≤ (1/16 : ℝ) * normAmp g + normAmp g := by
      rw [single_norm p hg]
      exact add_le_add (cutMark_small p S B hF j hg) le_rfl
    _ = _ := by ring

theorem cutMark_annular (p : Packets x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (a b : ℝ) (ha : 0 < a) (hb : a < b)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ (j : MarkKind) (g : Amp), Amplitude g → inBand (a / L) (b / L) g →
      ‖cutMark A S B j g - p.single g‖ ≤ L ^ (-1 + ε) * normAmp g := by
  have hε₂ : 0 < ε / 2 := half_pos hε
  filter_upwards [cut_derivative_annular p A S B hF a b ha hb (ε / 2) hε₂,
    eventually_gt_atTop (0 : ℝ), (tendsto_rpow_atTop hε₂).eventually_ge_atTop 2] with
    L hD hL hpow j g hg hband
  have h := markComplex_sub_le_inBand (cutLine A S B) p.single
    (C := L ^ (-1 + ε / 2)) (fun f hf hfband => hD f hf hfband _ (cutLine_spec A S B hf).1)
    (Real.rpow_nonneg hL.le _) j hg hband
  rw [markComplex_single p j hg] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  calc
    2 * L ^ (-1 + ε / 2) = L ^ (-1 + ε / 2) * 2 := mul_comm _ _
    _ ≤ L ^ (-1 + ε / 2) * L ^ (ε / 2) :=
      mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hL.le _)
    _ = L ^ (-1 + ε) := by
      rw [← Real.rpow_add hL]
      congr 1
      ring

end QG.Scalar.Scattering
