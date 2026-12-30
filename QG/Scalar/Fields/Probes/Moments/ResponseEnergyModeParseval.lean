import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.DyadicWhiteBasis
import QG.Boson.Basis
import QG.Boson.LabelBounds

/-! One-body Parseval for commuting coherent labels and annular test modes. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson
open QG.Scalar.Laboratory (WhiteSupported whiteDyadicBand exists_dyadicWhiteBasis)
open private whiteVal from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteGraph

private theorem weightAmp_of_ae_ball {f : Amp} (hf : Amplitude f)
    {R : ℝ} (hSupp : ∀ᵐ k ∂volume, R < ‖k‖ → f k = 0)
    {w : Space3 → ℝ} (hw : Measurable w) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ k, ‖k‖ ≤ R → |w k| ≤ C) :
    Amplitude (weightAmp w f) := by
  refine ⟨fun i => ?_, ?_⟩
  · refine ((hf.1 i).const_mul (C : ℂ)).mono ?_ ?_
    · exact hw.complex_ofReal.aestronglyMeasurable.mul (hf.1 i).aestronglyMeasurable
    · filter_upwards [hSupp] with k hk
      by_cases hR : ‖k‖ ≤ R
      · change ‖(w k : ℂ) * f k i‖ ≤ ‖(C : ℂ) * f k i‖
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg hC]
        exact mul_le_mul_of_nonneg_right (hb k hR) (norm_nonneg _)
      · simp [weightAmp, hk (lt_of_not_ge hR)]
  · filter_upwards [hf.2] with k hk using screen_smul (w k : ℂ) hk

private theorem weighted_configuration_even (u : realFrameSpace) {w : Space3 → ℝ}
    (he : ∀ k, w (-k) = w k) (hw : Amplitude (weightAmp w (configuration u))) :
    ∃ v : realFrameSpace, configuration v =ᵐ[volume] weightAmp w (configuration u) := by
  have hUndo : ∀ f : Amp, undoScalar (weightAmp w f) = weightAmp w (undoScalar f) := by
    intro f
    funext k i
    by_cases hi : i = sc <;> simp [undoScalar, weightAmp, hi, mul_left_comm]
  have hRotate : rotateScalar (weightAmp w (configuration u)) = weightAmp w (frameRep u) := by
    rw [configuration, ← hUndo]
    exact rotate_undo _
  have hValid := rotate_valid hw
  rw [hRotate] at hValid
  have hReal : RealSection (weightAmp w (frameRep u)) := by
    refine ⟨hValid, ?_⟩
    filter_upwards [(frameRep_real u).2] with k hk
    funext i
    have heq := congrFun hk i
    simp only [realMate] at heq
    simp only [realMate, weightAmp, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal,
      he, heq]
  let v := realFrameOfAmp _ hReal
  refine ⟨v, ?_⟩
  have hv := undo_congr (realFrameOfAmp_rep _ hReal)
  simpa only [configuration, hUndo] using hv

private theorem pair_move_weight (w : Space3 → ℝ) (f g : Amp) :
    pairAmp (weightAmp w f) g = pairAmp f (weightAmp w g) := by
  apply integral_congr_ae
  refine ae_of_all _ fun k => Finset.sum_congr rfl fun i _ => ?_
  simp only [weightAmp, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
  ring

private theorem pair_weight_squared {h : ℝ} (hh : 0 ≤ h) (f g : Amp) :
    pairAmp (weightAmp (fun k => Real.sqrt (h * ‖k‖)) f)
      (weightAmp (fun k => Real.sqrt (h * ‖k‖)) g) =
      pairAmp f (weightAmp (fun k => h * ‖k‖) g) := by
  rw [pair_move_weight]
  congr 1
  funext k i
  simp only [weightAmp, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (mul_nonneg hh (norm_nonneg k))]

theorem weighted_white_parseval (b : WhiteBasis) {h : ℝ} (hh : 0 ≤ h)
    (u v : realFrameSpace)
    (hu : Amplitude (weightAmp (fun k => Real.sqrt (h * ‖k‖)) (configuration u)))
    (hv : Amplitude (weightAmp (fun k => Real.sqrt (h * ‖k‖)) (configuration v))) :
    let f (i : ℕ) := weightAmp (fun k => Real.sqrt (h * ‖k‖)) (configuration (b i))
    HasSum (fun i => conj (pairAmp (f i) (configuration u)) * pairAmp (f i) (configuration v))
      (pairAmp (configuration u) (weightAmp (fun k => h * ‖k‖) (configuration v))) := by
  let w (k : Space3) := Real.sqrt (h * ‖k‖)
  have hw (k : Space3) : w (-k) = w k := by simp [w]
  obtain ⟨a, ha⟩ := weighted_configuration_even u hw hu
  obtain ⟨d, hd⟩ := weighted_configuration_even v hw hv
  have he₁ (i : ℕ) : pairAmp (weightAmp w (configuration (b i))) (configuration u) =
      (⟪b i, a⟫_ℝ : ℂ) := by
    rw [pair_move_weight, ← realFrame_pair_congr EventuallyEq.rfl ha, config_pair]
  have he₂ (i : ℕ) : pairAmp (weightAmp w (configuration (b i))) (configuration v) =
      (⟪b i, d⟫_ℝ : ℂ) := by
    rw [pair_move_weight, ← realFrame_pair_congr EventuallyEq.rfl hd, config_pair]
  have he₀ : (⟪a, d⟫_ℝ : ℂ) =
      pairAmp (configuration u) (weightAmp (fun k => h * ‖k‖) (configuration v)) := by
    rw [← config_pair, realFrame_pair_congr ha hd, pair_weight_squared hh]
  rw [← he₀]
  have h := b.hasSum_inner_mul_inner a d
  apply (Complex.hasSum_ofReal.mpr h).congr_fun
  intro i
  dsimp only
  rw [he₁ i, he₂ i, Complex.conj_ofReal, ← Complex.ofReal_mul]
  rw [real_inner_comm (b i) a]

theorem exists_weighted_white_modes {h : ℝ} (hh : 0 ≤ h) :
    ∃ b : WhiteBasis, ∀ i, let f := weightAmp (fun k => Real.sqrt (h * ‖k‖)) (configuration (b i))
      Amplitude f ∧ Amplitude (weightAmp (labelWeight 1) f) := by
  obtain ⟨b, band, hb⟩ := exists_dyadicWhiteBasis
  refine ⟨b, fun i => ?_⟩
  let r : ℝ := (2 : ℝ)^(band i)
  let R : ℝ := (2 : ℝ)^(band i+1)
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hR : 0 ≤ R := (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le
  have hs : ∀ᵐ p ∂volume, ¬(r ≤ ‖p‖ ∧ ‖p‖ ≤ R) → configuration (b i) p = 0 := by
    filter_upwards [hb i] with p hp hpn
    have hz : whiteVal (b i) p = 0 := hp fun hm => hpn ⟨hm.1, hm.2.le⟩
    funext j
    simp [configuration, undoScalar, frameRep, hz]
  let f := weightAmp (fun k => Real.sqrt (h * ‖k‖)) (configuration (b i))
  have hf : Amplitude f := weightAmp_of_ae_ball (config_valid (b i))
    (hs.mono fun _ hp hk => hp fun h => hk.not_ge h.2) (by fun_prop)
    (Real.sqrt_nonneg (h * R)) (fun k hk => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk hh))
  refine ⟨hf, ?_⟩
  let C := (1+R) * (1+r^(-3/4 : ℝ))
  refine ⟨fun j => ((hf.1 j).const_mul (C : ℂ)).mono ?_ ?_, ?_⟩
  · exact (LabelBounds.measurable_labelWeight 1).complex_ofReal.aestronglyMeasurable.mul
      (hf.1 j).aestronglyMeasurable
  · filter_upwards [hs] with k hk
    by_cases h : r ≤ ‖k‖ ∧ ‖k‖ ≤ R
    · change ‖(labelWeight 1 k : ℂ) * f k j‖ ≤ ‖(C : ℂ) * f k j‖
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by simp [labelWeight]; positivity), Real.norm_of_nonneg (by
          dsimp [C]; positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simp only [labelWeight, pow_one, C]
      have hp : ‖k‖ ^ (-3/4 : ℝ) ≤ r ^ (-3/4 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hr h.1 (by norm_num)
      exact mul_le_mul (add_le_add_right h.2 1) (add_le_add_right hp 1)
        (by positivity) (by positivity)
    · simp [weightAmp, f, hk h]
  · filter_upwards [hf.2] with k hk using screen_smul (labelWeight 1 k : ℂ) hk

end QG.Scalar.Fields
