import QG.Scalar.Laboratory.Resets.PathResetDyadicSynthesis
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhitePhysicalGraph
import QG.Scalar.Laboratory.Resets.CylinderRemoval
import QG.Boson.Removal.Linear

/-! The dyadic coefficient norm controls synthesis in the physical
one-particle momentum and spin measure. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel Boson Boson.Removal Recognition
open private whiteWeighted_amplitude undo_weightAmp from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhitePhysicalGraph
open private assemble_mode from QG.Scalar.Laboratory.Resets.CylinderRemoval
open private one_mode_norm_sq from QG.Boson.Removal.Linear

private theorem weightedConfigMode_norm {w : Space3 → ℝ} (u : whiteWeightedDomain w) :
    let f := modeProd (d := 1) (weightAmp w (configuration u.val))
    MemLp f 2 (dm 1) ∧ (∫ p, ‖f p‖ ^ 2 ∂dm 1) = ‖whiteWeightedMap w u‖ ^ 2 := by
  intro f
  have hFrame := whiteWeighted_amplitude u.property
  have hConfig := undo_valid hFrame
  rw [undo_weightAmp] at hConfig
  change Amplitude (weightAmp w (configuration u.val)) at hConfig
  have hRep : ampLp (weightAmp w (frameRep u.val)) = whiteWeightedMap w u := by
    apply frameRep_ext
    refine (frameRep_ampLp hFrame).trans ?_
    filter_upwards [whiteWeightedMap_ae w u] with p hp
    exact (congrArg WithLp.ofLp hp).symm
  refine ⟨modeProd_memLp hConfig, ?_⟩
  change (∫ p : Modes 1, ‖modeProd (weightAmp w (configuration u.val)) p‖ ^ 2 ∂dm 1) = _
  have hNorm : normAmp (weightAmp w (configuration u.val)) =
      normAmp (weightAmp w (frameRep u.val)) := by
    simp only [configuration, ← undo_weightAmp, normAmp, undo_pair]
  rw [one_mode_norm_sq hConfig, hNorm, ← ampLp_norm hFrame, hRep]

set_option maxHeartbeats 1200000 in
/-- Uniform complex synthesis of each finite prefix, with the physical
one-body energy weight and the original dyadic index weights. -/
theorem pathReset_movedDyadicModeSynthesis (b₀ : WhiteBasis) (band : ℕ → ℤ)
    (hs : ∀ i, WhiteSupported (whiteDyadicBand (band i)) (b₀ i))
    (U : realFrameSpace ≃ₗᵢ[ℝ] realFrameSpace) (K : Submodule ℝ realFrameSpace)
    [FiniteDimensional ℝ K] (hU : ∀ x, U x - x ∈ K)
    (hK : ∀ j : ℕ, K ≤ whiteWeightedDomain (fun p => (1 + ‖p‖) ^ j))
    {hbar : ℝ} (hh : 0 ≤ hbar) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (z : Fin n → ℂ),
      (∫⁻ p : Modes 1, ENNReal.ofReal (((1 + hbar * ‖p.1 0‖) ^ d) ^ 2) *
        ENNReal.ofReal (‖∑ i : Fin n, modeProd (configuration (whiteBasisMove b₀ U i.val)) p * z i‖ ^ 2)
          ∂dm 1) ≤
        ENNReal.ofReal C * ∑ i : Fin n, ENNReal.ofReal (((oneDateDyadicAdditiveWeight band i) ^ d) ^ 2) *
          ENNReal.ofReal (‖z i‖ ^ 2) := by
  let b := whiteBasisMove b₀ U
  let w (p : Space3) := (1 + hbar * ‖p‖) ^ d
  let v (p : Space3) := (1 + ‖p‖) ^ d
  let A : ℝ := (max 1 hbar) ^ d
  let B (i : ℕ) := (oneDateDyadicAdditiveWeight band i) ^ d
  obtain ⟨D, hD, hSynth⟩ := pathReset_movedDyadicSynthesis b₀ band hs U K hU d (hK d)
  have hA : 0 ≤ A := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  have hw (p : Space3) : 0 ≤ w p := by dsimp only [w]; positivity
  have hcmp (p : Space3) (_ : p ∈ (univ : Set Space3)) : |w p| ≤ A * |v p| := by
    rw [abs_of_nonneg (hw p), abs_of_nonneg (show 0 ≤ v p by dsimp only [v]; positivity)]
    dsimp only [w, v, A]
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity) _ d
    rw [mul_add, mul_one]
    exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  let C := A ^ 2 * D
  have hReal {n : ℕ} (a : Fin n → ℝ) :
      ∃ hu : Boson.assemble b a ∈ whiteWeightedDomain w,
        ‖whiteWeightedMap w ⟨Boson.assemble b a, hu⟩‖ ^ 2 ≤ C * ∑ i : Fin n, (B i.val * a i) ^ 2 := by
    obtain ⟨hu, hbound⟩ := hSynth n a
    have hwm : Measurable w := by dsimp only [w]; fun_prop
    obtain ⟨hwu, hnorm⟩ := whiteWeighted_of_support hwm hA hcmp ⟨Boson.assemble b a, hu⟩
      (ae_of_all _ fun p hp => (hp (mem_univ p)).elim)
    refine ⟨hwu, (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_⟩
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hbound (sq_nonneg A)
  refine ⟨2 * C, mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg A) hD), fun n z => ?_⟩
  let a (i : Fin n) := (z i).re
  let c (i : Fin n) := (z i).im
  obtain ⟨ha, hsa⟩ := hReal a
  obtain ⟨hc, hsc⟩ := hReal c
  let X := modeProd (d := 1) (weightAmp w (configuration (Boson.assemble b a)))
  let Y := modeProd (d := 1) (weightAmp w (configuration (Boson.assemble b c)))
  obtain ⟨hX, hXsq⟩ := weightedConfigMode_norm ⟨Boson.assemble b a, ha⟩
  obtain ⟨hY, hYsq⟩ := weightedConfigMode_norm ⟨Boson.assemble b c, hc⟩
  let G (p : Modes 1) := X p + Y p * Complex.I
  have hG : MemLp G 2 (dm 1) := hX.add (hY.mul_const Complex.I)
  have hGae : G =ᵐ[dm 1] fun p =>
      (w (p.1 0) : ℂ) * ∑ i : Fin n, modeProd (configuration (b i.val)) p * z i := by
    filter_upwards [assemble_mode b a, assemble_mode b c] with p hp hq
    have hX' : X p = (w (p.1 0) : ℂ) * ∑ i : Fin n, (a i : ℂ) * modeProd (configuration (b i.val)) p := by
      rw [← hp]
      simp only [X, modeProd, Fin.prod_univ_one, weightAmp, Pi.smul_apply, smul_eq_mul]
    have hY' : Y p = (w (p.1 0) : ℂ) * ∑ i : Fin n, (c i : ℂ) * modeProd (configuration (b i.val)) p := by
      rw [← hq]
      simp only [Y, modeProd, Fin.prod_univ_one, weightAmp, Pi.smul_apply, smul_eq_mul]
    dsimp only [G]
    rw [hX', hY', mul_assoc, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = modeProd (configuration (b i.val)) p * ((z i).re + (z i).im * Complex.I) := by
        dsimp only [a, c]
        ring
      _ = _ := by rw [Complex.re_add_im]
  have hIntegral : (∫ p, ‖G p‖ ^ 2 ∂dm 1) ≤ (2 * C) * ∑ i : Fin n, B i.val ^ 2 * ‖z i‖ ^ 2 := by
    calc
      _ ≤ ∫ p, 2 * (‖X p‖ ^ 2 + ‖Y p‖ ^ 2) ∂dm 1 := by
        apply integral_mono (sqInt hG) (((sqInt hX).add (sqInt hY)).const_mul 2)
        intro p
        change ‖G p‖ ^ 2 ≤ 2 * (‖X p‖ ^ 2 + ‖Y p‖ ^ 2)
        have ht : ‖G p‖ ≤ ‖X p‖ + ‖Y p‖ := by
          simpa only [G, norm_mul, Complex.norm_I, mul_one] using norm_add_le (X p) (Y p * Complex.I)
        exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans (by nlinarith [sq_nonneg (‖X p‖ - ‖Y p‖)])
      _ = 2 * (‖whiteWeightedMap w ⟨Boson.assemble b a, ha⟩‖ ^ 2 +
          ‖whiteWeightedMap w ⟨Boson.assemble b c, hc⟩‖ ^ 2) := by
        rw [integral_const_mul, integral_add (sqInt hX) (sqInt hY), hXsq, hYsq]
      _ ≤ 2 * (C * (∑ i : Fin n, (B i.val * a i) ^ 2) + C * ∑ i : Fin n, (B i.val * c i) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hsa hsc) (by norm_num)
      _ = _ := by
        rw [← mul_add, ← mul_assoc 2 C, ← Finset.sum_add_distrib]
        apply congrArg (fun r : ℝ => (2 * C) * r)
        apply Finset.sum_congr rfl
        intro i _
        rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, mul_pow, mul_add]
        dsimp only [a, c]
        ring
  calc
    _ = ∫⁻ p, ENNReal.ofReal (‖G p‖ ^ 2) ∂dm 1 := by
      apply lintegral_congr_ae
      filter_upwards [hGae] with p hp
      rw [hp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw _), mul_pow,
        ENNReal.ofReal_mul (sq_nonneg _)]
    _ = ENNReal.ofReal (∫ p, ‖G p‖ ^ 2 ∂dm 1) :=
      (ofReal_integral_eq_lintegral_ofReal (sqInt hG) (ae_of_all _ fun p => sq_nonneg ‖G p‖)).symm
    _ ≤ ENNReal.ofReal ((2 * C) * ∑ i : Fin n, B i.val ^ 2 * ‖z i‖ ^ 2) := ENNReal.ofReal_le_ofReal hIntegral
    _ = _ := by
      rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg A) hD)),
        ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (sq_nonneg (B i.val)) (sq_nonneg ‖z i‖))]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [ENNReal.ofReal_mul (sq_nonneg (B i.val))]

end QG.Scalar.Laboratory
