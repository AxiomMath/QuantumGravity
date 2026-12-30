import QG.Approximation.Symbols.MetricTests
import QG.Boson.AmpSpace
import QG.Boson.LabelBounds

/-! Interpolation of the weighted laboratory amplitude in the retained opening flow. -/

noncomputable section

open Set MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson

set_option autoImplicit false

private theorem broad_weight_interpolation {f : Amp}
    (h₂ : Amplitude (weightAmp (labelWeight 2) f))
    (h₄ : Amplitude (weightAmp (labelWeight 4) f))
    (h₆ : Amplitude (weightAmp (labelWeight 6) f)) :
    normAmp (weightAmp (labelWeight 4) f) ^ 2 ≤
      normAmp (weightAmp (labelWeight 2) f) * normAmp (weightAmp (labelWeight 6) f) := by
  have hPair : pairAmp (weightAmp (labelWeight 4) f) (weightAmp (labelWeight 4) f) =
      pairAmp (weightAmp (labelWeight 2) f) (weightAmp (labelWeight 6) f) := by
    unfold pairAmp
    apply integral_congr_ae
    filter_upwards with k
    apply Finset.sum_congr rfl
    intro a _
    have hWeight : (labelWeight 4 k : ℂ) * (labelWeight 4 k : ℂ) =
        (labelWeight 2 k : ℂ) * (labelWeight 6 k : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      unfold labelWeight
      ring
    simp only [weightAmp, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
    calc
      _ = ((labelWeight 4 k : ℂ) * (labelWeight 4 k : ℂ)) * (conj (f k a) * f k a) := by
        ring
      _ = _ := by rw [hWeight]; ring
  calc
    _ = ‖pairAmp (weightAmp (labelWeight 4) f) (weightAmp (labelWeight 4) f)‖ := by
      rw [pair_norm_sq h₄, ← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    _ ≤ _ := hPair ▸ pair_bound h₂ h₆

/-- An order-six bound upgrades total boundedness from order two to order four. -/
theorem broad_compact_boost {C : Set RealFrameAmbient} (hC : TotallyBounded C) (D : ℝ) :
    TotallyBounded {u : RealFrameAmbient | ∃ f : Amp, Amplitude f ∧
      (∀ m, Amplitude (weightAmp (labelWeight m) f)) ∧
      ampLp (weightAmp (labelWeight 2) f) ∈ C ∧
      normAmp (weightAmp (labelWeight 6) f) ≤ D ∧
      ampLp (weightAmp (labelWeight 4) f) = u} := by
  let W (m : ℕ) (f : Amp) := weightAmp (labelWeight m) f
  let F (m : ℕ) (f : Amp) := ampLp (W m f)
  let S : Set Amp := {f | Amplitude f ∧ (∀ m, Amplitude (W m f)) ∧
    F 2 f ∈ C ∧ normAmp (W 6 f) ≤ D}
  suffices hImage : TotallyBounded (F 4 '' S) from hImage.subset <| by
    rintro _ ⟨f, hf, hw, hMem, hBound, rfl⟩
    exact ⟨f, ⟨hf, hw, hMem, hBound⟩, rfl⟩
  have hInput : TotallyBounded (F 2 '' S) := hC.subset <| by
    rintro _ ⟨f, hf, rfl⟩
    exact hf.2.2.1
  have hDist (m : ℕ) {f g : Amp} (hf : Amplitude (W m f)) (hg : Amplitude (W m g)) :
      dist (F m f) (F m g) = normAmp (W m (f - g)) := by
    dsimp only [F, W] at *
    rw [dist_eq_norm, ← ampLp_sub hf hg, ampLp_norm (amplitude_sub hf hg), weightAmp_sub]
  apply Approximation.tb_factor hInput
  intro ε hε
  let K := 2 * max D 0 + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨ε ^ 2 / K, div_pos (by positivity) hK, ?_⟩
  intro f hf g hg hNear
  have hValid (m : ℕ) : Amplitude (W m (f - g)) := by
    dsimp only [W]
    rw [weightAmp_sub]
    exact amplitude_sub (hf.2.1 m) (hg.2.1 m)
  have hHigh : normAmp (W 6 (f - g)) ≤ K := calc
    _ = dist (F 6 f) (F 6 g) := (hDist 6 (hf.2.1 6) (hg.2.1 6)).symm
    _ ≤ normAmp (W 6 f) + normAmp (W 6 g) := by
      rw [dist_eq_norm, ← ampLp_norm (hf.2.1 6), ← ampLp_norm (hg.2.1 6)]
      exact norm_sub_le _ _
    _ ≤ K := by
      have hD := le_max_left D (0 : ℝ)
      have hfD := hf.2.2.2
      have hgD := hg.2.2.2
      dsimp only [K]
      linarith
  have hSq : dist (F 4 f) (F 4 g) ^ 2 ≤ ε ^ 2 := calc
    _ = normAmp (W 4 (f - g)) ^ 2 := by rw [hDist 4 (hf.2.1 4) (hg.2.1 4)]
    _ ≤ normAmp (W 2 (f - g)) * normAmp (W 6 (f - g)) :=
      broad_weight_interpolation (hValid 2) (hValid 4) (hValid 6)
    _ ≤ (ε ^ 2 / K) * K := by
      rw [← hDist 2 (hf.2.1 2) (hg.2.1 2)]
      exact mul_le_mul hNear hHigh (Real.sqrt_nonneg _) (by positivity)
    _ = ε ^ 2 := div_mul_cancel₀ _ hK.ne'
  exact le_of_pow_le_pow_left₀ (by omega) hε.le hSq

end QG.Scalar.Dynamics.Radiation
