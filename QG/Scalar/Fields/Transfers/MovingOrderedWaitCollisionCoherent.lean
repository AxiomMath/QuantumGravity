import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionTail
import QG.Scalar.Fields.Operators.MarkedMovingDisplacement

/-! The hard collision price on an ordinary coherently moved column.
Only the hard part of the displaced label enters the estimate. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Spectral Canonical.CellRegion Canonical.RadialDelay
open private realizedSectors from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

variable {c : Constants} {M : UpperMesh} (x : Realized c)

/-- The hard-band number on the displaced column costs the same
inverse threshold power on the incident fluctuation, plus the
ordinary field and mean of the hard part of the coherent label. -/
theorem movingOrderedWait_hardCount_displacement (S : Sectors x.H) :
    ∃ C > 0, ∀ (i : ℕ) {L : ℝ}, 0 < L → ∀ (m : ℕ), m ≠ 0 →
      ∀ {f : Amp}, Amplitude f → Amplitude (weightAmp (labelWeight 1) f) →
      let w := movingOrderedWait_hardWeight (c.hbar/c.mass) (scale i)
      let g := weightAmp w f
      Amplitude g → Amplitude (weightAmp (labelWeight 1) g) →
      Amplitude (weightAmp w (weightAmp (labelWeight 1) f)) →
      ∀ {v z₁ z : x.H.E}, Graph ((S.fock c.hbar).energy.power 1) v z₁ →
      Graph ((S.fock (L*c.hbar)).energy.power m) v z →
      ∃ d, Graph (Spectrum.operator ((movingOrderedWait_hardCount (c := c) i).spectral S))
          (S.displacement f v) d ∧
        ‖d‖ ≤ ((L*c.mass*(scale i)^(-(1/3) : ℝ))⁻¹)^m * ‖z‖ +
          C * normAmp (weightAmp (labelWeight 1) g) * ‖z₁‖ +
          normAmp f * normAmp g * ‖v‖ := by
  obtain ⟨C, hC, hPrice⟩ := marked_ordinary_stone_graph_price S c.quantum
  refine ⟨C, hC, fun i {L} hL m hm {f} hf hf₁ => ?_⟩
  dsimp only
  let w := movingOrderedWait_hardWeight (c.hbar/c.mass) (scale i)
  let g := weightAmp w f
  intro hg hg₁ hwf₁ v z₁ z hz₁ hz
  let gI := Complex.I • g
  have hgI : Amplitude gI := amplitude_smul Complex.I hg
  have he : weightAmp (labelWeight 1) gI = Complex.I • weightAmp (labelWeight 1) g := by
    funext k s
    simp only [gI, weightAmp, Pi.smul_apply, smul_eq_mul]
    ring
  have hgI₁ : Amplitude (weightAmp (labelWeight 1) gI) := by
    rw [he]
    exact amplitude_smul Complex.I hg₁
  have hnorm : normAmp (weightAmp (labelWeight 1) gI) =
      normAmp (weightAmp (labelWeight 1) g) := by
    rw [← ampLp_norm hgI₁, he, ampLp_smul _ hg₁, norm_smul, Complex.norm_I, one_mul, ampLp_norm hg₁]
  obtain ⟨X, hX⟩ := ordinaryStone_exists S hgI
  obtain ⟨l, hl, hlNorm⟩ := hPrice hgI hgI₁ hX hz₁
  rw [hnorm] at hlNorm
  obtain ⟨e, heGraph, heNorm⟩ := movingOrderedWait_hardCount_graph x i S hL m hm hz
  have hd := sharpAdditiveObservable_graph_displacement c.quantum S
    (movingOrderedWait_hardWeight_measurable (c.hbar/c.mass) (scale i))
    hf hf₁ hg hwf₁ hX hz₁ heGraph hl
  have hPair : |(pairAmp f g).re| ≤ normAmp f * normAmp g := by
    rw [← ampLp_norm hf, ← ampLp_norm hg, ← ampLp_inner hf hg]
    exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  refine ⟨_, hd, ?_⟩
  rw [LinearIsometryEquiv.norm_map]
  calc
    _ ≤ ‖e‖ + ‖l‖ + |(pairAmp f g).re| * ‖v‖ := by
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (by
        rw [norm_smul, Real.norm_eq_abs]))
    _ ≤ _ := add_le_add (add_le_add heNorm hlNorm)
      (mul_le_mul_of_nonneg_right hPair (norm_nonneg _))

/-- The actual ordered collision uses the hard-count estimate on the
coherent column without commuting the hard operator past the
displacement or bounding the total count of the spectators. -/
theorem movingOrderedWait_collisionSandwich_displacement (d : Design c M)
    (F : Profiles) (a start : ℝ) :
    ∃ C > 0, ∀ (i : ℕ) {L : ℝ}, 0 < L → ∀ (m : ℕ), m ≠ 0 →
      ∀ {f : Amp}, Amplitude f → Amplitude (weightAmp (labelWeight 1) f) →
      let S := realizedSectors x
      let w := movingOrderedWait_hardWeight (c.hbar/c.mass) (scale i)
      let g := weightAmp w f
      Amplitude g → Amplitude (weightAmp (labelWeight 1) g) →
      Amplitude (weightAmp w (weightAmp (labelWeight 1) f)) →
      ∀ {v z₁ z : x.H.E}, Graph ((S.fock c.hbar).energy.power 1) v z₁ →
      Graph ((S.fock (L*c.hbar)).energy.power m) v z →
      ∀ {χ : ℝ → ℝ}, Measurable χ → ∀ {B : ℝ}, 0 ≤ B → (∀ t, |χ t| ≤ B) →
      ∀ V : Op x.H,
        ‖movingOrderedWait_collisionSandwich x d F a start i χ V (S.displacement f v)‖ ≤
          B^2 * ‖V‖ * (((L*c.mass*(scale i)^(-(1/3) : ℝ))⁻¹)^m * ‖z‖ +
            C * normAmp (weightAmp (labelWeight 1) g) * ‖z₁‖ +
            normAmp f * normAmp g * ‖v‖) := by
  obtain ⟨C, hC, hPrice⟩ := movingOrderedWait_hardCount_displacement x (realizedSectors x)
  refine ⟨C, hC, fun i {L} hL m hm {f} hf hf₁ hg hg₁ hwf₁ {v z₁ z} hz₁ hz
    {χ} hχ {B} hB hχB V => ?_⟩
  obtain ⟨w, hw, hwNorm⟩ := hPrice i hL m hm hf hf₁ hg hg₁ hwf₁ hz₁ hz
  exact (movingOrderedWait_collisionSandwich_hardCount x d F a start i hχ hB hχB V hw).trans
    (mul_le_mul_of_nonneg_left hwNorm (mul_nonneg (sq_nonneg _) (norm_nonneg _)))

end QG.Scalar.Fields
