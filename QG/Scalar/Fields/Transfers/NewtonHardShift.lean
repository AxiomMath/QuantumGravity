import QG.Scalar.Fields.Transfers.NewtonHardGraph
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionCoherent

/-! Coherent displacement of the additive hard-weight graph. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false

/-- The displaced hard-weight graph is controlled by the incident graph,
the ordinary field of the weighted label, and its coherent mean. -/
theorem newton_hard_shift {H : Hilbert} {h : ℝ} (S : Sectors H) (hh : 0 < h) :
    ∃ C > (0 : ℝ), ∀ {w : Space3 → ℝ} (hw : Measurable w) {q : ℝ}, 0 ≤ q →
      (∀ k, 0 ≤ w k ∧ w k ≤ q * (h * ‖k‖)^16) →
      ∀ {f : Amp}, Amplitude f → Amplitude (weightAmp (labelWeight 1) f) →
      let g := weightAmp w f
      Amplitude g → Amplitude (weightAmp (labelWeight 1) g) →
      Amplitude (weightAmp w (weightAmp (labelWeight 1) f)) →
      ∀ {v z : H.E}, Graph ((S.fock h).energy.power 16) v z →
        ∃ y, Graph (Spectrum.operator ((sharpAdditiveObservable w hw).spectral S))
            (S.displacement f v) y ∧
          ‖y‖ ≤ (q + C * normAmp (weightAmp (labelWeight 1) g) + normAmp f * normAmp g) * ‖z‖ := by
  obtain ⟨C, hC, hPrice⟩ := marked_ordinary_stone_graph_price S hh
  refine ⟨C, hC, ?_⟩
  intro w hw q hq hW f hf hf₁ g hg hg₁ hwf₁ v z hz
  have hEnergy := (S.energyScale hh).nonnegative
  obtain ⟨z₁, hz₁, hz₁Norm⟩ := powerMono hEnergy (show (1 : ℝ) ≤ 16 by norm_num) hz
  have hvNorm : ‖v‖ ≤ ‖z‖ := powerExpansive hEnergy (by norm_num) hz
  obtain ⟨e, he, heNorm⟩ := newton_hard_graph S hh hw hq hW hz
  let gI := Complex.I • g
  have hgI : Amplitude gI := amplitude_smul Complex.I hg
  have hWeighted : weightAmp (labelWeight 1) gI = Complex.I • weightAmp (labelWeight 1) g := by
    funext k s
    simp only [gI, weightAmp, Pi.smul_apply, smul_eq_mul]
    ring
  have hgI₁ : Amplitude (weightAmp (labelWeight 1) gI) := by
    rw [hWeighted]
    exact amplitude_smul Complex.I hg₁
  have hgINorm : normAmp (weightAmp (labelWeight 1) gI) =
      normAmp (weightAmp (labelWeight 1) g) := by
    rw [← ampLp_norm hgI₁, hWeighted, ampLp_smul _ hg₁, norm_smul, Complex.norm_I,
      one_mul, ampLp_norm hg₁]
  obtain ⟨X, hX⟩ := ordinaryStone_exists S hgI
  obtain ⟨ℓ, hℓ, hℓNorm⟩ := hPrice hgI hgI₁ hX hz₁
  rw [hgINorm] at hℓNorm
  have hGraph := sharpAdditiveObservable_graph_displacement hh S hw hf hf₁ hg hwf₁ hX hz₁ he hℓ
  have hPair : |(pairAmp f g).re| ≤ normAmp f * normAmp g := by
    rw [← ampLp_norm hf, ← ampLp_norm hg, ← ampLp_inner hf hg]
    exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  refine ⟨_, hGraph, ?_⟩
  rw [LinearIsometryEquiv.norm_map]
  calc
    _ ≤ ‖e‖ + ‖ℓ‖ + |(pairAmp f g).re| * ‖v‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (by rw [norm_smul, Real.norm_eq_abs]))
    _ ≤ q * ‖z‖ + C * normAmp (weightAmp (labelWeight 1) g) * ‖z‖ +
        normAmp f * normAmp g * ‖z‖ :=
      add_le_add (add_le_add heNorm (hℓNorm.trans (mul_le_mul_of_nonneg_left hz₁Norm
        (mul_nonneg hC.le (Real.sqrt_nonneg _)))))
        (mul_le_mul hPair hvNorm (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    _ = _ := by ring

end QG.Scalar.Fields
