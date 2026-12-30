import QG.Scalar.Laboratory.Newton.Probes.NewtonHitDriftPair
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitQuadrature
import QG.Scalar.Geometry.Flow.ScaleLimit

/-! Uniform annular pairing margins for the fitted energy centres. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields
open Geometry.Dirichlet (amplitude_norm_of_order pair_sub_left x_sub xWeight_sub)
open private exists_countable_annular_tests from QG.Scalar.Laboratory.Newton.Probes.NewtonHitModes
open private shift_weighted_eq_zero from QG.Scalar.Fields.Newton.Spin.NewtonCommutingShear

set_option autoImplicit false

private theorem hit_centres_zero_shift {C : ℝ} (hC : 0 ≤ C) {y g : Amp}
    (hy : X 2 y) (hShift : shift y = 0) (hg : Amplitude g) (hPair : (pairAmp y g).re ≠ 0) :
    ∃ δ > (0:ℝ), ∃ η > (0:ℝ), ∀ {u v : Amp}, X 2 u → xNorm 2 (u - y) ≤ η →
      |(pairAmp v g).re - (pairAmp u g).re| ≤ C * ‖shift (xWeight 2 u)‖ ^ 2 * normAmp g →
      δ ≤ |(pairAmp v g).re| := by
  let a := |(pairAmp y g).re|
  let D := (1 + 4 * C) * (1 + normAmp g)
  let η := min 1 (a / (2 * D))
  have ha : 0 < a := abs_pos.mpr hPair
  have hgNorm : 0 ≤ normAmp g := Real.sqrt_nonneg _
  have hD : 0 < D := by dsimp [D]; positivity
  have hη : 0 < η := lt_min zero_lt_one (div_pos ha (mul_pos two_pos hD))
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηD : η * D ≤ a / 2 := by
    have hle : η ≤ a / (2 * D) := min_le_right _ _
    have hmul := (le_div_iff₀ (mul_pos two_pos hD)).mp hle
    nlinarith only [hmul]
  have hηSq : (2 * η) ^ 2 ≤ 4 * η := by
    nlinarith only [mul_le_mul_of_nonneg_left hη₁ hη.le]
  have hyA := (amplitude_norm_of_order hy).1
  have hWeighted : shift (xWeight 2 y) = 0 :=
    shift_weighted_eq_zero hyA hy (fun k => by simp only [bracket, norm_neg]) hShift
  refine ⟨a / 2, half_pos ha, η, hη, ?_⟩
  intro u v hu hClose hDrift
  have hDiff := x_sub hu hy
  have huA := (amplitude_norm_of_order hu).1
  have hNorm := amplitude_norm_of_order hDiff
  have hMove : shift (xWeight 2 (u - y)) = shift (xWeight 2 u) := by
    have h := shift_add (show Amplitude (xWeight 2 (u - y)) from hDiff)
      (show Amplitude (xWeight 2 y) from hy)
    rw [xWeight_sub, sub_add_cancel, hWeighted, add_zero] at h
    simpa only [xWeight_sub] using h.symm
  have hSmallShift : ‖shift (xWeight 2 u)‖ ≤ 2 * η := by
    rw [← hMove]
    exact (shift_bound hDiff).trans (mul_le_mul_of_nonneg_left hClose two_pos.le)
  have hInput : |(pairAmp u g).re - (pairAmp y g).re| ≤ η * normAmp g := by
    rw [← Complex.sub_re, ← pair_sub_left huA hyA hg]
    exact (Complex.abs_re_le_norm _).trans
      ((pair_bound hNorm.1 hg).trans (mul_le_mul_of_nonneg_right (hNorm.2.trans hClose) hgNorm))
  have hFitted : |(pairAmp v g).re - (pairAmp u g).re| ≤ (C * (4 * η)) * normAmp g := by
    have hSq := (pow_le_pow_left₀ (norm_nonneg _) hSmallShift 2).trans hηSq
    exact hDrift.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSq hC) hgNorm)
  have hBudget : η * normAmp g + (C * (4 * η)) * normAmp g ≤ a / 2 := by
    calc
      _ = η * ((1 + 4 * C) * normAmp g) := by ring
      _ ≤ η * D := by
        dsimp only [D]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)) hη.le
      _ ≤ _ := hηD
  have hError : |(pairAmp v g).re - (pairAmp y g).re| ≤ a / 2 := by
    calc
      _ ≤ |(pairAmp v g).re - (pairAmp u g).re| +
          |(pairAmp u g).re - (pairAmp y g).re| := abs_sub_le _ _ _
      _ ≤ (C * (4 * η)) * normAmp g + η * normAmp g := add_le_add hFitted hInput
      _ ≤ _ := by rw [add_comm]; exact hBudget
  have hTriangle : a ≤ |(pairAmp v g).re| + |(pairAmp v g).re - (pairAmp y g).re| := by
    dsimp only [a]
    rw [abs_sub_comm (pairAmp v g).re (pairAmp y g).re]
    simpa only [sub_zero, add_comm] using abs_sub_le (pairAmp y g).re (pairAmp v g).re 0
  linarith only [hError, hTriangle]

/-- A single countable annular family supplies a uniform fitted-centre
pairing margin near every nonzero target in the order-two energy norm. -/
theorem newton_hit_centres {c : Constants} (A : Shear c) :
    ∃ G : Set Amp, G.Countable ∧ (∀ g ∈ G, Annular g) ∧
      ∀ y : Amp, X 2 y → 0 < normAmp y →
        ∃ g ∈ G, (pairAmp y g).re ≠ 0 ∧ ∃ δ > (0:ℝ), ∃ η > (0:ℝ),
          ∀ {L : ℝ} (hL : 0 < L) {f : Amp}, Amplitude f → X 2 (toEnergy c f) →
            Amplitude (toEnergy c (responseLargeKickCenterLabel A hL f)) →
            xNorm 2 (toEnergy c f - y) ≤ η →
            δ ≤ |(pairAmp (toEnergy c (responseLargeKickCenterLabel A hL f)) g).re| := by
  obtain ⟨U, hUCount, hU, hUTests⟩ := exists_countable_annular_tests
  obtain ⟨V, hVCount, hV, hVTests⟩ := newton_hit_quadrature A
  obtain ⟨C, hC, hDrift⟩ := newton_hit_drift_pair A
  refine ⟨U ∪ V, hUCount.union hVCount, ?_, ?_⟩
  · rintro g (hg | hg)
    · exact hU g hg
    · exact hV g hg
  intro y hy hyPos
  have hyA := (amplitude_norm_of_order hy).1
  by_cases hShift : shift y = 0
  · obtain ⟨g, hg, hPair⟩ := hUTests y hyA hyPos
    obtain ⟨δ, hδ, η, hη, hMargin⟩ := hit_centres_zero_shift hC hy hShift (hU g hg).1 hPair
    refine ⟨g, Or.inl hg, hPair, δ, hδ, η, hη, ?_⟩
    intro L hL f hf hfX hF hClose
    exact hMargin hfX hClose (hDrift hL hf hfX hF (hU g hg))
  · obtain ⟨g, hg, hPair, δ, hδ, η, hη, hMargin⟩ := hVTests y hyA hShift
    refine ⟨g, Or.inr hg, hPair, δ, hδ, η, hη, ?_⟩
    intro L hL f hf hfX hF hClose
    exact hMargin hL hf (amplitude_norm_of_order hfX).1 hF
      ((amplitude_norm_of_order (x_sub hfX hy)).2.trans hClose)

end QG.Scalar.Laboratory
