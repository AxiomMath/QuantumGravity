import QG.Scalar.Fields.Newton.Spin.NewtonSpinShift
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The normalized shift of a matrix entry between two Cartesian spin products. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering

set_option autoImplicit false

set_option maxHeartbeats 400000 in
/-- The annular energy budget bounds the coefficient maps obtained by composing
the fixed row with the two spin shifts. The constant coefficient is the entry
between the two annular spin products of the fixed amplitude. -/
theorem newton_spin_sandwich (c : Constants) (j m n : ℕ) {a : ℝ} (ha : 0 < a) :
    let V := trialPhysicalAnnulus c j 1
    let hV : MeasurableSet V := trialPhysicalAnnulus_measurable c j 1
    ∃ C ≥ (1 : ℝ), ∀ {f : Amp} (hf : Amplitude f), Amplitude (toEnergy c f) →
      normAmp (toEnergy c f) ^ 2 ≤ 4 * c.mass * a →
      ∀ B : NewtonSpin n →L[ℂ] NewtonSpin m,
        ∃ A : (l d : ℕ) → NewtonSpin d →L[ℂ] NewtonSpin l,
          (∀ l d, ‖A l d‖ ≤ C * ‖B‖) ∧
          ∀ {g h : Amp} (hg : Amplitude g) (hh : Amplitude h),
            (⟪newtonSpinProduct 0 (newton_indicator_amp hV hg),
                A 0 0 (newtonSpinProduct 0 (newton_indicator_amp hV hh))⟫_ℂ =
              ⟪newtonSpinProduct m (newton_indicator_amp hV hf),
                B (newtonSpinProduct n (newton_indicator_amp hV hf))⟫_ℂ) ∧
            ∀ s : ℝ,
              ⟪newtonSpinProduct m (newton_indicator_amp hV (amplitude_add hf (line_valid hg s))),
                B (newtonSpinProduct n (newton_indicator_amp hV (amplitude_add hf (line_valid hh s))))⟫_ℂ =
                ∑ l ∈ Finset.range (m + 1), ∑ d ∈ Finset.range (n + 1),
                  (s : ℂ) ^ (l + d) *
                    ⟪newtonSpinProduct l (newton_indicator_amp hV hg),
                      A l d (newtonSpinProduct d (newton_indicator_amp hV hh))⟫_ℂ := by
  intro V hV
  obtain ⟨C₁, hC₁, hLeft⟩ := newton_spin_shift c j m ha
  obtain ⟨C₂, hC₂, hRight⟩ := newton_spin_shift c j n ha
  refine ⟨C₁ * C₂, one_le_mul_of_one_le_of_one_le hC₁ hC₂, ?_⟩
  intro f hf hEnergy hBudget B
  obtain ⟨U, hU, hExpandL, hZeroL⟩ := hLeft hf hEnergy hBudget
  obtain ⟨T, hT, hExpandR, hZeroR⟩ := hRight hf hEnergy hBudget
  let A (l d : ℕ) : NewtonSpin d →L[ℂ] NewtonSpin l := (U l).adjoint.comp (B.comp (T d))
  have hEntry (l d : ℕ) (x : NewtonSpin l) (y : NewtonSpin d) :
      ⟪x, A l d y⟫_ℂ = ⟪U l x, B (T d y)⟫_ℂ :=
    (U l).adjoint_inner_right x (B (T d y))
  refine ⟨A, ?_, ?_⟩
  · intro l d
    calc
      ‖A l d‖ ≤ ‖(U l).adjoint‖ * ‖B.comp (T d)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C₁ * (‖B‖ * C₂) := by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact mul_le_mul (hU l)
          ((ContinuousLinearMap.opNorm_comp_le B (T d)).trans
            (mul_le_mul_of_nonneg_left (hT d) (norm_nonneg B)))
          (norm_nonneg _) (zero_le_one.trans hC₁)
      _ = C₁ * C₂ * ‖B‖ := by ac_rfl
  · intro g h hg hh
    refine ⟨?_, ?_⟩
    · rw [hEntry, hZeroL hg, hZeroR hh]
    · intro s
      rw [hExpandL hg s, hExpandR hh s, map_sum, sum_inner]
      apply Finset.sum_congr rfl
      intro l _
      rw [inner_sum]
      apply Finset.sum_congr rfl
      intro d _
      let x : NewtonSpin l := newtonSpinProduct l (newton_indicator_amp hV hg)
      let y : NewtonSpin d := newtonSpinProduct d (newton_indicator_amp hV hh)
      let t := (s : ℂ)
      have ht : conj t = t := Complex.conj_ofReal _
      change ⟪t ^ l • U l x, B (t ^ d • T d y)⟫_ℂ = t ^ (l + d) * ⟪x, A l d y⟫_ℂ
      rw [B.map_smul (t ^ d) (T d y),
        inner_smul_left (U l x) (t ^ d • B (T d y)) (t ^ l),
        inner_smul_right (U l x) (B (T d y)) (t ^ d)]
      rw [map_pow, ht, ← hEntry l d x y, pow_add, mul_assoc]

end QG.Scalar.Fields
