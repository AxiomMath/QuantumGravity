import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhaseCount

/-! Attaining the one-sided count within the prescribed outer annulus. -/

noncomputable section

open Filter QG.ScalarModel
open scoped Topology

namespace QG.Scalar.Binding.PressureFillingPrescribedAnnulus

open PressureFillingWeylHilbert (ComponentSpace FillingOperators)
open PressureFillingPhaseCount (fillingTT_phase_retention)
open private collar collar_pos collar_tendsto_zero from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhaseCount

/-- The small fixed collar can be chosen inside any prescribed annulus.
The outside gate uses exactly that annulus and the achieved count absorbs
the inner frequency losses in the requested fractional accuracy. -/
theorem fillingTT_retention_prescribedAnnulus {b α β ξ : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hαβ : α < β) (hξ : 0 < ξ) :
    ∃ α' β' δ ε d : ℝ,
      α < α' ∧ α' < β' ∧ β' < β ∧ 0 < δ ∧ 0 < ε ∧ 0 < d ∧
      ∀ᶠ K : ℝ in atTop, Nonempty (FillingOperators b α' β' δ ε α β d K) ∧
        ∀ F : FillingOperators b α' β' δ ε α β d K,
          let A := F.sandwich.adjoint.comp F.sandwich
          ∃ (E : Submodule ℂ (ComponentSpace Component)) (_ : FiniteDimensional ℂ E),
            (1 - ξ) * (b ^ 3 * (β ^ 3 - α ^ 3) / (3 * Real.pi)) * K ^ 3 ≤
              (Module.finrank ℂ E : ℝ) ∧
            ∃ D : E ≃L[ℂ] E, (∀ x, (D x : ComponentSpace Component) = A x) ∧
              ‖D.symm.toContinuousLinearMap‖ ≤ 2 := by
  let V (x y : ℝ) := b ^ 3 * (y ^ 3 - x ^ 3) / (3 * Real.pi)
  have hV : 0 < V α β := div_pos
    (mul_pos (pow_pos hb 3) (sub_pos.mpr (pow_lt_pow_left₀ hαβ hα.le (by norm_num)))) (by positivity)
  let s (n : ℕ) := ((β - α) / 4) * collar n
  let a (n : ℕ) := α + s n
  let h (n : ℕ) := β - s n
  have hs : Tendsto s atTop (𝓝 (0 : ℝ)) := by
    simpa only [s, mul_zero] using collar_tendsto_zero.const_mul ((β - α) / 4)
  have ha : Tendsto a atTop (𝓝 α) := by
    simpa only [a, add_zero] using tendsto_const_nhds.add hs
  have hh : Tendsto h atTop (𝓝 β) := by
    simpa only [h, sub_zero] using tendsto_const_nhds.sub hs
  have hlimit : Tendsto (fun n => (1 - ξ / 2) * V (a n) (h n)) atTop
      (𝓝 ((1 - ξ / 2) * V α β)) := by
    exact ((((hh.pow 3).sub (ha.pow 3)).const_mul (b ^ 3)).div_const
      (3 * Real.pi)).const_mul (1 - ξ / 2)
  have hslack : (1 - ξ) * V α β < (1 - ξ / 2) * V α β := by
    linarith only [mul_pos (half_pos hξ) hV]
  obtain ⟨n, hn⟩ := (hlimit.eventually (eventually_gt_nhds hslack)).exists
  have hs₀ : 0 < s n := mul_pos (div_pos (sub_pos.mpr hαβ) (by norm_num)) (collar_pos n)
  have hs₁ : s n ≤ (β - α) / 4 := by
    unfold s
    apply mul_le_of_le_one_right (by linarith)
    have h : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    unfold collar
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hna : α < a n := by unfold a; linarith
  have hnh : h n < β := by unfold h; linarith
  have hBetween : a n < h n := by dsimp only [a, h]; linarith
  have hna₀ := hα.trans hna
  have hβ : 0 ≤ β := hα.le.trans hαβ.le
  have hg₁ : 0 < (a n) ^ 2 - α ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ hna hα.le (by norm_num))
  have hg₂ : 0 < β ^ 2 - (h n) ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ hnh (hna₀.trans hBetween).le (by norm_num))
  let d := min ((a n) ^ 2 - α ^ 2) (β ^ 2 - (h n) ^ 2) / 2
  have hd₀ : 0 < d := half_pos (lt_min hg₁ hg₂)
  have hd₁ : d < (a n) ^ 2 - α ^ 2 :=
    (half_lt_self (lt_min hg₁ hg₂)).trans_le (min_le_left _ _)
  have hd₂ : d < β ^ 2 - (h n) ^ 2 :=
    (half_lt_self (lt_min hg₁ hg₂)).trans_le (min_le_right _ _)
  obtain ⟨δ, ε, hδ, hε, hstage⟩ := fillingTT_phase_retention hb hna₀ hBetween
    hα hβ hd₀ hd₁ hd₂ (half_pos hξ)
  refine ⟨a n, h n, δ, ε, d, hna, hBetween, hnh, hδ, hε, hd₀, ?_⟩
  filter_upwards [hstage, eventually_ge_atTop (0 : ℝ)] with K hK hK₀
  refine ⟨hK.1, ?_⟩
  intro F A
  obtain ⟨E, hE, hRank, D, hD, hDN⟩ := hK.2 F
  refine ⟨E, hE, ?_, D, hD, hDN⟩
  exact (mul_le_mul_of_nonneg_right hn.le (pow_nonneg hK₀ 3)).trans hRank

end QG.Scalar.Binding.PressureFillingPrescribedAnnulus
