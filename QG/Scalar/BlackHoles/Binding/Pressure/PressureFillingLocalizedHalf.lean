import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPrescribedAnnulus
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingRetainedExterior

/-! The attained one-sided mode family inside a prescribed ball. -/

noncomputable section

open Filter FourierTransform MeasureTheory QG.ScalarModel QG.Boson.TensorTests
open scoped FourierTransform Topology

namespace QG.Scalar.Binding.PressureFillingLocalizedHalf

open PressureFillingSemiclassical (Spatial exteriorProjection)
open PressureFillingWeylFlight (scalarFlight)
open PressureFillingWeylHilbert (ComponentSpace FillingOperators)
open PressureFillingPrescribedAnnulus (fillingTT_retention_prescribedAnnulus)
open PressureFillingRetainedExterior (retained_flight_exterior)
open PressureFillingRetainedSupport (retained_fourier_support)
open private collar collar_pos collar_tendsto_zero from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhaseCount

private def phaseCount (b α β : ℝ) : ℝ :=
  b ^ 3 * (β ^ 3 - α ^ 3) / (3 * Real.pi)

private theorem choose_radius {b α β ξ : ℝ} (hb : 0 < b) (hα : 0 < α)
    (hαβ : α < β) (hξ : 0 < ξ) :
    ∃ r ∈ Set.Ioo 0 b, (1 - ξ) * phaseCount b α β ≤ (1 - ξ / 2) * phaseCount r α β := by
  let r (n : ℕ) := b - (b / 2) * collar n
  have hr : Tendsto r atTop (𝓝 b) := by
    simpa only [r, mul_zero, sub_zero] using tendsto_const_nhds.sub (collar_tendsto_zero.const_mul (b / 2))
  have hLim : Tendsto (fun n => (1 - ξ / 2) * phaseCount (r n) α β) atTop
      (𝓝 ((1 - ξ / 2) * phaseCount b α β)) :=
    (((hr.pow 3).mul_const (β ^ 3 - α ^ 3)).div_const (3 * Real.pi)).const_mul (1 - ξ / 2)
  have hU : 0 < phaseCount b α β := div_pos
    (mul_pos (pow_pos hb 3) (sub_pos.mpr (pow_lt_pow_left₀ hαβ hα.le (by norm_num)))) (by positivity)
  have hstrict : (1 - ξ) * phaseCount b α β < (1 - ξ / 2) * phaseCount b α β := by
    linarith only [mul_pos (half_pos hξ) hU]
  obtain ⟨n, hn⟩ := (hLim.eventually (eventually_gt_nhds hstrict)).exists
  have hshift : 0 < (b / 2) * collar n := mul_pos (half_pos hb) (collar_pos n)
  have hc : collar n ≤ 1 := by
    unfold collar
    have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hle : (b / 2) * collar n ≤ b / 2 := mul_le_of_le_one_right (by positivity) hc
  refine ⟨r n, ⟨?_, sub_lt_self _ hshift⟩, hn.le⟩
  dsimp [r]
  linarith

/-- Fix the design loss, spatial ball and strict momentum annulus. Then
choose one smaller symbol and one positive flight time allowance for all
scales. The same retained subspaces give the one-sided phase count, exact
annular momentum support and scalar-plus-TT screen, and all-order
exterior bounds in Cartesian Lebesgue L² after either sign of flight. -/
theorem localized_half_modes {b α β ξ : ℝ} (hb : 0 < b) (hα : 0 < α)
    (hαβ : α < β) (hξ : 0 < ξ) :
    ∃ r a a' δ ε d : ℝ, 0 < r ∧ r < b ∧ α < a ∧ a < a' ∧ a' < β ∧
      0 < δ ∧ 0 < ε ∧ 0 < d ∧
      ∃ C : ℕ → ℝ, (∀ N, 0 ≤ C N) ∧ ∀ᶠ K : ℝ in atTop,
        Nonempty (FillingOperators r a a' δ ε α β d K) ∧
        ∀ W : FillingOperators r a a' δ ε α β d K,
          ∃ (E : Submodule ℂ (ComponentSpace Component)) (_ : FiniteDimensional ℂ E),
            (1 - ξ) * (b ^ 3 * (β ^ 3 - α ^ 3) / (3 * Real.pi)) * K ^ 3 ≤
              (Module.finrank ℂ E : ℝ) ∧
            ∃ D : E ≃L[ℂ] E,
            (∀ x, (D x : ComponentSpace Component) = (W.sandwich.adjoint.comp W.sandwich) x) ∧
            ‖D.symm.toContinuousLinearMap‖ ≤ 2 ∧
            (∀ x : E, ∀ᵐ p ∂volume,
              let k := (K / (2 * Real.pi))⁻¹ • p
              let v := fun i : Component => (𝓕 ((x : ComponentSpace Component) i) : Spatial) p
              (¬ (α < ‖k‖ ∧ ‖k‖ < β) → v = 0) ∧ Screen k v) ∧
            (∀ (N : ℕ) t, |t| ≤ (b - r) / 4 → ∀ (x : E) (i : Component),
              ‖exteriorProjection b (scalarFlight t ((x : ComponentSpace Component) i))‖ ≤
                C N * (K ^ N)⁻¹ * ‖x‖) := by
  obtain ⟨r, ⟨hr, hrb⟩, hVol⟩ := choose_radius hb hα hαβ hξ
  obtain ⟨a, a', δ, ε, d, ha, haa', ha', hδ, hε, hd, hRetain⟩ :=
    fillingTT_retention_prescribedAnnulus hr hα hαβ (half_pos hξ)
  have ha₀ := hα.trans ha
  have ha'₀ := ha₀.le.trans haa'.le
  have hβ₀ := hα.le.trans hαβ.le
  have hρ := sub_pos.mpr hrb
  choose C hC hTail using fun N =>
    retained_flight_exterior (b := r) (α := a) (β := a') (δ := δ) (ε := ε)
      (αGate := α) (βGate := β) (d := d) hr.le ha₀ ha'₀ hε hα hβ₀ hd hρ N
  refine ⟨r, a, a', δ, ε, d, hr, hrb, ha, haa', ha', hδ, hε, hd, C, hC, ?_⟩
  filter_upwards [hRetain, eventually_ge_atTop (2 * Real.pi)] with K hK hKlarge
  have hK₀ : 0 ≤ K := (by positivity : 0 ≤ 2 * Real.pi).trans hKlarge
  refine ⟨hK.1, fun W => ?_⟩
  obtain ⟨E, hE, hRank, D, hD, hInverse⟩ := hK.2 W
  refine ⟨E, hE, (mul_le_mul_of_nonneg_right hVol (pow_nonneg hK₀ 3)).trans hRank,
    D, hD, hInverse, ?_, ?_⟩
  · intro x
    filter_upwards [retained_fourier_support hβ₀ hd W E D hD x] with p hp
    change (¬ (α < ‖(K / (2 * Real.pi))⁻¹ • (p + (1 / 2 : ℝ) • (0 : Space3))‖ ∧
      ‖(K / (2 * Real.pi))⁻¹ • (p + (1 / 2 : ℝ) • (0 : Space3))‖ < β) → _) ∧
      Screen ((K / (2 * Real.pi))⁻¹ • (p + (1 / 2 : ℝ) • (0 : Space3))) _ at hp
    simpa only [smul_zero, add_zero] using hp
  · intro N t ht x i
    simpa only [add_sub_cancel] using hTail N K hKlarge W E D hD hInverse t ht x i

end QG.Scalar.Binding.PressureFillingLocalizedHalf
