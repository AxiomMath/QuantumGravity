import QG.Spectral.Interpolate
import QG.Spectral.Powers

/-! Interpolation of a repeated generator bound on a unitary column. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false

/-- A scaled second generator bound at input order `46/15` gives a
first generator bound at order `23/15` with one power of the scale. -/
theorem response_stone_of_square {H : Hilbert} (E G : Spectrum H)
    (hE : E.nonnegative) (U : Unitary H H) {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hSquare : ∀ u y : H.E, Graph (E.power (46/15)) u y →
      ∃ z z', Graph G.operator (U u) z ∧ Graph G.operator z z' ∧
        ‖z'‖ ≤ C * a^2 * ‖y‖)
    {v w : H.E} (hw : Graph (E.power (23/15)) v w) :
    ∃ z, Graph G.operator (U v) z ∧ ‖z‖ ≤ (1+C) * a * ‖w‖ := by
  let s (t : ℝ) := t^2 / a^2
  have hs : Measurable s := by dsimp only [s]; fun_prop
  have hs₀ (t : ℝ) : 0 ≤ s t := div_nonneg (sq_nonneg _) (sq_nonneg _)
  let B : Spectrum H := (marginal G hs).spectral
  have hB : B.nonnegative := by
    change G.P (s ⁻¹' Iio 0) = 0
    have hEmpty : s ⁻¹' Iio 0 = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun t ht => (not_lt_of_ge (hs₀ t)) ht
    rw [hEmpty]
    ext u : 1
    exact (lawZero G MeasurableSet.empty u).mp measure_empty
  let T := U.toLinearIsometry.toContinuousLinearMap
  have hT : ‖T‖ ≤ 1+C :=
    U.toLinearIsometry.norm_toContinuousLinearMap_le.trans (le_add_of_nonneg_right hC)
  let α : ℝ := (a^2)⁻¹
  have hα : 0 ≤ α := inv_nonneg.mpr (sq_nonneg _)
  have hSymbol : (α : ℂ) • (freq * freq) = freq ∘ s := by
    funext t
    change (α : ℂ) * ((t : ℂ) * (t : ℂ)) = (s t : ℂ)
    rw [← Complex.ofReal_mul t t, ← Complex.ofReal_mul]
    exact congrArg (fun r : ℝ => (r : ℂ)) (by
      dsimp only [α, s]
      rw [pow_two t, div_eq_mul_inv, mul_comm])
  have hEnd (u y : H.E) (hy : Graph (E.power (46/15)) u y) :
      B.graphBound 1 (T u) ((1+C) * ‖y‖) := by
    obtain ⟨z, z', hz, hz', hzN⟩ := hSquare u y hy
    have hProd : Graph (G.mult (freq * freq)) (U u) z' :=
      (graphProduct freqMeas freqMeas hz).mp hz'
    have hScaled := graphSmul (freqMeas.mul freqMeas) hProd (α : ℂ)
    rw [hSymbol, Complex.coe_smul] at hScaled
    have hColumn : Graph B.operator (U u) (α • z') :=
      (marginalGraph G hs freqMeas _ _).mpr hScaled
    obtain ⟨y₀, hy₀, hy₀N⟩ := powerMono hE (by norm_num : (0 : ℝ) ≤ 46/15) hy
    rw [powerZero] at hy₀
    have hInput : ‖U u‖ ≤ ‖y‖ := by
      simpa only [U.norm_map, hy₀] using hy₀N
    have hOutput : ‖α • z'‖ ≤ C * ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg hα]
      calc
        _ ≤ α * (C * a^2 * ‖y‖) := mul_le_mul_of_nonneg_left hzN hα
        _ = _ := by dsimp only [α]; field_simp
    refine ⟨α • z' + U u, (powerOne B _ _).mpr hColumn, ?_⟩
    exact (norm_add_le _ _).trans ((add_le_add hOutput hInput).trans_eq (by ring))
  obtain ⟨y, hy, hyN⟩ := powerGraphBoundInterpolate E B hE hB
    (by norm_num : (0 : ℝ) ≤ 46/15) zero_le_one T (by positivity) hT hEnd
    (1/2) (by constructor <;> norm_num) v w
    (by simpa only [show (46/15 : ℝ) * (1/2) = 23/15 by norm_num] using hw)
  rw [one_mul] at hy
  have hHalf : Graph (G.mult (powerSymbol (1/2) ∘ s)) (U v) y :=
    (marginalGraph G hs (powerMeas (1/2)) _ _).mp hy
  have hScalar : ∀ᵐ t ∂G.law (U v), ‖freq t‖ ≤ a * ‖(powerSymbol (1/2) ∘ s) t‖ := by
    apply ae_of_all
    intro t
    rw [freq, Complex.norm_real, Real.norm_eq_abs, Function.comp_apply, powerSymbol,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one (hs₀ t)) _),
      ← Real.sqrt_eq_rpow]
    calc
      |t| = a * Real.sqrt (s t) := by
        dsimp only [s]
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq ha.le]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)) ha.le
  obtain ⟨z, hz, hzN⟩ := graphOfDomination freqMeas ((powerMeas (1/2)).comp hs) hHalf ha.le hScalar
  exact ⟨z, hz, hzN.trans ((mul_le_mul_of_nonneg_left hyN ha.le).trans_eq (by ring))⟩

end QG.Scalar.Fields
