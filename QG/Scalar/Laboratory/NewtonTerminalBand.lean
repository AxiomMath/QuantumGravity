import QG.Scalar.Laboratory.Newton.Shear.NewtonTangentForm

/-! A terminal energy cutoff gives a first graph bound uniformly in the change of frame. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false

/-- The terminal projection at the square-root cutoff has first graph size
at most `L` times the squared tolerance on the order-`p` input ball. -/
theorem newton_terminal_band {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative) :
    ∀ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ (U : Unitary H H) {p : ℝ},
      0 ≤ p → ∀ {v : H.E}, E.graphBound p v (L ^ (1 / 4 : ℝ)) →
        E.graphBound 1 (E.P (Iic (L ^ (1 / 2 : ℝ))) (U v)) (L * δ ^ 2) := by
  intro δ hδ
  have hδsq : 0 < δ ^ 2 := pow_pos hδ 2
  have hGrowing : Tendsto (fun L : ℝ => L ^ (1 / 4 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    hGrowing.eventually (eventually_ge_atTop (max 1 (2 / δ ^ 2)))] with L hL hLarge
  let x := L ^ (1 / 4 : ℝ)
  let cutoff := L ^ (1 / 2 : ℝ)
  have hx : 1 ≤ x := (le_max_left _ _).trans hLarge
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hδx : 2 ≤ δ ^ 2 * x := by
    rw [mul_comm]
    exact (div_le_iff₀ hδsq).mp ((le_max_right _ _).trans hLarge)
  have hCutoff : x ^ 2 = cutoff := by
    dsimp only [x, cutoff]
    rw [← Real.rpow_mul_natCast hL]
    norm_num
  have hxL : x ^ 4 = L := by
    dsimp only [x]
    rw [← Real.rpow_mul_natCast hL]
    norm_num
  have hBudget : (1 + cutoff) * x ≤ L * δ ^ 2 := calc
    (1 + cutoff) * x = (1 + x ^ 2) * x := by rw [hCutoff]
    _ ≤ (x ^ 2 + x ^ 2) * x := by
      exact mul_le_mul_of_nonneg_right (add_le_add (one_le_pow₀ hx) le_rfl) hx₀
    _ = 2 * x ^ 3 := by ring
    _ ≤ (δ ^ 2 * x) * x ^ 3 := mul_le_mul_of_nonneg_right hδx (pow_nonneg hx₀ _)
    _ = L * δ ^ 2 := by
      rw [← hxL]
      ring
  intro U p hp v hv
  obtain ⟨y, hy, hyN⟩ := hv
  have hwN : ‖U v‖ ≤ x := (U.norm_map v).trans_le ((powerExpansive hE hp hy).trans hyN)
  have hC : 0 ≤ cutoff := hCutoff ▸ sq_nonneg x
  obtain ⟨z,hz,hzN⟩ := newton_projected_power hE zero_le_one hC (U v)
  rw [Real.rpow_one] at hzN
  exact ⟨z,hz,hzN.trans ((mul_le_mul_of_nonneg_left hwN (by positivity)).trans hBudget)⟩

end QG.Scalar.Laboratory
