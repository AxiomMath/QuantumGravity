import QG.Scalar.Dynamics.Einstein.Fluctuations.JointColumns

/-! Joint energy control from rapid approximation and polynomial graph bounds. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false

/-- Each fixed energy order has an eventual polynomial graph bound. -/
def PolynomialColumn {H : Hilbert} (E : Spectrum H) (L : ℕ → ℝ) (u : ℕ → H.E) : Prop :=
  ∀ m : ℕ, ∃ a : ℝ, ∀ᶠ n in atTop, E.graphBound m (u n) ((L n) ^ a)

/-- A polynomially bounded column has joint control if it admits a
jointly controlled approximation at every inverse power of the scale. -/
theorem jointColumn_of_rapid {H : Hilbert} (E : Spectrum H) (hE : E.nonnegative)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {u : ℕ → H.E}
    (hPoly : PolynomialColumn E L u)
    (hApprox : ∀ a > (0 : ℝ), ∃ v : ℕ → H.E,
      JointColumn E L v ∧ ∀ᶠ n in atTop, ‖u n - v n‖ ≤ (L n) ^ (-a)) :
    JointColumn E L u := by
  intro m p hp
  obtain ⟨a, hU⟩ := hPoly (m + m)
  let A := max a 1
  have hA : 0 < A := zero_lt_one.trans_le (le_max_right a 1)
  obtain ⟨v, hv, hNear⟩ := hApprox A hA
  obtain ⟨B, hB, hV⟩ := hv (m + m) 1 zero_lt_one
  obtain ⟨C, hC, hVm⟩ := hv m p hp
  refine ⟨Real.sqrt (1 + B) + C, add_nonneg (Real.sqrt_nonneg _) hC, ?_⟩
  filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hU, hV, hNear, hVm] with n hLn hU hV hNear hVm
  obtain ⟨y, hy, hyN⟩ := hU
  obtain ⟨z, hz, hzN⟩ := hV
  obtain ⟨w, hw, hwN⟩ := hVm
  have hDiff : Graph (E.power ((m : ℝ) + m)) (u n - v n) (y - z) := by
    simpa only [Nat.cast_add] using graphSub hy hz
  have hDiffNorm : ‖y - z‖ ≤ (1 + B) * (L n) ^ A := by
    have hyBound := hyN.trans (Real.rpow_le_rpow_of_exponent_le hLn (le_max_left a 1))
    have hzBound := hzN.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hLn (le_max_right a 1)) hB)
    rw [add_mul, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add hyBound hzBound)
  have hZero : Graph (E.power 0) (u n - v n) (u n - v n) := (powerZero E _ _).mpr rfl
  obtain ⟨d, hd, hdN⟩ := powerMidpoint hE (by positivity) hZero hDiff
  rw [show (0 + ((m : ℝ) + m)) / 2 = (m : ℝ) by ring] at hd
  have hSq : ‖d‖ ^ 2 ≤ 1 + B := calc
    _ ≤ (L n) ^ (-A) * ((1 + B) * (L n) ^ A) := hdN.trans (mul_le_mul hNear hDiffNorm
      (norm_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hLn) _))
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add (zero_lt_one.trans_le hLn), neg_add_cancel,
        Real.rpow_zero, mul_one]
  have hSmall := Real.le_sqrt_of_sq_le hSq
  have hGraph := graphMem.mpr ((E.power m).graph.add_mem (graphMem.mp hd) (graphMem.mp hw))
  change Graph (E.power m) (u n - v n + v n) (d + w) at hGraph
  rw [sub_add_cancel] at hGraph
  refine ⟨d + w, hGraph, (norm_add_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (hSmall.trans
    (le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_rpow hLn hp.le))) hwN

end QG.Scalar.Dynamics.Einstein
