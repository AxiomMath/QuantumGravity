import QG.Scalar.Integration.Propagation.RegisteredQuietTail

/-! Free upper-band truncation of an incident family with unit power bounds. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false

/-- Every positive cutoff exponent admits an inverse-linear norm tail
when each fixed incident graph order is eventually bounded by one. -/
theorem newton_incident_band {H : Hilbert} (E : Spectrum H) {θ : ℝ} (hθ : 0 < θ)
    {v : ℝ → H.E} (hv : ∀ j : ℕ, ∀ᶠ L : ℝ in atTop, E.graphBound j (v L) 1) :
    ∀ᶠ L : ℝ in atTop,
      let u := E.P (Iic (L^θ)) (v L)
      E.P (Iic (L^θ)) u = u ∧ ‖u‖ ≤ 1 ∧ ‖v L - u‖ ≤ L⁻¹ := by
  let m := ⌈θ⁻¹⌉₊
  have hm : 1 ≤ θ * (m : ℝ) := calc
    1 = θ * θ⁻¹ := (mul_inv_cancel₀ hθ.ne').symm
    _ ≤ θ * (m : ℝ) := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hθ.le
  filter_upwards [hv 0, hv m, eventually_ge_atTop (1 : ℝ)] with L hZero hGraph hL
  let t := L^θ
  let P := E.P (Iic t)
  let ev := (fromSpectral E).toEvents
  change P (P (v L)) = P (v L) ∧ ‖P (v L)‖ ≤ 1 ∧ ‖v L - P (v L)‖ ≤ L⁻¹
  have hLpos := zero_lt_one.trans_le hL
  have ht : 0 < t := Real.rpow_pos_of_pos hLpos θ
  have hLow : MeasurableSet (Iic t) := measurableSet_Iic
  have hHigh : MeasurableSet (Ioi t) := measurableSet_Ioi
  obtain ⟨y, hy, hyNorm⟩ := hZero
  have hyEq : v L = y := (powerZero E _ _).mp (by simpa only [Nat.cast_zero] using hy)
  obtain ⟨w, hw, hwNorm⟩ := hGraph
  refine ⟨?_, (ev.contract hLow (v L)).trans (hyEq ▸ hyNorm), ?_⟩
  · have h := E.inter (Iic t) (Iic t) hLow hLow
    rw [inter_self] at h
    exact (DFunLike.congr_fun h (v L)).symm
  have hDiff : v L - P (v L) = E.P (Ioi t) (v L) := by
    have hInd : ind (Iic t) + ind (Ioi t) = (1 : ℝ → ℂ) := by
      rw [← compl_Iic]
      exact (Iic t).indicator_self_add_compl _
    have hSum := graphAdd (indBB hLow).1 (indBB hHigh).1
      (graphBounded E (indBB hLow) (v L)) (graphBounded E (indBB hHigh) (v L))
    rw [hInd, boundedInd E hLow, boundedInd E hHigh] at hSum
    exact sub_eq_iff_eq_add.mpr ((graphUnique (graphOne E (v L)) hSum).trans (add_comm _ _))
  have hNested : E.P (Ioi t) (v L) = E.P (Ioi t) (E.P (Ici t) (v L)) := by
    have h := E.inter (Ioi t) (Ici t) hHigh measurableSet_Ici
    rw [inter_eq_left.mpr Ioi_subset_Ici_self] at h
    exact DFunLike.congr_fun h (v L)
  have hPow : L ≤ t^m := calc
    L = L^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ L^(θ * (m : ℝ)) := Real.rpow_le_rpow_of_exponent_le hL hm
    _ = t^m := Real.rpow_mul_natCast hLpos.le θ m
  calc
    ‖v L - P (v L)‖ = ‖E.P (Ioi t) (E.P (Ici t) (v L))‖ := by rw [hDiff, hNested]
    _ ≤ ‖E.P (Ici t) (v L)‖ := ev.contract hHigh _
    _ ≤ (t^m)⁻¹ * ‖w‖ := QG.Scalar.Integration.RegisteredQuiet.ordinary_tail E ht hw
    _ ≤ (t^m)⁻¹ := mul_le_of_le_one_right (by positivity) hwNorm
    _ ≤ L⁻¹ := inv_anti₀ hLpos hPow

end QG.Scalar.Laboratory
