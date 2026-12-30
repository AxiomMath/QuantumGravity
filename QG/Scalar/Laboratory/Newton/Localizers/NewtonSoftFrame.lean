import QG.Scalar.Laboratory.Newton.Densities.NewtonGramBand

/-! The free comparison band after a unitary controlled by an energy graph. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel Recognition QG.Spectral
open private gram_band_power from QG.Scalar.Laboratory.Newton.Densities.NewtonGramBand

set_option autoImplicit false

/-- The two inverse-scale errors fit inside one extra copy of the
free-band tail bound. The final unitary is tested on the projected vector. -/
theorem newton_soft_frame_cut {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative) :
    ∀ᶠ L : ℝ in atTop, ∀ (U W V : Unitary H H) {v u : H.E},
      ‖u‖ ≤ 1 → ‖v - u‖ ≤ L⁻¹ →
      ‖U.symm (W u) - E.P (Iic (L^(1/256 : ℝ))) (U.symm (W u))‖ ≤ L^(-(7/8) : ℝ) →
      (∀ g, E.graphBound 16 g (L^(1/4 : ℝ)) → ‖V (U g) - U g‖ ≤ L⁻¹) →
      ∃ g, E.P (Iic (L^(1/256 : ℝ))) g = g ∧ ‖g‖ ≤ 1 ∧
        ‖V (W v) - U g‖ ≤ 2 * L^(-(7/8) : ℝ) := by
  have hPower := gram_band_power hE (p := 16) (q := 1/4) (by norm_num) (by norm_num)
  have hGrowth := tendsto_rpow_atTop (by norm_num : 0 < (1/8 : ℝ))
  filter_upwards [hPower, eventually_gt_atTop (0 : ℝ), hGrowth.eventually_ge_atTop 2]
    with L hGraph hL hLarge
  intro U W V v u hu hvu hTail hPost
  let s := Iic (L^(1/256 : ℝ))
  let y := U.symm (W u)
  let g := E.P s y
  have hProj := E.inter s s measurableSet_Iic measurableSet_Iic
  rw [inter_self] at hProj
  have hg : E.P s g = g := (DFunLike.congr_fun hProj y).symm
  have hgN : ‖g‖ ≤ 1 :=
    ((fromSpectral E).toEvents.contract measurableSet_Iic y).trans (by
      simpa only [y, LinearIsometryEquiv.norm_map] using hu)
  have hInput : ‖W v - W u‖ ≤ L⁻¹ := by
    rw [← map_sub, W.norm_map]
    exact hvu
  have hBand : ‖W u - U g‖ ≤ L^(-(7/8) : ℝ) := by
    rw [← U.symm.norm_map, map_sub, U.symm_apply_apply]
    exact hTail
  have hPre : ‖W v - U g‖ ≤ L⁻¹ + L^(-(7/8) : ℝ) :=
    (norm_sub_le_norm_sub_add_norm_sub _ (W u) _).trans (add_le_add hInput hBand)
  have hErrors : 2 * L⁻¹ ≤ L^(-(7/8) : ℝ) := calc
    _ ≤ L^(1/8 : ℝ) * L⁻¹ := mul_le_mul_of_nonneg_right hLarge (inv_nonneg.mpr hL.le)
    _ = _ := by rw [← Real.rpow_neg_one, ← Real.rpow_add hL]; norm_num
  refine ⟨g, hg, hgN, ?_⟩
  calc
    _ ≤ ‖V (W v) - V (U g)‖ + ‖V (U g) - U g‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (L⁻¹ + L^(-(7/8) : ℝ)) + L⁻¹ := by
      rw [← map_sub, V.norm_map]
      exact add_le_add hPre (hPost g (hGraph hg hgN))
    _ = L^(-(7/8) : ℝ) + 2 * L⁻¹ := by ring
    _ ≤ 2 * L^(-(7/8) : ℝ) := (add_le_add le_rfl hErrors).trans_eq (two_mul _).symm

end QG.Scalar.Laboratory
