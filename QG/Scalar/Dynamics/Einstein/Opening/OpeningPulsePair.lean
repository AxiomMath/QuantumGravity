import QG.Scalar.Fields.Newton.Cubic.NewtonAffineRadial
import QG.Scalar.Dynamics.Einstein.Opening.OpeningPair

/-! Relative energy on the true column from the fitted pulsed graphs. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Recognition Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The retained radial graph supplies the relative mean comparison after
transport to the true energy operator. The physical cone controls the
change of scalar centre caused by clipping at the spatial norm. -/
theorem opening_pulsed_pair {c : Constants} {x : Realized c} {F : Factors x}
    {pack : Packets x} {A : CollisionData} (R : Canonical.RadialProduct.Data pack A F)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ {E d : ℝ} {P : Space3} {u r v y k : x.H.E},
      |E| ≤ M → L^(-1/16 : ℝ) ≤ E → ‖P‖ ≤ E → |d-E| ≤ ε*E/4 →
      ‖u‖ = 1 → ‖r‖ = 1 → x.D.energy.graphBound 1 u (L^(1+1/8 : ℝ)) →
      ‖x.energyMap u - F.radial r‖ ≤ L⁻¹ →
      Graph (x.F.charge.mult fun p => (‖p.2 - L • P‖ : ℂ)) (R.pulse.apply r) k →
      ‖k‖ ≤ L^(1/16 : ℝ) → ‖R.pulse.apply r - v‖ ≤ L^(-3/4 : ℝ) →
      Graph (R.upper.fit.flat.mult fun p => ((p.1 - L*d : ℝ) : ℂ)) v y →
      ‖y‖ ≤ L^(1/4 : ℝ) → |rawMean x.D.energy u / (L*E) - 1| < ε := by
  obtain ⟨K, hK, retain⟩ := newton_retained_pulse R
  filter_upwards [opening_relative_pair x.D.positive hM hε, eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : 0 < (1/4 : ℝ))).eventually_ge_atTop (max 4 (K+3))]
    with L hPair hL₁ hCut
  intro E d P u r v y k hE hFloor hCone hd hu hr hGraph hFace hk hkNorm hClose hy hyNorm
  have hL := zero_lt_one.trans_le hL₁
  obtain ⟨v', y', hv', hy', hResidual⟩ := retain hL r v y k hy hk
  let d' := max d ‖P‖
  have hScalar : |d' - E| ≤ ε*E/4 := by
    have hEpos := (Real.rpow_pos_of_pos hL _).trans_le hFloor
    have h := (abs_max_sub_max_le_max d ‖P‖ E ‖P‖).trans
      (max_le hd (by rw [sub_self, abs_zero]; positivity))
    rwa [max_eq_left hCone] at h
  have hScale : max (L*d) ‖L • P‖ = L*d' := by
    rw [norm_smul, Real.norm_of_nonneg hL.le, mul_max_of_nonneg _ _ hL.le]
  rw [hScale, hr, mul_one] at hResidual
  have hPhys : Graph x.D.energy.operator (x.energyMap.symm v') (x.energyMap.symm y') := by
    apply (transportGraph (sharpReturn_energy_transport x) freqMeas _ _).mpr
    rwa [x.energyMap.apply_symm_apply, x.energyMap.apply_symm_apply]
  refine hPair hE hFloor hScalar hu hGraph ?_ hPhys ?_
  · rw [← x.energyMap.norm_map, map_sub, x.energyMap.apply_symm_apply]
    have hInv : L⁻¹ ≤ L^(-3/4 : ℝ) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
    have hDivision : L^(1/4 : ℝ) / L = L^(-3/4 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hL]
      norm_num
    calc
      _ ≤ ‖x.energyMap u - F.radial r‖ + ‖F.radial r - v'‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ L⁻¹ + (2 * L^(-3/4 : ℝ) + L^(1/4 : ℝ) / L) :=
        add_le_add hFace (hv'.trans (add_le_add
          (mul_le_mul_of_nonneg_left hClose (by norm_num))
          (div_le_div_of_nonneg_right hyNorm hL.le)))
      _ ≤ 4 * L^(-3/4 : ℝ) := by rw [hDivision]; linarith only [hInv]
      _ ≤ L^(1/4 : ℝ) * L^(-3/4 : ℝ) :=
        mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hCut) (Real.rpow_nonneg hL.le _)
      _ = _ := by rw [← Real.rpow_add hL]; norm_num
  · rw [← Complex.coe_smul, ← map_smul, ← map_sub, x.energyMap.symm.norm_map, Complex.coe_smul]
    have hSpatial : L^(1/16 : ℝ) ≤ L^(1/4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
    have hClip : L * L^(-3/4 : ℝ) = L^(1/4 : ℝ) := calc
      _ = L^(1 : ℝ) * L^(-3/4 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hL]; norm_num
    have hConstant : K ≤ K * L^(1/4 : ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.one_le_rpow hL₁ (by norm_num : 0 ≤ (1/4 : ℝ))) hK
    calc
      _ ≤ K + (L * ‖R.pulse.apply r - v‖ + ‖y‖ + ‖k‖) := hResidual
      _ ≤ K + (L * L^(-3/4 : ℝ) + L^(1/4 : ℝ) + L^(1/16 : ℝ)) :=
        add_le_add le_rfl (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hClose hL.le) hyNorm) hkNorm)
      _ ≤ (K+3) * L^(1/4 : ℝ) := by rw [hClip]; linarith only [hSpatial, hConstant]
      _ ≤ L^(1/4 : ℝ) * L^(1/4 : ℝ) :=
        mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hCut) (Real.rpow_nonneg hL.le _)
      _ = _ := by rw [← Real.rpow_add hL]; norm_num

end QG.Scalar.Dynamics.Einstein
