import QG.Scalar.Laboratory.Newton.Localizers.NewtonOccupiedSoft
import QG.Scalar.Laboratory.Newton.Localizers.NewtonSoftAction
import QG.Scalar.Laboratory.Newton.Localizers.NewtonSoftConversion

/-! The occupied and conversion factors on a common fitted column. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering
open QG.Scalar.Integration.RegisteredSpeciesCompression QG.Scalar.Integration.RegisteredSpeciesBlocks
open QG.Scalar.Integration.RegisteredSplitting (occupiedProjection)

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096

private theorem soft_tail_rate {T y : ℝ} (hT : 6 ≤ T) (hy : 0 ≤ y)
    (h : y ≤ T^(1/4:ℝ)) :
    2 * (T^10)⁻¹ * y + 4 * (T^5)⁻¹ * y ≤ T⁻¹ := by
  have hT₁ : 1 ≤ T := by linarith
  have hT₀ := zero_lt_one.trans_le hT₁
  have hPow : (T^10)⁻¹ ≤ (T^5)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ hT₁ (by decide))
  have hyT : y ≤ T := h.trans ((Real.rpow_le_rpow_of_exponent_le hT₁
    (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq (Real.rpow_one T))
  calc
    _ ≤ 2 * (T^5)⁻¹ * T + 4 * (T^5)⁻¹ * T := by gcongr
    _ = 6 * (T^4)⁻¹ := by field_simp; ring
    _ ≤ T^3 * (T^4)⁻¹ := mul_le_mul_of_nonneg_right
      (hT.trans (le_self_pow₀ hT₁ (by decide : 3 ≠ 0))) (by positivity)
    _ = T⁻¹ := by field_simp

/-- The last three operations of the registered outer word, in their
physical order. The same compact margin works on every incident column
at the opening and on either endpoint of a signed wait. -/
theorem newton_soft_tail {c : Constants} (W : Canonical.RadialDelay.Windows) (start : ℝ)
    (Sa Ss R : Unitary completedHilbert completedHilbert)
    (hSa : let P := occupiedProjection c W start; ∀ u, Sa u - u = P (Sa (P u) - P u))
    (hSs : let P := occupiedProjection c W start; ∀ u, Ss u - u = P (Ss (P u) - P u))
    {D : PairDyads} {s : Schedule} {stage : ℕ → ℕ} {a : ℝ} {ha : 0 < a}
    {L : ℕ → Op completedHilbert} {B : ℝ} {first : ℕ}
    (hR : Installed D c s stage ha L B first R) (hB : 0 < B)
    (hL : NewtonSoftPosition c first L) :
    NewtonSoftAction c completedSectors ((Sa.trans Ss).symm.trans R.symm) := by
  intro P hP hc
  obtain ⟨_,_,C,_,r,hr,range⟩ := newton_energy_range hP hc
  obtain ⟨ρ,hρ,occupied⟩ := newton_occupied_soft c W start Sa Ss hSa hSs hP hc
  refine ⟨min r ρ,lt_min hr hρ,?_⟩
  filter_upwards [occupied,newton_soft_conversion hR hB hL C,eventually_ge_atTop (6:ℝ)]
    with T hOcc hConv hT
  intro p hp f hE hNear hf hw h₁₇ v hv u
  obtain ⟨z,hz,hzN⟩ := hv
  have hC := (range p hp hE (le_min_iff.mp hNear).1).2
  have h₁ := hOcc p hp hE (le_min_iff.mp hNear).2 hf hw h₁₇ hz
  have h₂ := hConv hf hw hE hC h₁₇ hz
  let V := (Sa.trans Ss).symm.trans R.symm
  have hV : ‖V u - u‖ ≤ T⁻¹ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (R.symm u) _).trans ?_
    change ‖R.symm (Sa.symm (Ss.symm u)) - R.symm u‖ + _ ≤ _
    rw [← map_sub, R.symm.norm_map]
    exact (add_le_add h₁ h₂).trans (soft_tail_rate hT (norm_nonneg _) hzN)
  refine ⟨hV,?_⟩
  change ‖V.symm u - u‖ ≤ T⁻¹
  rw [← V.norm_map, map_sub, V.apply_symm_apply, norm_sub_rev]
  exact hV

end QG.Scalar.Laboratory
