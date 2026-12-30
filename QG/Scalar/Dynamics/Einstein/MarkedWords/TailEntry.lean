import QG.Scalar.Integration.Placement.RelativeOrders
import QG.Scalar.Scattering.RadialRegistration

noncomputable section

open MeasureTheory Set
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

open private graphBound_apply from QG.Scalar.Integration.Placement.RelativeOrders

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The incident high-energy floor pays the lower power estimate before
the inverse placement, which then retains that estimate and the full higher graph. -/
theorem tail_entry_orders {c : Constants} {V : Unitary completedHilbert completedHilbert}
    (hV : ∀ p : ℝ, 0 < p → PowerOrderOn (base c).F.energy V.symm univ p p) :
    let E := (base c).F.energy
    ∃ C ≥ (1 : ℝ), ∀ {δ L : ℝ}, 0 < δ → 1 ≤ L → ∀ {v y : completedHilbert.E},
      (∀ᵐ r ∂E.law v, L^δ ≤ r) → Graph (E.power (46/15)) v y →
      E.graphBound (46/15) (V.symm v) (C*‖y‖) ∧
        E.graphBound (23/15) (V.symm v) (C*(L^(-(δ*(23/15)))*‖y‖)) ∧
        ‖V.symm v‖ ≤ L^(-(δ*(46/15)))*‖y‖ := by
  intro E
  obtain ⟨A, _, hTop⟩ := hV (46/15) (by norm_num)
  obtain ⟨B, hB, hLow⟩ := hV (23/15) (by norm_num)
  let C := max 1 (max A B)
  have hA' : A ≤ C := (le_max_left A B).trans (le_max_right ..)
  have hB' : B ≤ C := (le_max_right A B).trans (le_max_right ..)
  refine ⟨C, le_max_left .., ?_⟩
  intro δ L _ hL v y hBand hy
  have hL₀ := zero_lt_one.trans_le hL
  have hFloor : 0 < L^δ := Real.rpow_pos_of_pos hL₀ _
  have hTail (q : ℝ) (hq : q ≤ 46/15) : E.graphBound q v (L^(δ*(q-46/15))*‖y‖) := by
    rw [Real.rpow_mul hL₀.le]
    apply graphOfDomination (powerMeas q) (powerMeas (46/15)) hy (Real.rpow_nonneg hFloor.le _)
    filter_upwards [hBand] with r hr
    have hBaseBound : L^δ ≤ 1+r := hr.trans (le_add_of_nonneg_left zero_le_one)
    have hBase := hFloor.trans_le hBaseBound
    simp only [powerSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hBase.le _)]
    calc
      _ = (1+r)^(q-46/15)*(1+r)^(46/15 : ℝ) := by
        rw [← Real.rpow_add hBase, sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hFloor hBaseBound (sub_nonpos.mpr hq))
        (Real.rpow_nonneg hBase.le _)
  have hSmall := hTail (23/15) (by norm_num)
  rw [show δ*((23/15 : ℝ)-46/15) = -(δ*(23/15)) by ring] at hSmall
  obtain ⟨a, ha, haN⟩ := hTop v (mem_univ v) y hy
  obtain ⟨b, hb, hbN⟩ := graphBound_apply hB hLow (mem_univ v) hSmall
  refine ⟨⟨a, ha, haN.trans (mul_le_mul_of_nonneg_right hA' (norm_nonneg _))⟩,
    ⟨b, hb, hbN.trans (mul_le_mul_of_nonneg_right hB' (by positivity))⟩, ?_⟩
  obtain ⟨w, hw, hwN⟩ := hTail 0 (by norm_num)
  rw [V.symm.norm_map]
  have hEq := (powerZero E v w).mp hw
  subst w
  rw [show δ*(0-46/15) = -(δ*(46/15)) by ring] at hwN
  exact hwN

end QG.Scalar.Dynamics.Radiation
