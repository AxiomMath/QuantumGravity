import QG.Scalar.Dynamics.Einstein.MarkedWords.ReturnPower
import QG.Scalar.Dynamics.Einstein.MarkedWords.GroupCorrection

/-! Only the changed component of the inverse needs an approximation.
The identity component is covered by the retained tests themselves. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {C R₀ : ℝ}
    {patch : SpinShellObservable (ResponseRetainedRow → Prop)}

/-- `sp:II:letters`, shifts and the wait before binding. The threshold for a norm error can
depend on its required order. -/
def ResponseInverseCorrection (x : Realized c) (S : Sectors x.H) (C R₀ : ℝ)
    (patch : SpinShellObservable (ResponseRetainedRow → Prop)) : Prop :=
  ∃ D ≥ (1 : ℝ), ∀ N ≥ (0 : ℝ), ∀ᶠ j : ℕ in atTop,
    ∀ v, ResponseRetainedInput (x := x) S C R₀ patch j v →
      ∃ z : x.H.E,
        (∀ n, ∀ᵐ k ∂volume, S.wave n z k ≠ 0 → ResponsePropagationShell c D (r j) k) ∧
        ‖(x.J.trans x.energyMap).symm v - v - z‖ ≤ r j ^ (-N) * ‖v‖

theorem ResponseInverseCorrection.raised (h : ResponseInverseCorrection x S C R₀ patch)
    (hC : 1 ≤ C) (hR₀ : Real.exp 1 ≤ R₀) : ResponseRaisedInverse x S C R₀ patch := by
  obtain ⟨D,hD,compare⟩ := h
  obtain ⟨F,hF,combine⟩ := response_group_correction (x := x) S hC hD
  refine ⟨F,hF,fun a ha => ?_⟩
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (compare (a+2) (by positivity))
  let B := max 2 (r J ^ (a+2))
  have hB : 2 ≤ B := le_max_left _ _
  refine ⟨B,(by norm_num : (0:ℝ) ≤ 2).trans hB,?_⟩
  intro j v hv
  have hr : 0 < r j := by unfold r; positivity
  have hpow : r j ^ (-a-2) = (r j ^ (a+2))⁻¹ := by
    rw [show -a-2 = -(a+2) by ring,Real.rpow_neg hr.le]
  by_cases hj : J ≤ j
  · obtain ⟨z,hz,he⟩ := hJ j hj v hv
    obtain ⟨y,hy,hs,hErr⟩ := combine hR₀ patch j (x.J.trans x.energyMap).symm v z hv hz
    refine ⟨y,hy,hs,hErr.trans ?_⟩
    rw [mul_assoc,show -a-2 = -(a+2) by ring]
    exact mul_le_mul hB he (norm_nonneg _) (by linarith only [hB])
  · refine ⟨0,by simp,?_,?_⟩
    · intro n
      have hz : S.wave n (0 : x.H.E) =ᵐ[volume] 0 := by simpa using S.wave_smul n (0 : ℂ) v
      filter_upwards [hz] with k hk hk'
      exact (hk' hk).elim
    · have hR : r j ≤ r J := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_of_not_ge hj)
      have hprice : r j^(a+2) ≤ B :=
        (Real.rpow_le_rpow hr.le hR (by positivity)).trans (le_max_right _ _)
      rw [sub_zero,LinearIsometryEquiv.norm_map,hpow,← div_eq_mul_inv]
      exact le_mul_of_one_le_left (norm_nonneg _)
        ((one_le_div (Real.rpow_pos_of_pos hr _)).mpr hprice)

end QG.Scalar.Fields
