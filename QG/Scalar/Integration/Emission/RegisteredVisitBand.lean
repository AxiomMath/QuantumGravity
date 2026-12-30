import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalVisitDates

/-! A common mass threshold for the rate bands at registered visits. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (Opening)
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission

open QG.Scalar.Microscopic.PhysicalCutCenter QG.Scalar.Microscopic.PhysicalShiftedWindow
open QG.Scalar.Microscopic.MainMassReference QG.Scalar.Microscopic.MainMassFlight

set_option autoImplicit false

/-- The same mass threshold supplies the required band for every fitted design. -/
theorem exists_visit_rateBand (S : CompactDesign) (F : Barrier) :
    ∃ Mmin : ℝ, ∀ {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
      {J : ℝ} {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}
      (P : Opening B s), Mmin ≤ s.2.1 → VisitDesignFit S P →
      IdleLaw.mass s P.initial ≤ 2 * s.2.1 →
      Nonempty (RateBand (mainMassRate P.d F) (P.d.x₀ + S.margin)
        (IdleLaw.mass s P.initial / s.2.1)) := by
  obtain ⟨_, _, _, _, _, hband⟩ := uniformRateBand F S.modes S.rateLower
    S.frequencyLower S.frequencyUpper S.modeCount S.bandwidth S.xLower 2
    S.rateLower_pos S.frequencyLower_pos (S.frequencyLower_pos.trans_le S.frequency_order)
    S.modeCount_nonneg S.bandwidth_pos S.xLower_pos S.xLower_le
  obtain ⟨Mlog, hlog⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (2 * (2 * Real.pi) / S.bandwidth)))
  refine ⟨max 1 Mlog, ?_⟩
  intro c x w f J B s P hM hfit hentry
  have hpos := zero_lt_one.trans_le ((le_max_left _ _).trans hM)
  have hlog' := hlog _ ((le_max_right _ _).trans hM)
  have hlog₁ := (le_max_left _ _).trans hlog'
  have hL₁ : 1 ≤ length₂ s := one_le_pow₀ hlog₁
  have hL := zero_lt_one.trans_le hL₁
  have hgrid : 2 * (2 * Real.pi / length₂ s) ≤ S.bandwidth := by
    have h := (div_le_iff₀ S.bandwidth_pos).mp ((le_max_right _ _).trans hlog')
    have hlogL : Real.log s.2.1 ≤ length₂ s := le_self_pow₀ hlog₁ (by decide)
    rw [← mul_div_assoc, div_le_iff₀ hL]
    exact h.trans (by rw [mul_comm S.bandwidth]; exact
      mul_le_mul_of_nonneg_right hlogL S.bandwidth_pos.le)
  have hlo : S.xLower ≤ P.d.x₀ + S.margin := hfit.x₀.trans (le_add_of_nonneg_right S.margin_pos.le)
  have hord : P.d.x₀ + S.margin ≤ IdleLaw.mass s P.initial / s.2.1 := by
    linarith only [hfit.entryMargin, S.margin_pos]
  obtain ⟨flight, _⟩ := hband P.d hpos hL₁ hfit.rateLower hfit.low hfit.high hfit.modeCount
    hfit.modes hfit.bandwidth hgrid hlo hord ((div_le_iff₀ hpos).mpr hentry)
  exact ⟨flight⟩

end QG.Scalar.Integration.RegisteredEmission
