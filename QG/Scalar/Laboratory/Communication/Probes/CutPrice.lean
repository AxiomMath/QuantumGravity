import QG.Canonical.AppliedStress

/-! Pointwise finite-cut bounds and their linear applied limit. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Canonical.AppliedStress

set_option autoImplicit false

/-- Retain the finite-cut bound and both estimates on the applied limit
on the common fifth graph. -/
def CutPrice {c : Constants} {x : Realized c} (ρ B M K : ℝ)
    (C : ℕ → fifth x →ₗ[ℂ] x.H.E) : Prop :=
  ∀ v, ∃ z : x.H.E, Tendsto (fun n => C n v) atTop (𝓝 z) ∧
    (∀ n, ‖C n v‖ ≤ M * weight x v) ∧
    (2 ≤ ρ → ‖z‖ ≤ B*ρ^(-3:ℤ)*(1+Real.log ρ)^B*weight x v) ∧
    ∀ y, Graph (x.F.energy.power 3) (x.J.symm v.val) y → ‖z‖ ≤ K * ‖y‖

variable {c : Constants} {x : Realized c} {ρ B M K : ℝ} {C : ℕ → fifth x →ₗ[ℂ] x.H.E}

/-- The pointwise limits of the finite-cut linear maps form a linear row. -/
theorem CutPrice.linear (hc : CutPrice (x := x) ρ B M K C) :
    ∃ L : fifth x →ₗ[ℂ] x.H.E, ∀ v,
      Tendsto (fun n => C n v) atTop (𝓝 (L v)) ∧
      (∀ n, ‖C n v‖ ≤ M * weight x v) ∧
      (2 ≤ ρ → ‖L v‖ ≤ B*ρ^(-3:ℤ)*(1+Real.log ρ)^B*weight x v) ∧
      ∀ y, Graph (x.F.energy.power 3) (x.J.symm v.val) y → ‖L v‖ ≤ K * ‖y‖ := by
  choose z hz using hc
  let L : fifth x →ₗ[ℂ] x.H.E :=
    { toFun := z
      map_add' := fun v w => tendsto_nhds_unique (hz (v + w)).1
        (((hz v).1.add (hz w).1).congr fun n => ((C n).map_add v w).symm)
      map_smul' := fun a v => tendsto_nhds_unique (hz (a • v)).1
        (((hz v).1.const_smul a).congr fun n => ((C n).map_smul a v).symm) }
  exact ⟨L, hz⟩

/-- Larger constants preserve the cut price on the same finite maps. -/
theorem CutPrice.increase (hc : CutPrice (x := x) ρ B M K C)
    {B' M' K' : ℝ} (hB : 0 ≤ B) (hBB' : B ≤ B') (hMM' : M ≤ M') (hKK' : K ≤ K') :
    CutPrice (x := x) ρ B' M' K' C := by
  intro v
  obtain ⟨z, hlim, hcut, hwide, hgraph⟩ := hc v
  have hw : 0 ≤ weight x v := add_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨z, hlim, fun n => (hcut n).trans (mul_le_mul_of_nonneg_right hMM' hw), ?_, ?_⟩
  · intro hρ
    have hρ₁ : 1 ≤ ρ := (by norm_num : (1 : ℝ) ≤ 2).trans hρ
    have hwidth : 0 ≤ ρ^(-3:ℤ) := zpow_nonneg (zero_le_one.trans hρ₁) _
    have hlog : 1 ≤ 1 + Real.log ρ := le_add_of_nonneg_right (Real.log_nonneg hρ₁)
    refine (hwide hρ).trans (mul_le_mul_of_nonneg_right ?_ hw)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hBB' hwidth)
      (Real.rpow_le_rpow_of_exponent_le hlog hBB')
      (Real.rpow_nonneg (zero_le_one.trans hlog) _) (mul_nonneg (hB.trans hBB') hwidth)
  · intro y hy
    exact (hgraph y hy).trans (mul_le_mul_of_nonneg_right hKK' (norm_nonneg y))

end QG.Scalar.Measurements.Laboratory
