import QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum

/-! Removal of the scalar and triangular radial integration constants on one cut. -/

noncomputable section

open Filter Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped Topology Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedHighPolarJ from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum

set_option autoImplicit false

/-- A zero derivative on a half-open cut and a zero right limit determine
the function at every positive radius, including the outer endpoint. -/
theorem seedMaster_cut_zero {R : ℝ} {f : ℝ → ℝ}
    (hd : ∀ r ∈ Ioc 0 R, HasDerivAt f 0 r)
    (ht : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∀ r ∈ Ioc 0 R, f r = 0 := by
  intro r hr
  have hEq : f =ᶠ[𝓝[>] (0 : ℝ)] fun _ => f r := by
    filter_upwards [Ioo_mem_nhdsGT hr.1] with s hs
    have hc : ContinuousOn f (Icc s r) := fun u hu =>
      (hd u ⟨hs.1.trans_le hu.1,hu.2.trans hr.2⟩).continuousAt.continuousWithinAt
    obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hs.2 hc
      (fun u hu => hd u ⟨hs.1.trans hu.1,hu.2.le.trans hr.2⟩)
    have hh := (eq_div_iff (sub_ne_zero.mpr hs.2.ne')).mp he
    exact (sub_eq_zero.mp (hh.symm.trans (zero_mul _))).symm
  exact tendsto_nhds_unique tendsto_const_nhds (ht.congr' hEq)

/-- The first component of the polar defect is constant. Once it vanishes
the second component is constant as well, even for the singular J. -/
theorem SeedDiamondRawInputs.seedMaster_cut_defect_zero
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {z : Label} {τ b : ℝ} (E : SeedDiamondRawInputs e z τ b)
    {u R : ℝ} {F : ℝ → Duo}
    (hd : ∀ r ∈ Ioc 0 R, HasDerivAt F (-((seedHighPolarJ E (u,r))ᵀ *ᵥ F r)) r)
    (ht : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∀ r ∈ Ioc 0 R, F r = 0 := by
  have h₀ : ∀ r ∈ Ioc 0 R, F r 0 = 0 := by
    refine seedMaster_cut_zero (f := fun r => F r 0) (fun r hr => ?_)
      (tendsto_pi_nhds.mp ht 0)
    apply (hasDerivAt_pi.mp (hd r hr) 0).congr_deriv
    simp [seedHighPolarJ]
  have h₁ : ∀ r ∈ Ioc 0 R, F r 1 = 0 := by
    refine seedMaster_cut_zero (f := fun r => F r 1) (fun r hr => ?_)
      (tendsto_pi_nhds.mp ht 1)
    apply (hasDerivAt_pi.mp (hd r hr) 1).congr_deriv
    simp [seedHighPolarJ,h₀ r hr]
  intro r hr
  funext i
  fin_cases i
  · exact h₀ r hr
  · exact h₁ r hr

end QG.Scalar.Laboratory
