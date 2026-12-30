import QG.Scalar.Integration.Placement.RegisteredFixedFloor
import QG.Scalar.Integration.Placement.Principal
import QG.Scalar.Integration.Placement.RelativeOrders
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs

/-! Pass the uniform pre-registration floor to the actual chronological
inverse. The incoming vector is dilated on the original Fock space
before the particle inverse. The bound is uniform for L at least one. -/

noncomputable section
open Filter Set MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Integration.RegisteredHead

open ScalarModel ScalarModel.BH Boson Fields Witness QG.Approximation Recognition QG.Spectral
open QG.Canonical.BindingRanges
open QG.Scalar.Binding (radiusCalibration)
open private graphBound_apply from QG.Scalar.Integration.Placement.RelativeOrders

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096

variable {c : Constants} {axes : WeightedAxes} {m : ℕ → ℕ}
    {F : FactorFamily (elementaryBoundary c)} {p : CutPlan F.finalLaws axes m}
    {o : OperatingData completedHilbert} {C τ : ℝ} {j : ℕ}
    {R : RegisteredMovingReserve F p o j C τ}

/-- The fixed term in the response and the argument for the varying term. -/
def Chronological (D : R.BindingData) (K : ℝ) : Prop :=
  ∀ {L : ℝ}, 1 ≤ L → ∀ {v y : completedHilbert.E},
    Graph ((completedSectors.fock c.hbar).energy.power (23/15)) v y →
      let u : completedHilbert.E := completedSectors.scaling L v
      let a : completedHilbert.E := F.binding.map.symm (F.placement.map.symm
        (F.regular.map.symm (F.particle.map.symm u)))
      let head : completedHilbert.E := D.marker.fixed a
      let rest : completedHilbert.E := F.emission.map.symm
        (F.occupied.map.symm (F.clockRotation.map (a-head)))
      (finalCut F p o).J.symm u = head + rest ∧ Mixed c head (K*‖y‖)

/-- The order that matters here is on the field, before the spectral
map. All four late factors and both registrations can still vary. -/
theorem uniform (P : PrincipalFactors c)
    (hp : PowerOrderOn (completedSectors.fock c.hbar).energy P.field.map.symm
      univ (23/15) (23/15)) :
    ∃ K > (0 : ℝ), ∀ᶠ j in atTop, ∀ (B T X Y : FactorMap (elementaryBoundary c))
      {axes : WeightedAxes} {m : ℕ → ℕ}
      {p : CutPlan (P.extend B T X Y).finalLaws axes m}
      {o : OperatingData completedHilbert} {C τ : ℝ}
      {R : RegisteredMovingReserve (P.extend B T X Y) p o j C τ}
      (D : R.BindingData), Chronological D K := by
  obtain ⟨K, hK, hf⟩ := eventually_floor c
  obtain ⟨A, hA, h⟩ := hp
  have hA' := zero_lt_one.trans_le (le_max_left (1:ℝ) A)
  refine ⟨K * max 1 A, mul_pos hK hA', hf.mono ?_⟩
  intro j hj B T X Y axes m p o C τ R D L hL v y hy u a head rest
  have hscale : (completedSectors.fock c.hbar).energy.graphBound (23/15) u ‖y‖ := by
    simpa only [max_eq_left (inv_le_one_of_one_le₀ hL), Real.one_rpow, one_mul] using
      sharpReturn_scaling_power c completedSectors (zero_lt_one.trans_le hL)
        (by norm_num : (0:ℝ) ≤ 23/15) hy
  obtain ⟨z, hz, hb⟩ := graphBound_apply hA h (mem_univ _) hscale
  refine ⟨split D u, (hj D hz).mono ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) hK.le

end QG.Scalar.Integration.RegisteredHead
