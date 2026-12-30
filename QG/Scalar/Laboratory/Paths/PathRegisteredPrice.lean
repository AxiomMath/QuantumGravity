import QG.Scalar.BlackHoles.Binding.PrivateRegisters.SharpPriceAssembly
import QG.Scalar.Laboratory.Paths.PathControlledGate
import QG.Scalar.Integration.Emission.RegisteredSignedWait

/-! The cut prices used by the physical path experiment. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson
open private spectralMoment_le_of_operatorCore from QG.Scalar.BlackHoles.Binding.PrivateRegisters.SharpPriceAssembly

variable {c : Constants} {x : Realized c}

/-- The upper row in the operator-domain test, in the common mass units. -/
def PathUpperCore (x : Realized c) : Prop :=
  ∃ C > (0 : ℝ), ∀ v : x.H.E, v ∈ x.F.energy.operator.domain →
    (∫⁻ u, ENNReal.ofReal (u/c.mass) ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal C * kineticMean x v id

/-- Extend from the ordinary operator domain and cancel the common unit
on both extended integrals, including vectors of infinite energy. -/
theorem PathUpperCore.form (h : PathUpperCore x) :
    ∃ C ≥ (0 : ℝ), ∀ v : x.H.E, (∫⁻ u, ENNReal.ofReal u ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal C * (∫⁻ u, ENNReal.ofReal u ∂x.F.energy.law v) := by
  obtain ⟨C, hC, bound⟩ := h
  let f := fun u : ℝ => u / c.mass
  have hf : Measurable f := measurable_id.div_const _
  have hm : 0 < c.mass⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity))
  have unit (μ : Measure ℝ) :
      (∫⁻ u, ENNReal.ofReal (u / c.mass) ∂μ) =
        ENNReal.ofReal c.mass⁻¹ * (∫⁻ u, ENNReal.ofReal u ∂μ) := by
    simp_rw [div_eq_inv_mul, ENNReal.ofReal_mul hm.le]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  refine ⟨C, hC.le, fun v => ?_⟩
  have hprice := spectralMoment_le_of_operatorCore x.F.energy x.D.energy
    (unitaryOp x.J) hf hf hC bound v
  change (∫⁻ u, ENNReal.ofReal (u/c.mass) ∂x.D.energy.law (x.J v)) ≤
    ENNReal.ofReal C * (∫⁻ u, ENNReal.ofReal (u/c.mass) ∂x.F.energy.law v) at hprice
  rw [unit, unit, mul_left_comm] at hprice
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hm).ne'
    ENNReal.ofReal_ne_top).mp hprice

/-- The inverse at output one half and the upper row suffice for the whole gate at the
registered cut. -/
theorem gateLimits_of_registered_value {f : Factors x} (hf : Assigned x f)
    (orders : QG.Scalar.Integration.RegisteredCutOrders x) (w : Field x)
    (S : Sectors x.H) (A : Shear c) (b : WhiteBasis) (hc : x.θ.boundary = A.boundary S b)
    (upper : PathUpperCore x)
    (value : ∀ l : Layout, ∀ᶠ r : ℝ in 𝓝[>] 0, PathControlledValue w S l r) :
    ∀ l : Layout, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ R : Reset l r c, Canonical.Gate.GateLimit w R := by
  have hs : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hc]
    rfl
  obtain ⟨C, hC, form⟩ := upper.form
  exact gateLimits_of_controlledValue hf w S A b hc hs hC form
    (orders.inverse (1/2) (by norm_num)) value

end QG.Scalar.Laboratory
