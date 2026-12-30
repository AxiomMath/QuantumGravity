import QG.Scalar.Laboratory.Newton.Shear.NewtonShearPhysical
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitBoundedShear

/-! Order-two limits of the physical shear on broad entries. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open QG.Scalar.Geometry (xNorm_eq_of_ae)
open QG.Scalar.Laboratory (newtonStrongCentre newton_shear_physical newton_shear_stable)

set_option autoImplicit false

/-- The actual kick has the uncut strong centre of the limiting energy. -/
theorem orbit_shear_limit {c : Constants} (A : Shear c)
    {L : ℕ → ℝ} {x : ℕ → Amp} {v : Amp}
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n)
    (hx : BroadEntry c L (fun _ => 1) x) (hv : X 2 v)
    (hLimit : Tendsto (fun n => xNorm 2 (toEnergy c (x n) - v)) atTop (𝓝 0)) :
    Tendsto (fun n => xNorm 2 (toEnergy c (scaleKickCentre A (L n) (x n)) -
      newtonStrongCentre c v)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun _ => ha.trans_le (Real.sqrt_nonneg _), ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hStable⟩ := newton_shear_stable c A.cut hv (half_pos hε)
  filter_upwards [hL.eventually hStable, (tendsto_order.1 hLimit).2 δ hδ] with n hAt hNear
  obtain ⟨hInput, _, hEq⟩ :=
    newton_shear_physical A (hl n) (hx.input.valid n) (hx.input.weighted n)
  rw [scaleKickCentre, dite_eq_left (hl n)]
  exact ((xNorm_eq_of_ae 2 (hEq.sub EventuallyEq.rfl)).trans_le
    (hAt hInput hNear.le)).trans_lt (half_lt_self hε)

/-- The strong centre of the limiting undo gives the order-two particle limit. -/
theorem orbit_unshear_limit {c : Constants} (A : Shear c)
    {L : ℕ → ℝ} {x : ℕ → Amp} {v : Amp}
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n)
    (hx : BroadEntry c L (fun _ => 1) x) (hv : X 2 v)
    (hLimit : Tendsto (fun n => xNorm 2 (toEnergy c (responseUndo A (L n) (x n)) - v))
      atTop (𝓝 0)) :
    Tendsto (fun n => xNorm 2 (toEnergy c (x n) - newtonStrongCentre c v)) atTop (𝓝 0) := by
  refine (orbit_shear_limit A hL hl (orbit_bounded_undo A hL hl hx) hv hLimit).congr ?_
  intro n
  rw [scale_kick_undo A (hl n) (hx.input.valid n)]

end QG.Scalar.Dynamics.Einstein
