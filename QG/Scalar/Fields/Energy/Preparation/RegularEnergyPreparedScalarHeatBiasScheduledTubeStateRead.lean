import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedConstraintTrace
import QG.Scalar.Geometry.Radial.Evolution.RadialConformalMass

/-! Fixed-radius constraint-state evaluation from the selected Dirichlet data. -/

noncomputable section

open Filter Set
open scoped BoundedContinuousFunction ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Geometry QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry Dirichlet

open private norm_radialPoint_of_pos partialD_axis_eq_deriv
  from QG.Scalar.Geometry.Radial.Evolution.RadialConstraintODE
open private partialD_dilation from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation

set_option maxHeartbeats 750000

private abbrev AuxDirichlet := AuxiliarySlot → ScalarCompletion 6
private abbrev State := ℝ × ℝ × ℝ

private def slotDeriv (q : AuxiliarySlot) (i : Axis) : AuxDirichlet →L[ℝ] BoundedField :=
  dirichletValue 3 ∘L dirichletDeriv 5 i ∘L ContinuousLinearMap.proj q

private def angularDirichlet : AuxDirichlet →L[ℝ] BoundedField :=
  slotDeriv (false, some 1) 1 + slotDeriv (false, some 1) 1 -
    (2 / 3 * kr 1 1 : ℝ) • ∑ i, slotDeriv (false, some i) i

private def scalarDirichlet : AuxDirichlet →L[ℝ] BoundedField :=
  dirichletValue 4 ∘L ContinuousLinearMap.proj (false, none)

private theorem scheduled_eval_norm_le (x : Space3) :
    ‖(BoundedContinuousFunction.evalCLM ℝ x : BoundedField →L[ℝ] ℝ)‖ ≤ 1 := by
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun f => by simpa only [BoundedContinuousFunction.evalCLM_apply, one_mul] using f.norm_coe_le_norm x)

/-- Evaluation of the conformal, radial derivative and angular derivative
inputs to the exact positive-radius state. The first component comes
from the conformal slot prior to taking its fourth root. -/
def regularHeatScheduledTubeDirichletRead (L r : ℝ) : AuxDirichlet →L[ℝ] State :=
  let ev := BoundedContinuousFunction.evalCLM ℝ (L⁻¹ • radialPoint r)
  (ev ∘L scalarDirichlet).prod ((L⁻¹ • (ev ∘L slotDeriv (false, none) 0)).prod
    (L⁻¹ • (ev ∘L angularDirichlet)))

/-- A single operator norm price works at every radius and every active
dilation. It therefore also bounds every coefficient derivative of the
readout of a Dirichlet field. -/
theorem regularHeatScheduledTubeDirichletRead_uniform :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, (1 / 4 : ℝ) ≤ L →
      ∀ r : ℝ, ‖regularHeatScheduledTubeDirichletRead L r‖ ≤ C := by
  refine ⟨max ‖scalarDirichlet‖ (max (4 * ‖slotDeriv (false, none) 0‖) (4 * ‖angularDirichlet‖)),
    (norm_nonneg scalarDirichlet).trans (le_max_left _ _), ?_⟩
  intro L hL r
  let ev : BoundedField →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ (L⁻¹ • radialPoint r)
  have hL₀ : 0 < L := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hL
  have hInv : ‖L⁻¹‖ ≤ 4 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hL₀.le), inv_le_comm₀ hL₀ (by norm_num : (0 : ℝ) < 4)]
    norm_num at hL ⊢
    exact hL
  have hEv (f : AuxDirichlet →L[ℝ] BoundedField) : ‖ev ∘L f‖ ≤ ‖f‖ :=
    (ev.opNorm_comp_le f).trans (mul_le_of_le_one_left (norm_nonneg f) (scheduled_eval_norm_le _))
  have hScale (f : AuxDirichlet →L[ℝ] BoundedField) : ‖L⁻¹ • (ev ∘L f)‖ ≤ 4 * ‖f‖ := by
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    exact mul_le_mul hInv (hEv f) (norm_nonneg (ev ∘L f)) (by norm_num)
  unfold regularHeatScheduledTubeDirichletRead
  simp only [ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  exact max_le_max (hEv _) (max_le_max (hScale _) (hScale _))

/-- Algebraic reconstruction of the conformal trace, its radius
derivative and the conformally weighted angular momentum. -/
def regularHeatScheduledTubeStateFromRead (b : State) : State :=
  let ψ := Real.sqrt (Real.sqrt (1 + b.1))
  (ψ, b.2.1 / (4 * ψ ^ 3), ψ ^ 4 * b.2.2)

/-- The readout recovers the actual radial constraint state when the
auxiliary is represented in the inverse-dilated Dirichlet coordinates. -/
theorem regularHeatScheduledTube_state_from_dirichlet
    {q : Amp} {a : Aux} {ψ : ℝ → ℝ}
    (hs : regularSolve q a ψ) (hScalar : ScalarOnly (toEnergy units q)) (hRad : radialScalar q)
    {L r : ℝ} (hr : 0 < r) (W : AuxDirichlet)
    (hRep : ∀ q x, auxiliarySlot a q x = dirichletValue 4 (W q) (L⁻¹ • x)) :
    let b := regularHeatScheduledTubeDirichletRead L r W
    1 ≤ 1 + b.1 ∧
      regularHeatScheduledTubeStateFromRead b = (ψ r, deriv ψ r, radialAngularMomentum q a ψ r) := by
  intro b
  have hψ₁ : 1 ≤ ψ r := by
    simpa only [norm_radialPoint_of_pos hr] using regularSolve_conformal_ge_one hs (radialPoint r)
  have hψ₀ : 0 < ψ r := zero_lt_one.trans_le hψ₁
  have hAux : ∀ x, (a.1.1 x) = ψ ‖x‖ ^ 4 - 1 := fun x => (hs.2.2.1 x).2.1
  have hb₁ : 1 + b.1 = ψ r ^ 4 := by
    have hRead : b.1 = a.1.1 (radialPoint r) := (hRep (false, none) _).symm
    rw [hRead, hAux, norm_radialPoint_of_pos hr]
    ring
  have hφ : Real.sqrt (Real.sqrt (1 + b.1)) = ψ r := by
    rw [hb₁, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq hψ₀.le]
  let x := radialPoint r
  have hRead (q : AuxiliarySlot) (i : Axis) :
      partialD (auxiliarySlot a q) i x = L⁻¹ * slotDeriv q i W (L⁻¹ • x) := by
    rw [funext (hRep q), partialD_dilation, dirichletValue_partialD]
    rfl
  have hb₂ : b.2.1 = partialD a.1.1 0 x := (hRead (false, none) 0).symm
  have hDer : b.2.1 = 4 * ψ r ^ 3 * deriv ψ r := by
    have hSmooth : ContDiff ℝ 1 a.1.1 := by
      rw [funext hAux]
      exact ((hs.2.2.2.1 1).pow 4).sub contDiff_const
    have he : (fun s => a.1.1 (radialPoint s)) =ᶠ[𝓝 r] fun s => ψ s ^ 4 - 1 := by
      filter_upwards [Ioi_mem_nhds hr] with s hh
      rw [hAux, norm_radialPoint_of_pos hh]
    have h : HasDerivAt (fun s => ψ s ^ 4 - 1) (4 * ψ r ^ 3 * deriv ψ r) r := by
      convert (((regularSolve_positive_radius_ode hs hScalar hRad hr).1.pow 4).sub_const 1) using 1
    rw [hb₂, show x = radialPoint r from rfl,
      partialD_axis_eq_deriv (hSmooth.differentiable one_ne_zero _), he.deriv_eq, h.deriv]
  have hMomentum : ψ r ^ 4 * b.2.2 = radialAngularMomentum q a ψ r := by
    rw [radialAngularMomentum, scalar_momentum_longitudinal _ hScalar]
    have hb : b.2.2 = L⁻¹ * (slotDeriv (false, some 1) 1 W (L⁻¹ • x) +
        slotDeriv (false, some 1) 1 W (L⁻¹ • x) -
        (2 / 3 * kr 1 1) * ∑ i, slotDeriv (false, some i) i W (L⁻¹ • x)) := by
      simp only [b, regularHeatScheduledTubeDirichletRead, ContinuousLinearMap.prod_apply,
        smul_apply, ContinuousLinearMap.comp_apply,
        BoundedContinuousFunction.evalCLM_apply, angularDirichlet, sub_apply,
        add_apply, sum_apply, BoundedContinuousFunction.sub_apply,
        BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply,
        BoundedContinuousFunction.sum_apply, smul_eq_mul, x]
    rw [hb]
    change _ = ψ r ^ 4 * (partialD (auxiliarySlot a (false, some 1)) 1 x +
      partialD (auxiliarySlot a (false, some 1)) 1 x - 2 / 3 * kr 1 1 *
      ∑ i : Axis, partialD (auxiliarySlot a (false, some i)) i x)
    simp only [hRead, ← Finset.mul_sum]
    ring
  refine ⟨hb₁.symm ▸ one_le_pow₀ hψ₁, ?_⟩
  dsimp only [regularHeatScheduledTubeStateFromRead]
  rw [hφ, hDer, mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) (pow_ne_zero _ hψ₀.ne')), hMomentum]

end QG.Scalar.Fields
