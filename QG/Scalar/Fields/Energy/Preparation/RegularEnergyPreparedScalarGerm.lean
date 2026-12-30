import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedGraphOverlap
import QG.Scalar.Geometry.MassVariation.MassRaySelectedScalarComparison

/-! The actual scalar selected germ enters the common prepared uniqueness ball. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open ScalarModel.BH (units)

set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem regularEnergyPreparedScalar_affine (A : Continuation g J) (t : ℝ)
    {w : Amp} (hw : ScalarOnly w) (τ : ℝ) : ScalarOnly (A.y t + τ • w) := by
  filter_upwards [(A.lift t).1,hw] with k hy hw
  intro i j
  simp only [Pi.add_apply, Pi.smul_apply, hy i j, hw i j, smul_zero, add_zero]

/-- The complete selected scalar increment tends to zero in the order-six
norm on every normalized scalar direction, with the physical Dirichlet
representatives of all eight slots. -/
theorem regularEnergyPreparedScalar_smallIncrement
    (A : Continuation g J) (t : ℝ) {d : ℝ} {B : ℕ → ℝ}
    (hd : 0 < d) (chart : onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    {w : Amp} (hw : SmoothEnergy w) (hScalar : ScalarOnly w) (hNorm : xNorm 6 w ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), ∃ v : AuxiliarySlot → ScalarCompletion 6, ‖v‖ < ε ∧
      phaseSixAuxiliary (A.a t) (coordinates 6 (A.y t + τ • w) - coordinates 6 (A.y t),v) =
        A.solve t (A.y t + τ • w) := by
  obtain ⟨U,hU,hRep,_,_,_⟩ := continuation_selected_scalar_entrance
    A t w hw hNorm hd chart (fun τ _ => regularEnergyPreparedScalar_affine A t hScalar τ)
  have hAtCentre := mem_of_mem_nhds hRep
  have hBase (q : AuxiliarySlot) (x : Space3) :
      dirichletValue 4 (U 0 q) x = auxiliarySlot (A.a t) q x := by
    simpa only [zero_smul, add_zero, chart.1] using hAtCentre q x
  let v := fun τ => U τ - U 0
  have hv : ContinuousAt v 0 := hU.continuousAt.sub continuousAt_const
  have hSmall : ∀ᶠ τ in 𝓝 (0 : ℝ), ‖v τ‖ < ε := by
    have h := hv.eventually (ball_mem_nhds (v 0) hε)
    have hzero : v 0 = 0 := sub_self _
    simpa only [mem_ball, hzero, dist_zero_right] using h
  filter_upwards [hRep,hSmall] with τ hτ hSmall
  refine ⟨v τ,hSmall,?_⟩
  have hSlot (q : AuxiliarySlot) :
      auxiliarySlot (phaseSixAuxiliary (A.a t)
        (coordinates 6 (A.y t + τ • w) - coordinates 6 (A.y t),v τ)) q =
        auxiliarySlot (A.solve t (A.y t + τ • w)) q := by
    rw [phaseSixAuxiliary_slot, nativeAuxiliaryIncrement_slot]
    funext x
    simp only [v, Pi.sub_apply, map_sub, BoundedContinuousFunction.coe_sub, Pi.add_apply,
      hτ q x, hBase q x]
    abel
  exact Prod.ext (Prod.ext (hSlot (false, none)) (funext fun i => hSlot (false, some i)))
    (Prod.ext (hSlot (true, none)) (funext fun i => hSlot (true, some i)))

/-- A single lift on the bounded orbit agrees near the centre of every
applicable prepared scalar ray with the original transported selected
solver. The entered ray can have any finite order-six norm. The local
parameter interval may depend on the ray. -/
theorem regularEnergyPreparedScalar_gluedSolver
    (A : Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    {d : ℝ} {B : ℕ → ℝ} (hd : 0 < d) (chart : onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    (hNonzero : 0 < xNorm 6 (A.y t)) (T : ℝ) :
    ∃ lift : Amp → Aux, ∀ (x : Space3), ‖x‖ ≤ T →
      ∀ (w : Amp), SmoothEnergy w → ScalarOnly w →
        ∀ y : ℝ → Amp,
          (∀ᶠ τ in 𝓝 (0 : ℝ), DS.translate x (y τ) = A.y t + τ • w) →
          ∀ᶠ τ in 𝓝 (0 : ℝ), lift (y τ) = shiftAuxFields x (A.solve t (DS.translate x (y τ))) := by
  obtain ⟨e,he,ε,hε,_,lift,_,_,hLift⟩ :=
    regularEnergyPrepared_stationaryGraph_glue A t hC hd chart hNonzero T 4 (by decide)
  refine ⟨lift,fun x hx w hw hs y hRay => ?_⟩
  let M := max 1 (xNorm 6 w)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let w' := M⁻¹ • w
  have hw' : SmoothEnergy w' := fun n => x_smul _ (hw n)
  have hs' : ScalarOnly w' := by
    filter_upwards [hs] with k hk
    intro i j
    simp only [w', Pi.smul_apply, hk i j, smul_zero]
  have hNorm' : xNorm 6 w' ≤ 1 := by
    rw [show w' = M⁻¹ • w from rfl, xNorm_smul _ (hw 6), abs_of_pos (inv_pos.mpr hM),
      ← div_eq_inv_mul, div_le_iff₀ hM, one_mul]
    exact le_max_right _ _
  have hRescale (τ : ℝ) : (τ * M) • w' = τ • w := by
    rw [show w' = M⁻¹ • w from rfl, smul_smul, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
  have hTime : Tendsto (fun τ : ℝ => τ * M) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun τ : ℝ => τ * M) 0 := continuousAt_id.mul continuousAt_const
    have h' : Tendsto (fun τ : ℝ => τ * M) (𝓝 0) (𝓝 (0 * M)) := h.tendsto
    simpa only [zero_mul] using h'
  have hSmall := hTime.eventually (regularEnergyPreparedScalar_smallIncrement A t hd chart hw' hs' hNorm' hε)
  have hFree : ∀ᶠ τ in 𝓝 (0 : ℝ), xNorm 6 (A.y t + τ • w - A.y t) < e := by
    have hContinuous : ContinuousAt (fun τ : ℝ => |τ| * xNorm 6 w) 0 :=
      continuous_abs.continuousAt.mul continuousAt_const
    have hzero : |(0 : ℝ)| * xNorm 6 w < e := by simpa only [abs_zero, zero_mul] using he
    filter_upwards [hContinuous.eventually_lt_const hzero] with τ hτ
    simpa only [add_comm (A.y t), add_sub_cancel_right, xNorm_smul τ (hw 6)] using hτ
  filter_upwards [hRay,hSmall,hFree] with τ hτ hv hNear
  rw [hRescale τ] at hv
  have hSmooth : SmoothEnergy (y τ) := by
    have ht : SmoothEnergy (DS.translate (-x) (A.y t + τ • w)) :=
      smoothEnergy_translate (fun n => x_add ((A.lift t).2.1 n) (x_smul τ (hw n))) (-x)
    rw [← hτ, QG.Canonical.BH.FractionSymbol.translate_add, neg_add_cancel] at ht
    simpa only [show DS.translate 0 (y τ) = y τ from by
      funext k i
      simp [DS.translate, cis]] using ht
  rw [← hτ] at hv hNear
  exact (hLift (y τ) hSmooth x hx hNear).2.mp hv

end QG.Scalar.Fields
