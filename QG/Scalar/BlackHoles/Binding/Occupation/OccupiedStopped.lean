import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedTrim
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate

/-! The guarded stopped optical column in the signed old release line. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical
open QG.Canonical.ReleasedColumn
open scoped Classical ComplexConjugate

namespace QG.Scalar.Binding.OccupiedStopped

private theorem stopped_apply_norm_le {c : Constants} {x : Realized c} {F : Barrier}
    {D : Aperture.Family F} {l : Tag} {H : Harmonics} {L : QG.Canonical.BH.Labelled D l}
    {e : ℝ} {U : FourCurrents x e (centre l)} {s : Schedule} {b : Aperture.Travel D s}
    {y : Aperture.Optics b l} {R : ℝ} {g : Wave} {rc : Recoil x R l}
    {A : Row H L U y g rc} {displacement : Amp} (G : PromptFlight A displacement)
    (ports : Unitary x.H U.ports) (u : ℝ) (v : x.H.E) :
    ‖G.stopped ports u v‖ ≤ ‖v‖ := by
  let P := G.number.number.P (Iic (r l.1 ^ (17 / 8 : ℝ)))
  let cut := A.band.split.left.pull P
  let D₀ := A.band.split.left.pull (unitaryOp (x.F.D displacement))
  let z := A.band.enter (ports v)
  have hP : IsStarProjection P := by
    refine ⟨?_, G.number.number.symm _ measurableSet_Iic⟩
    change P * P = P
    unfold P
    rw [← G.number.number.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hc : ‖cut‖ ≤ 1 := (QG.Witness.pullNorm _ _).trans (hP.norm_le _)
  have hd : ‖D₀‖ ≤ 1 := (QG.Witness.pullNorm _ _).trans
    (x.F.D displacement).toLinearIsometry.norm_toContinuousLinearMap_le
  change ‖G.free u (A.phase u • G.propagate u (cut (D₀ z)))‖ ≤ ‖v‖
  rw [LinearIsometryEquiv.norm_map, norm_smul, A.phaseUnit u, one_mul, LinearIsometry.norm_map]
  calc
    _ ≤ ‖D₀ z‖ := by simpa only [one_mul] using cut.le_of_opNorm_le hc (D₀ z)
    _ ≤ ‖z‖ := by simpa only [one_mul] using D₀.le_of_opNorm_le hd z
    _ = ‖v‖ := by simp only [z, LinearIsometryEquiv.norm_map]

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    (I : QG.Canonical.BH.Inputs B)

/-- The row supplier has exactly the type used by `WorkingRelease.stoppedRows`. -/
abbrev StoppedRows :=
  ∀ j (hr : 0 < r j) (q : Front.Fine) (X : Space3)
      (hl : QG.Canonical.BH.valid B.clock.s (atAge q 0 0 X)),
    let l := atAge q 0 0 X
    PromptFlight (I.released.row (r j) hr l hl q.2.2)
      (promptWave l (QG.Canonical.BH.Front.pulse I.profile l q.2.2) B.H)

abbrev Carrier (j : ℕ) :=
  Lp x.H.E 2 ((I.released.placement (r j)).labelMeasure.prod
    (volume : Measure (ℝ × Space3)))

variable (rows : StoppedRows I) (j : ℕ) (hj : B.clock.s.floor ≤ j) (hr : 0 < r j)
    (side : Bool)

private def fibre (e : ReleaseIndex) : Op x.H :=
  let u := e.2.1
  let X := e.2.2
  let l := atAge e.1 0 0 X
  let P := I.released.placement (r j)
  if hl : l.1 = j ∧ QG.Canonical.BH.valid B.clock.s l ∧
      total l ∈ Icc (r j / 4) (4 * r j) ∧ M l ∈ Icc (r j / 4) (4 * r j) then
    let G := rows j hr e.1 X hl.2.1
    (P.travel j).regroup.toContinuousLinearMap.comp
      (P.residual.right.pull (G.stopped (I.released.incident.toPorts X) u))
  else 0

private theorem fibre_norm_le (e : ReleaseIndex) (z : x.H.E) :
    ‖fibre I rows j hr e z‖ ≤ ‖z‖ := by
  unfold fibre
  dsimp only
  split
  · rename_i hl
    let G := rows j hr e.1 e.2.2 hl.2.1
    let S := G.stopped (I.released.incident.toPorts e.2.2) e.2.1
    let P := I.released.placement (r j)
    have hS : ‖S‖ ≤ 1 := by
      apply opNorm_le_bound _ zero_le_one
      intro v
      simpa only [one_mul] using stopped_apply_norm_le G _ _ v
    have hQ : ‖P.residual.right.pull S‖ ≤ 1 := (QG.Witness.pullNorm _ _).trans hS
    change ‖(P.travel j).regroup (P.residual.right.pull S z)‖ ≤ ‖z‖
    rw [LinearIsometry.norm_map]
    simpa only [one_mul] using (P.residual.right.pull S).le_of_opNorm_le hQ z
  · simp only [zero_apply, norm_zero, norm_nonneg]

private abbrev mate : x.H.E →SL[starRingEnd ℂ] x.H.E :=
  RowMate.mateOp x.θ.boundary.symmetry

private theorem mate_norm (z : x.H.E) : ‖mate z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := congrArg Complex.re (x.θ.boundary.symmetry.anti z z)
  simpa only [RowMate.mateOp_apply, Complex.conj_re, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] using h

/-- The exact pointwise stopped coefficient uses the common trim and applies
the ambient conjugation after regrouping on the negative sign. -/
def coefficients (v : (B.clock.H j).E) (e : ReleaseIndex) : x.H.E :=
  let y := fibre I rows j hr e ((I.released.completed j hj).positive side v e)
  OccupiedTrim.w B.clock.s j e.2.1 • if side then y else mate y

/-- The literal right-hand side of `WorkingRelease.lineCoefficients`. -/
def lineFormula (v : (B.clock.H j).E) (e : ReleaseIndex) : x.H.E :=
  let P := I.released.placement (r j)
  let C := I.released.completed j hj
  let u := e.2.1
  let X := e.2.2
  let l := atAge e.1 0 0 X
  let mate := x.θ.boundary.symmetry.mate
  if hl : l.1 = j ∧ QG.Canonical.BH.valid B.clock.s l ∧
      total l ∈ Icc (r j / 4) (4 * r j) ∧ M l ∈ Icc (r j / 4) (4 * r j) then
    let G := rows j hr e.1 X hl.2.1
    let raw := C.positive side v e
    let y := (P.travel j).regroup
      (P.residual.right.pull (G.stopped (I.released.incident.toPorts X) u) raw)
    OccupiedTrim.w B.clock.s j u • if side then y else mate y
  else 0

theorem coefficients_eq_formula (v : (B.clock.H j).E) (e : ReleaseIndex) :
    coefficients I rows j hj hr side v e = lineFormula I rows j hj hr side v e := by
  unfold coefficients fibre lineFormula
  dsimp only
  by_cases hl : (atAge e.1 0 0 e.2.2).1 = j ∧
      QG.Canonical.BH.valid B.clock.s (atAge e.1 0 0 e.2.2) ∧
      total (atAge e.1 0 0 e.2.2) ∈ Icc (r j / 4) (4 * r j) ∧
      M (atAge e.1 0 0 e.2.2) ∈ Icc (r j / 4) (4 * r j)
  · simp only [dite_eq_left hl, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      RowMate.mateOp_apply]
  · simp only [dite_eq_right hl, zero_apply]
    cases side
    · change OccupiedTrim.w B.clock.s j e.2.1 • mate (0 : x.H.E) = 0
      rw [map_zero, smul_zero]
    · exact smul_zero _

theorem coefficients_norm_le (v : (B.clock.H j).E) (e : ReleaseIndex) :
    ‖coefficients I rows j hj hr side v e‖ ≤
      OccupiedTrim.w B.clock.s j e.2.1 * ‖(I.released.completed j hj).positive side v e‖ := by
  let y := fibre I rows j hr e ((I.released.completed j hj).positive side v e)
  have hsign : ‖if side then y else mate y‖ = ‖y‖ := by
    cases side
    · exact mate_norm y
    · rfl
  have hw := OccupiedTrim.w_range B.clock.s j e.2.1
  change ‖OccupiedTrim.w B.clock.s j e.2.1 • (if side then y else mate y)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg hw.1, hsign]
  exact mul_le_mul_of_nonneg_left (fibre_norm_le I rows j hr e _) hw.1

theorem coefficients_zero_outside_trim (v : (B.clock.H j).E) (e : ReleaseIndex)
    (he : e.2.1 ∉ Ioo (4 * r j * B.clock.s.h j) (r j ^ 4)) :
    coefficients I rows j hj hr side v e = 0 := by
  have hw := image_eq_zero_of_notMem_tsupport
    (f := OccupiedTrim.w B.clock.s j) (x := e.2.1)
    (fun hu => he (OccupiedTrim.w_support B.clock.s j hu))
  simp only [coefficients, hw, zero_smul]

private theorem coefficients_norm_le_input (v : (B.clock.H j).E) (e : ReleaseIndex) :
    ‖coefficients I rows j hj hr side v e‖ ≤ ‖(I.released.completed j hj).positive side v e‖ :=
  (coefficients_norm_le I rows j hj hr side v e).trans
    (mul_le_of_le_one_left (norm_nonneg _) (OccupiedTrim.w_range B.clock.s j e.2.1).2)

private theorem positive_add (v z : (B.clock.H j).E) :
    (I.released.completed j hj).positive side (v + z) =
      (I.released.completed j hj).positive side v + (I.released.completed j hj).positive side z := by
  cases side <;> simp [CompletedInput.positive, QG.Canonical.ClockEntry.blockMate,
    ← RowMate.mateOp_apply]

private theorem positive_smul (a : ℂ) (v : (B.clock.H j).E) :
    (I.released.completed j hj).positive side (a • v) =
      (if side then a else star a) • (I.released.completed j hj).positive side v := by
  cases side <;> simp [CompletedInput.positive, QG.Canonical.ClockEntry.blockMate,
    ← RowMate.mateOp_apply]

private theorem positive_norm_le (v : (B.clock.H j).E) :
    ‖(I.released.completed j hj).positive side v‖ ≤
      ‖(I.released.completed j hj).coefficient‖ * ‖v‖ := by
  have hmate : ‖QG.Canonical.ClockEntry.blockMate B.clock j v‖ = ‖v‖ := by
    rw [← (B.clock.put j).norm_map (QG.Canonical.ClockEntry.blockMate B.clock j v),
      (B.clockEntry.reversal j hj).place, ← RowMate.mateOp_apply, mate_norm,
      LinearIsometry.norm_map]
  cases side
  · simp only [CompletedInput.positive, Bool.false_eq_true, ite_false]
    rw [← hmate]
    exact (I.released.completed j hj).coefficient.le_opNorm _
  · exact (I.released.completed j hj).coefficient.le_opNorm v

/-- Measurability is the sole analytic premise on the displayed, guarded
coefficient. The bound and square integrability follow from the row data. -/
abbrev CoefficientsMeasurable :=
  ∀ v : (B.clock.H j).E, AEStronglyMeasurable (lineFormula I rows j hj hr side v)
    ((I.released.placement (r j)).labelMeasure.prod (volume : Measure (ℝ × Space3)))

variable (hmeas : CoefficientsMeasurable I rows j hj hr side)

include hmeas in
private theorem coefficients_measurable (v : (B.clock.H j).E) :
    AEStronglyMeasurable (coefficients I rows j hj hr side v)
      ((I.released.placement (r j)).labelMeasure.prod (volume : Measure (ℝ × Space3))) := by
  rw [funext (coefficients_eq_formula I rows j hj hr side v)]
  exact hmeas v

include hmeas in
private theorem coefficients_memLp (v : (B.clock.H j).E) :
    MemLp (coefficients I rows j hj hr side v) 2
      ((I.released.placement (r j)).labelMeasure.prod (volume : Measure (ℝ × Space3))) :=
  (Lp.memLp ((I.released.completed j hj).positive side v)).of_le
    (coefficients_measurable I rows j hj hr side hmeas v)
    (Eventually.of_forall (coefficients_norm_le_input I rows j hj hr side v))

private def lineLinear : (B.clock.H j).E →ₗ[ℂ] Carrier I j where
  toFun v := (coefficients_memLp I rows j hj hr side hmeas v).toLp
    (coefficients I rows j hj hr side v)
  map_add' v z := by
    let C := I.released.completed j hj
    let k := fun v => (coefficients_memLp I rows j hj hr side hmeas v).toLp
      (coefficients I rows j hj hr side v)
    have hp := Lp.coeFn_add (C.positive side v) (C.positive side z)
    rw [← positive_add I j hj side] at hp
    apply Lp.ext
    change k (v + z) =ᵐ[_] ⇑(k v + k z)
    filter_upwards [(coefficients_memLp I rows j hj hr side hmeas (v + z)).coeFn_toLp,
      (coefficients_memLp I rows j hj hr side hmeas v).coeFn_toLp,
      (coefficients_memLp I rows j hj hr side hmeas z).coeFn_toLp, Lp.coeFn_add (k v) (k z), hp]
      with e h₁ h₂ h₃ h₄ hp
    rw [h₁, h₄, Pi.add_apply, h₂, h₃]
    change (I.released.completed j hj).positive side (v + z) e =
      (I.released.completed j hj).positive side v e + (I.released.completed j hj).positive side z e at hp
    cases side <;> simp only [coefficients, hp, Bool.false_eq_true, ite_false, ite_true, map_add, smul_add]
  map_smul' a v := by
    let C := I.released.completed j hj
    let k := fun v => (coefficients_memLp I rows j hj hr side hmeas v).toLp
      (coefficients I rows j hj hr side v)
    have hp := Lp.coeFn_smul (if side then a else star a) (C.positive side v)
    rw [← positive_smul I j hj side] at hp
    apply Lp.ext
    change k (a • v) =ᵐ[_] ⇑(a • k v)
    filter_upwards [(coefficients_memLp I rows j hj hr side hmeas (a • v)).coeFn_toLp,
      (coefficients_memLp I rows j hj hr side hmeas v).coeFn_toLp, Lp.coeFn_smul a (k v), hp]
      with e h₁ h₂ h₃ hp
    rw [h₁, h₃, Pi.smul_apply, h₂]
    change (I.released.completed j hj).positive side (a • v) e =
      (if side then a else star a) • (I.released.completed j hj).positive side v e at hp
    cases side <;>
      simp only [coefficients, hp,
        Bool.false_eq_true, ite_false, ite_true, map_smul, map_smulₛₗ,
        starRingEnd_apply, star_star]
    all_goals exact smul_comm _ _ _

private theorem lineLinear_norm_le_input (v : (B.clock.H j).E) :
    ‖lineLinear I rows j hj hr side hmeas v‖ ≤ ‖(I.released.completed j hj).positive side v‖ := by
  change ‖(coefficients_memLp I rows j hj hr side hmeas v).toLp
    (coefficients I rows j hj hr side v)‖ ≤ ‖(I.released.completed j hj).positive side v‖
  rw [Lp.norm_toLp, Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
  exact eLpNorm_mono_ae (coefficients_measurable I rows j hj hr side hmeas v)
    (Eventually.of_forall (coefficients_norm_le_input I rows j hj hr side v))

/-- The actual stopped line input as a complex-linear continuous map on
the installed clock block. -/
def lineInput : (B.clock.H j).E →L[ℂ] Carrier I j :=
  (lineLinear I rows j hj hr side hmeas).mkContinuous ‖(I.released.completed j hj).coefficient‖
    fun v => (lineLinear_norm_le_input I rows j hj hr side hmeas v).trans
      (positive_norm_le I j hj side v)

theorem lineInput_ae (v : (B.clock.H j).E) :
    lineInput I rows j hj hr side hmeas v =ᵐ[(I.released.placement (r j)).labelMeasure.prod volume]
      coefficients I rows j hj hr side v :=
  (coefficients_memLp I rows j hj hr side hmeas v).coeFn_toLp

theorem lineInput_norm_le (v : (B.clock.H j).E) :
    ‖lineInput I rows j hj hr side hmeas v‖ ≤ ‖(I.released.completed j hj).positive side v‖ :=
  lineLinear_norm_le_input I rows j hj hr side hmeas v

/-- The installed formula has the literal order of `WorkingRelease.lineCoefficients`. -/
theorem lineCoefficients (v : (B.clock.H j).E) :
    lineInput I rows j hj hr side hmeas v =ᵐ[(I.released.placement (r j)).labelMeasure.prod volume]
      lineFormula I rows j hj hr side v := by
  filter_upwards [lineInput_ae I rows j hj hr side hmeas v] with e he
  exact he.trans (coefficients_eq_formula I rows j hj hr side v e)

theorem lineInput_pointwise_norm_le (v : (B.clock.H j).E) :
    ∀ᵐ e ∂(I.released.placement (r j)).labelMeasure.prod volume,
      ‖lineInput I rows j hj hr side hmeas v e‖ ≤
        OccupiedTrim.w B.clock.s j e.2.1 * ‖(I.released.completed j hj).positive side v e‖ := by
  filter_upwards [lineInput_ae I rows j hj hr side hmeas v] with e he
  rw [he]
  exact coefficients_norm_le I rows j hj hr side v e

theorem lineInput_trim_support (v : (B.clock.H j).E) :
    ∀ᵐ e ∂(I.released.placement (r j)).labelMeasure.prod volume,
      e.2.1 ∉ Ioo (4 * r j * B.clock.s.h j) (r j ^ 4) →
        lineInput I rows j hj hr side hmeas v e = 0 := by
  filter_upwards [lineInput_ae I rows j hj hr side hmeas v] with e he hout
  rw [he]
  exact coefficients_zero_outside_trim I rows j hj hr side v e hout

end QG.Scalar.Binding.OccupiedStopped
