import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedStopped
import QG.Scalar.BlackHoles.Records.Memory.Tensor

/-! Measurability of the guarded stopped field on the original release placement. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical
open QG.Canonical.ReleasedColumn (Placement ReleaseIndex atAge)
open scoped Classical Topology

namespace QG.Scalar.Binding.OccupiedMeasurable

open OccupiedStopped (StoppedRows CoefficientsMeasurable coefficients coefficients_eq_formula)
open private fibre fibre_norm_le from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedStopped

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    (I : QG.Canonical.BH.Inputs B) (rows : StoppedRows I) (j : ℕ) (hr : 0 < r j)

local notation "ν" => (Measure.prod (Placement.labelMeasure (I.released.placement (r j)))
  (volume : Measure (ℝ × Space3)))

/-- The stopped column before pullback and regrouping, with the installed guard. -/
def raw (e : ReleaseIndex) : Op x.H :=
  let l := atAge e.1 0 0 e.2.2
  if hl : l.1 = j ∧ QG.Canonical.BH.valid B.clock.s l ∧
      total l ∈ Icc (r j / 4) (4 * r j) ∧ M l ∈ Icc (r j / 4) (4 * r j) then
    (rows j hr e.1 e.2.2 hl.2.1).stopped (I.released.incident.toPorts e.2.2) e.2.1
  else 0

/-- Each fixed-vector test is almost everywhere strongly measurable on the original placement. -/
abbrev RawMeasurable :=
  ∀ z : x.H.E, AEStronglyMeasurable (fun e => raw I rows j hr e z) ν

private theorem fibre_eq (e : ReleaseIndex) (z : x.H.E) :
    let P := I.released.placement (r j)
    fibre I rows j hr e z = (P.travel j).regroup (P.residual.right.pull (raw I rows j hr e) z) := by
  unfold fibre raw
  dsimp only
  split <;> simp_all

variable (hraw : RawMeasurable I rows j hr)

include hraw in
private theorem fibre_const_measurable (v : x.H.E) :
    AEStronglyMeasurable (fun e => fibre I rows j hr e v) ν := by
  let P := I.released.placement (r j)
  let S := P.residual
  let V : Submodule ℂ x.H.E :=
    { carrier := {v | AEStronglyMeasurable (fun e => fibre I rows j hr e v) ν}
      zero_mem' := by simp only [mem_ofPred_eq, map_zero, aestronglyMeasurable_const]
      add_mem' := by
        intro u v hu hv
        change AEStronglyMeasurable (fun e => fibre I rows j hr e (u + v)) ν
        simp only [map_add]
        exact (show AEStronglyMeasurable (fun e => fibre I rows j hr e u) ν from hu).add hv
      smul_mem' := by
        intro a u hu
        change AEStronglyMeasurable (fun e => fibre I rows j hr e (a • u)) ν
        simp only [map_smul]
        exact (show AEStronglyMeasurable (fun e => fibre I rows j hr e u) ν from hu).const_smul a }
  have hspan : Submodule.span ℂ {v | ∃ u z, v = S.pair u z} ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, z, rfl⟩
    change AEStronglyMeasurable (fun e => fibre I rows j hr e (S.pair u z)) ν
    let T := (P.travel j).regroup.toContinuousLinearMap.comp
      (QG.Witness.pairWith (QG.Scalar.Records.swapLegs S) u)
    refine (T.continuous.comp_aestronglyMeasurable (hraw z)).congr (ae_of_all _ fun e => ?_)
    change T (raw I rows j hr e z) = fibre I rows j hr e (S.pair u z)
    rw [fibre_eq]
    change T (raw I rows j hr e z) = (P.travel j).regroup (S.right.pull (raw I rows j hr e) (S.pair u z))
    rw [S.second]
    rfl
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp (S.full v)
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n e => fibre I rows j hr e (s n))
    (fun n => hspan (hs n)) (ae_of_all _ fun e => ?_)
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  filter_upwards [hlim ε hε] with n hn
  rw [dist_eq_norm, ← map_sub]
  exact (fibre_norm_le I rows j hr e _).trans_lt (by simpa only [dist_eq_norm] using hn)

include hraw in
private theorem fibre_apply_measurable {u : ReleaseIndex → x.H.E} (hu : StronglyMeasurable u) :
    AEStronglyMeasurable (fun e => fibre I rows j hr e (u e)) ν := by
  refine StronglyMeasurable.induction'
    (P := fun v _ => AEStronglyMeasurable (fun e => fibre I rows j hr e (v e)) ν) ?_ ?_ ?_ u hu
  · exact fibre_const_measurable I rows j hr hraw
  · intro v z E _ _ hE hv hz
    have heq : (fun e => fibre I rows j hr e (E.piecewise v z e)) =
        E.piecewise (fun e => fibre I rows j hr e (v e)) (fun e => fibre I rows j hr e (z e)) := by
      funext e
      by_cases he : e ∈ E
      · simp only [piecewise_eq_of_mem _ _ _ he]
      · simp only [piecewise_eq_of_notMem _ _ _ he]
    rw [heq]
    exact hv.restrict.piecewise hE.nullMeasurableSet hz.restrict
  · intro v z _ _ hv hlim
    refine aestronglyMeasurable_of_tendsto_ae atTop hv (ae_of_all _ fun e => ?_)
    exact ((fibre I rows j hr e).continuous.tendsto _).comp (hlim e)

variable (hj : B.clock.s.floor ≤ j)

include hraw in
/-- The guarded fixed-vector tests suffice for either signed, trimmed stopped coefficient. -/
theorem coefficientsMeasurable (side : Bool) :
    CoefficientsMeasurable I rows j hj hr side := by
  intro v
  rw [← funext (coefficients_eq_formula I rows j hj hr side v)]
  let C := I.released.completed j hj
  have hf := fibre_apply_measurable I rows j hr hraw (Lp.stronglyMeasurable (C.positive side v))
  have hw : AEStronglyMeasurable (fun e : ReleaseIndex => OccupiedTrim.w B.clock.s j e.2.1) ν :=
    (((OccupiedTrim.w_smooth B.clock.s j).continuous.measurable.comp
      (measurable_fst.comp measurable_snd))).aestronglyMeasurable
  cases side
  · exact hw.smul ((RowMate.mateOp x.θ.boundary.symmetry).continuous.comp_aestronglyMeasurable hf)
  · exact hw.smul hf

end QG.Scalar.Binding.OccupiedMeasurable
