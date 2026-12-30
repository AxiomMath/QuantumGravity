import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSecondColumns
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHead

/-! Synthesize the 16r emission head from the literal dyad projections
and fixed-radial copies of their complete ranges. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Witness
open QG.Scalar.Binding
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalEmissionHeads

open PhysicalSecondColumns (dyadLevel)
open RadialEmissionBank (PhysicalSources FactorInputs physicalLevels physicalEmbed
  embedSource_sign embedSource_mate embedSource_rotation embedSource_momentum)
open BindingPhysicalSource (SourceAtRadius range_mapsTo)
open private synth input from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHead
open private mateAddHom mate_continuous from QG.Scalar.BlackHoles.Binding.Vacancies.Shift

variable {c : Constants} {x : Realized c} (A : ShiftLevels x.H (ℕ × Bool))

theorem dyadLevel_project (d j : ℕ) : Body.project (dyadLevel A d j) := by
  have ha := A.projection d (j, true)
  have hb := A.projection d (j, false)
  have hne : (d, (j, true)) ≠ (d, (j, false)) := fun e =>
    Bool.noConfusion (congrArg (Prod.snd ∘ Prod.snd) e)
  exact ⟨ha.1.add hb.1, by
    simp only [dyadLevel, add_mul, mul_add, ha.2, hb.2, A.apart hne, A.apart hne.symm,
      add_zero, zero_add]⟩

private theorem dyadLevel_apart :
    Pairwise (fun a b : ℕ × ℕ => dyadLevel A a.1 a.2 * dyadLevel A b.1 b.2 = 0) := by
  rintro ⟨d, i⟩ ⟨e, j⟩ hne
  have h (s t : Bool) : A.level d (i, s) * A.level e (j, t) = 0 :=
    A.apart (i := (d, (i, s))) (j := (e, (j, t))) (fun h =>
      hne (congrArg (fun q : ℕ × (ℕ × Bool) => (q.1, q.2.1)) h))
  simp only [dyadLevel, add_mul, mul_add, h, add_zero]

private theorem dyadLevel_fixed (d j : ℕ) {v : x.H.E} (hv : v ∈ (dyadLevel A d j).range) :
    dyadLevel A d j v = v := by
  obtain ⟨w, rfl⟩ := hv
  exact DFunLike.congr_fun (dyadLevel_project A d j).2 w

private theorem transported_dyadLevel (d j : ℕ) :
    A.shift.toContinuousLinearMap * dyadLevel A d j * A.shift.toContinuousLinearMap.adjoint =
      dyadLevel A (d + 1) j := by
  rw [dyadLevel, mul_add, add_mul, A.conjugates_level, A.conjugates_level]
  rfl

private def dyadSuccessor (d j : ℕ) :
    (dyadLevel A d j).range ≃ₗᵢ[ℂ] (dyadLevel A (d + 1) j).range := by
  let U := A.shift
  let P := dyadLevel A d j
  let Q := dyadLevel A (d + 1) j
  have transport (v : x.H.E) : Q v = U (P (U.toContinuousLinearMap.adjoint v)) :=
    (DFunLike.congr_fun (transported_dyadLevel A d j) v).symm
  let V := U.comp P.range.subtypeₗᵢ
  let restrict : P.range →ₗᵢ[ℂ] Q.range :=
    { toLinearMap := V.toLinearMap.codRestrict Q.range fun u => ⟨U u.val, by
        change Q (U u.val) = U u.val
        have hU : U.toContinuousLinearMap.adjoint (U u.val) = u.val :=
          DFunLike.congr_fun U.adjoint_comp_self u.val
        rw [transport, hU, dyadLevel_fixed A d j u.property]⟩
      norm_map' := V.norm_map }
  apply LinearIsometryEquiv.ofSurjective restrict
  intro v
  refine ⟨⟨P (U.toContinuousLinearMap.adjoint v.val), ⟨_, rfl⟩⟩, Subtype.ext ?_⟩
  change U (P (U.toContinuousLinearMap.adjoint v.val)) = v.val
  rw [← transport]
  exact dyadLevel_fixed A (d + 1) j v.property

/-- Group the original source projections for the head transfer. The
successor is the restriction of the actual mixed source shift. -/
def dyadLevels : ShiftLevels x.H ℕ where
  level := dyadLevel A
  projection := dyadLevel_project A
  apart := dyadLevel_apart A
  successor := dyadSuccessor A

private theorem dyadLevel_action (T : x.H.E →+ x.H.E) (acts : A.LocalIntertwining T) (d j : ℕ) :
    Function.Commute (dyadLevel A d j) T := by
  intro v
  change A.level d (j, true) (T v) + A.level d (j, false) (T v) =
    T (A.level d (j, true) v + A.level d (j, false) v)
  rw [(acts d (j, true) v).1, (acts d (j, false) v).1, T.map_add]

private theorem rowAction (acts : A.PhysicalIntertwining) (U : Set Space3) (hU : MeasurableSet U)
    (j : ℕ) : Function.Commute (dyadLevel A 0 j) (RowMomentum.cut x U) := by
  let V := (fun q : Space3 => (c.length / c.hbar) • q) ⁻¹' U
  have hV : MeasurableSet V := (measurable_const_smul (c.length / c.hbar)) hU
  have hEq : RowMomentum.cut x U = x.F.charge.P (Prod.snd ⁻¹' V) := rfl
  rw [hEq]
  exact dyadLevel_action A (x.F.charge.P (Prod.snd ⁻¹' V)).toLinearMap.toAddMonoidHom
    (acts.momentum V hV) _ _

/-- Use the full admitted-plus-reserve range as the input to the existing
16r physical bank. Its original recoil and number support are explicit. -/
def targetSource (acts : A.PhysicalIntertwining) (j : ℕ)
    (number : (dyadLevel A 0 j).range ≤ BindingFixedSource.source x)
    (recoil : ∀ v : (dyadLevel A 0 j).range,
      RowMomentum.cut x (Metric.ball 0 (EmissionBanks.radius (true, j))) v.val = v.val) :
    SourceAtRadius (x := x) (EmissionBanks.radius (true, j)) where
  space := (dyadLevel A 0 j).range
  positiveNumber := number
  recoil := recoil
  momentum U hU := range_mapsTo (rowAction A acts U hU j)
  sign := range_mapsTo (dyadLevel_action A x.θ.boundary.symmetry.sign.toLinearMap.toAddMonoidHom
    acts.sign 0 j)
  mate := range_mapsTo (dyadLevel_action A (mateAddHom x.θ.boundary.symmetry) acts.mate 0 j)
  rotation L hL := range_mapsTo
    (dyadLevel_action A (x.F.boost L).toLinearEquiv.toLinearMap.toAddMonoidHom
      (acts.rotation L hL) 0 j)

theorem targetSource_closed (j : ℕ) : IsClosed ((dyadLevel A 0 j).range : Set x.H.E) :=
  (show IsIdempotentElem (dyadLevel A 0 j) from (dyadLevel_project A 0 j).2).isClosed_range

/-- Retain the supplied 8r sources and build the 16r sources from the
already formed mixed chain. -/
def physicalSources (acts : A.PhysicalIntertwining)
    (reserve : ∀ j, SourceAtRadius (x := x) (EmissionBanks.radius (false, j)))
    (reserveClosed : ∀ j, IsClosed ((reserve j).space : Set x.H.E))
    (number : ∀ j, (dyadLevel A 0 j).range ≤ BindingFixedSource.source x)
    (recoil : ∀ j (v : (dyadLevel A 0 j).range),
      RowMomentum.cut x (Metric.ball 0 (EmissionBanks.radius (true, j))) v.val = v.val) :
    PhysicalSources x where
  source
    | (false, j) => reserve j
    | (true, j) => targetSource A acts j (number j) (recoil j)
  closed
    | (false, j) => reserveClosed j
    | (true, j) => targetSource_closed A j

variable (S : PhysicalSources x)
  (range : ∀ j, (S.source (true, j)).space = (dyadLevel A 0 j).range)

/-- The bank's own embedding onto its exact depth-zero range, with no
ambient dimension choice. -/
def headTransfer : MovingHead.Transfer (dyadLevels A) (physicalLevels S true) :=
  fun j => (LinearIsometryEquiv.ofEq _ _ (range j).symm).trans
    ((physicalEmbed S true 0 j).equivRange.trans
      (LinearIsometryEquiv.ofEq _ _
        (BindingCopyShift.rangeProjection_range (physicalEmbed S true) 0 j).symm))

theorem headTransfer_apply (j : ℕ) (u : MovingHead.source (dyadLevels A) j) :
    ((headTransfer A S range j) u).val =
      physicalEmbed S true 0 j ⟨u.val, (range j).symm ▸ u.property⟩ :=
  rfl

/-- The literal physical head across all dyads. -/
def head : Op x.H :=
  MovingHead.head (dyadLevels A) (physicalLevels S true) (headTransfer A S range)

/-- The entire source projection has the orthogonal strong total of its
actual admitted and 8r head projections. -/
def enclosure : Op x.H :=
  MovingHead.head (dyadLevels A) (dyadLevels A) (input (dyadLevels A))

theorem enclosure_project : IsStarProjection (enclosure A) := by
  let R := synth (dyadLevels A) (dyadLevels A) (input (dyadLevels A))
  let U := R.toContinuousLinearMap
  change IsStarProjection (U.comp U.adjoint)
  refine ⟨?_, ?_⟩
  · change (U.comp U.adjoint).comp (U.comp U.adjoint) = U.comp U.adjoint
    rw [comp_assoc U, ← comp_assoc U.adjoint, R.adjoint_comp_self]
    rfl
  · apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
    rw [adjoint_comp, adjoint_adjoint]

theorem enclosure_sum (v : x.H.E) :
    HasSum (fun j => dyadLevel A 0 j v) (enclosure A v) :=
  MovingHead.head_sum (dyadLevels A) (dyadLevels A) (input (dyadLevels A)) v

theorem head_on_dyad (j : ℕ) :
    (physicalLevels S true).level 0 j * head A S range = head A S range * dyadLevel A 0 j :=
  MovingHead.on_block (dyadLevels A) (physicalLevels S true) (headTransfer A S range) j

private theorem head_action (T : x.H.E →+ x.H.E) (hT : Continuous T)
    (group : ∀ j, Function.Commute (dyadLevel A 0 j) T)
    (bank : ∀ j (u v : (S.source (true, j)).space), v.val = T u.val →
      physicalEmbed S true 0 j v = T (physicalEmbed S true 0 j u)) :
    Function.Commute (head A S range) T := by
  intro v
  apply (MovingHead.head_sum _ _ (headTransfer A S range) (T v)).unique
  refine (((MovingHead.head_sum _ _ (headTransfer A S range) v).map T hT).congr_fun
    fun j => ?_)
  simp only [Function.comp_apply, headTransfer_apply]
  exact bank j _ _ (group j v)

theorem head_actions (acts : A.PhysicalIntertwining) :
    BindingEquivariance.HeadActions (x := x) (head A S range) where
  momentum U hU := by
    let V := (fun q : Space3 => (c.hbar / c.length) • q) ⁻¹' U
    have hV : MeasurableSet V := (measurable_const_smul (c.hbar / c.length)) hU
    rw [← BindingFirstCopies.momentum_cut_eq x U]
    apply head_action A S range (RowMomentum.cut x V).toLinearMap.toAddMonoidHom
      (RowMomentum.cut x V).continuous (fun j => rowAction A acts V hV j)
    intro j u v hv
    exact (congrArg (physicalEmbed S true 0 j) (Subtype.ext hv)).trans
      (embedSource_momentum x (true, j) 0 (S.source (true, j)) hV u).symm
  sign := by
    let Z := x.θ.boundary.symmetry.sign
    apply head_action A S range Z.toLinearEquiv.toLinearMap.toAddMonoidHom Z.continuous
      (fun j => dyadLevel_action A _ acts.sign 0 j)
    intro j u v hv
    exact (congrArg (physicalEmbed S true 0 j) (Subtype.ext hv)).trans
      (embedSource_sign x (true, j) 0 (S.source (true, j)) u).symm
  mate := by
    let Z := x.θ.boundary.symmetry
    apply head_action A S range (mateAddHom Z) (mate_continuous Z)
      (fun j => dyadLevel_action A _ acts.mate 0 j)
    intro j u v hv
    exact (congrArg (physicalEmbed S true 0 j) (Subtype.ext hv)).trans
      (embedSource_mate x (true, j) 0 (S.source (true, j)) u).symm
  rotation L hL := by
    let Z := x.F.boost L
    apply head_action A S range Z.toLinearEquiv.toLinearMap.toAddMonoidHom Z.continuous
      (fun j => dyadLevel_action A _ (acts.rotation L hL) 0 j)
    intro j u v hv
    exact (congrArg (physicalEmbed S true 0 j) (Subtype.ext hv)).trans
      (embedSource_rotation x (true, j) 0 (S.source (true, j)) L hL u).symm

/-- Construct the installed emission inputs and both exact head sums
from the supplied mixed source chain and literal target bank. -/
def factorInputs (acts : A.PhysicalIntertwining)
    (defectLevel : ∀ d j, A.level d (j, false) = (physicalLevels S false).level d j) :
    FactorInputs S where
  source := A
  sourceActions := acts
  defectLevel := defectLevel
  enclosure := enclosure A
  enclosureProjection := enclosure_project A
  head := head A S range
  headNorm := MovingHead.head_norm (dyadLevels A) (physicalLevels S true)
    (headTransfer A S range) (enclosure A) (enclosure_sum A)
  sourceSum := enclosure_sum A
  targetSum := MovingHead.late_sum (dyadLevels A) (physicalLevels S true) (headTransfer A S range)
  headActions := head_actions A S range acts

/-- The head of the built factor intertwines the literal full dyad with
its own depth-zero target projection. -/
theorem factorInputs_head_on_dyad (acts : A.PhysicalIntertwining)
    (defectLevel : ∀ d j, A.level d (j, false) = (physicalLevels S false).level d j) (j : ℕ) :
    let E := factorInputs A S range acts defectLevel
    (physicalLevels S true).level 0 j * E.head = E.head * PhysicalSecondColumns.dyad E j :=
  head_on_dyad A S range j

end QG.Scalar.Microscopic.PhysicalEmissionHeads
