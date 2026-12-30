import QG.Scalar.BlackHoles.Evaporation.Clock.ClockRestore
import QG.Cutoffs.Trial
import QG.Scalar.BlackHoles.Records.Memory.PeakRead

/-! Complete terminal collection before tracing either physical leg. -/

noncomputable section

open MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Evaporation

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.ScalarModel.RecordTape QG.Recognition QG.Witness
open QG.Canonical.BH.IdleLaw QG.Scalar.Records

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {R : ℝ}
  {A : QG.Canonical.BH.Occupation B} {i : Bool} {h : A.first ≤ R}
  {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
  {T : Table B} {D : Placement Y T} {L : Chart D} {N : Link D L}
  (Z : Sorted N A i h)

private def terminalVacuum (x : Realized c) : State x.H :=
  Density.pure x.o (QG.Cutoffs.vacuumNorm x.D)

private theorem terminalVacuum_read (U : Op x.H) : (terminalVacuum x).read U = ev x.o U :=
  pureRead x.o (QG.Cutoffs.vacuumNorm x.D) U

private def appendVector {H K W : Hilbert} (P : Split H K W) (u : K.E) (hu : ‖u‖ = 1) : Iso H W where
  toLinearMap := (pairWith P u).toLinearMap
  norm_map' v := by
    change ‖P.pair v u‖ = ‖v‖
    rw [pairNorm, hu, mul_one]

private theorem appendVector_left {H K W : Hilbert} (P : Split H K W) (u : K.E)
    (hu : ‖u‖ = 1) (U : Op H) : isometry (appendVector P u hu) (P.left.pull U) = U := by
  apply operatorDiag
  intro v
  change ⟪v, (sandwich (appendVector P u hu).toContinuousLinearMap (P.left.pull U)) v⟫_ℂ = _
  rw [sandwichEntry]
  change ⟪P.pair v u, P.left.pull U (P.pair v u)⟫_ℂ = _
  rw [P.first, P.inner, inner_self_eq_norm_sq_to_K, hu]
  simp

/-- The ideal array places the reached sorted column beside a vacuum on
its actual residual leg, on the same split as the physical collection. -/
def collectionIdeal : Iso Letters Z.raw :=
  (appendVector (swapLegs Z.split) x.o (QG.Cutoffs.vacuumNorm x.D)).comp Z.state

/-- The ideal residual leg is the literal field vacuum for every input. -/
theorem collectionIdeal_left (U : Op x.H) :
    isometry (collectionIdeal Z) (Z.split.left.pull U) = constantMap Letters (terminalVacuum x) U := by
  apply operatorDiag
  intro v
  change ⟪v, (sandwich (collectionIdeal Z).toContinuousLinearMap (Z.split.left.pull U)) v⟫_ℂ = _
  rw [sandwichEntry]
  change ⟪Z.split.pair x.o (Z.state v), Z.split.left.pull U (Z.split.pair x.o (Z.state v))⟫_ℂ =
    ⟪v, ((terminalVacuum x).read U • (1 : Op Letters)) v⟫_ℂ
  rw [Z.split.first, Z.split.inner, Z.state.inner_map_map, terminalVacuum_read, smul_apply,
    one_apply_eq_self, inner_smul_right]
  rfl

/-- The other leg is the same coherent column `Z.state` before ordering. -/
theorem collectionIdeal_right (U : Op Z.K) :
    isometry (collectionIdeal Z) (Z.split.right.pull U) = isometry Z.state U := by
  apply operatorDiag
  intro v
  change ⟪v, sandwich (collectionIdeal Z).toContinuousLinearMap (Z.split.right.pull U) v⟫_ℂ =
    ⟪v, sandwich Z.state.toContinuousLinearMap U v⟫_ℂ
  rw [sandwichEntry, sandwichEntry]
  change ⟪Z.split.pair x.o (Z.state v), Z.split.right.pull U (Z.split.pair x.o (Z.state v))⟫_ℂ = _
  rw [Z.split.second, Z.split.inner, inner_self_eq_norm_sq_to_K, QG.Cutoffs.vacuumNorm x.D]
  simp

/-- A common dilation of the actual collection on the logical input.
`read` identifies its whole physical array, including the residual leg
and all failure outcomes. The comparison ancillary vector is fixed. -/
structure CollectionColumns where
  ancillary : Hilbert
  space : Hilbert
  split : Split Z.raw ancillary space
  vacuum : ancillary.E
  normalized : ‖vacuum‖ = 1
  actual : Iso Letters space
  read : ∀ U, isometry (actualAt A i h Z.col) (Z.collect.pull U) =
    isometry actual (split.left.pull U)

/-- Both channels are compared in complete norm on the full array before
tracing either leg. The supplied vector error is an operator-norm bound
on the complete dilated column. -/
theorem CollectionColumns.complete_error (K : CollectionColumns Z) {e : ℝ} (he : 0 ≤ e)
    (close : ∀ v : Letters.E, ‖v‖ = 1 →
      ‖K.actual v - K.split.pair (collectionIdeal Z v) K.vacuum‖ ≤ e) :
    ErrorLE (isometry (actualAt A i h Z.col) ∘ Z.collect.pull) (isometry (collectionIdeal Z)) (2 * e) := by
  let V := appendVector K.split K.vacuum K.normalized
  let I := V.comp (collectionIdeal Z)
  have hn : ‖K.actual.toContinuousLinearMap - I.toContinuousLinearMap‖ ≤ e := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm he
    intro v hv
    exact close v hv
  refine ⟨process K.split.left K.actual, process K.split.left I, fun U => ⟨K.read U, ?_⟩,
    (processedDistance K.split.left K.actual I Set.univ).trans (mul_le_mul_of_nonneg_left hn zero_le_two)⟩
  apply operatorDiag
  intro v
  change ⟪v, sandwich (collectionIdeal Z).toContinuousLinearMap U v⟫_ℂ =
    ⟪v, sandwich I.toContinuousLinearMap (K.split.left.pull U) v⟫_ℂ
  rw [sandwichEntry, sandwichEntry]
  have hp := sandwichEntry V.toContinuousLinearMap (K.split.left.pull U)
    (collectionIdeal Z v) (collectionIdeal Z v)
  change ⟪collectionIdeal Z v, isometry V (K.split.left.pull U) (collectionIdeal Z v)⟫_ℂ = _ at hp
  rw [appendVector_left] at hp
  exact hp

/-- Restrict one complete comparison through the two installed channels.
Both marginals inherit the full stated bound with no further error. -/
theorem collection_leg_errors {e : ℝ}
    (joint : ErrorLE (isometry (actualAt A i h Z.col) ∘ Z.collect.pull) (isometry (collectionIdeal Z)) e) :
    (∃ σ : State x.H, (∀ U, σ.read U = ev x.o U) ∧
      ErrorLE (isometry (actualAt A i h Z.col) ∘ Z.collect.pull ∘ Z.split.left.pull)
        (constantMap Letters σ) e) ∧
    ErrorLE (isometry (actualAt A i h Z.col) ∘ Z.collect.pull ∘ Z.split.right.pull) (isometry Z.state) e := by
  have hl := ErrorLE_post Z.split.left joint
  have hr := ErrorLE_post Z.split.right joint
  rw [show isometry (collectionIdeal Z) ∘ Z.split.left.pull =
    constantMap Letters (terminalVacuum x) from funext (collectionIdeal_left Z)] at hl
  rw [show isometry (collectionIdeal Z) ∘ Z.split.right.pull =
    isometry Z.state from funext (collectionIdeal_right Z)] at hr
  exact ⟨⟨terminalVacuum x, terminalVacuum_read, hl⟩, hr⟩

/-- The residual vacuum test has probability at least `1 - e` on any
reached residual state, including mixed logical inputs. -/
theorem collection_residual_vacuum {e : ℝ}
    (joint : ErrorLE (isometry (actualAt A i h Z.col) ∘ Z.collect.pull) (isometry (collectionIdeal Z)) e)
    {ρ : State Letters} {σ : State x.H}
    (hσ : Reduced (isometry (actualAt A i h Z.col) ∘ Z.collect.pull ∘ Z.split.left.pull) ρ σ) :
    1 - e ≤ (σ.read (QG.ScalarModel.outer x.o x.o)).re := by
  have hl := ErrorLE_post Z.split.left joint
  rw [show isometry (collectionIdeal Z) ∘ Z.split.left.pull =
    constantMap Letters (terminalVacuum x) from funext (collectionIdeal_left Z)] at hl
  have hconst : Reduced (constantMap Letters (terminalVacuum x)) ρ (terminalVacuum x) := by
    intro U
    simp only [constantMap, readScale, QG.Recognition.readOne ρ, mul_one]
  have hdist := predual_of_error hl (Set.mem_univ ρ) hσ hconst
  have hnorm : ‖QG.ScalarModel.outer x.o x.o‖ ≤ 1 := by
    rw [QG.ScalarModel.outer, InnerProductSpace.norm_rankOne, QG.Cutoffs.vacuumNorm x.D, mul_one]
  have hvac : (terminalVacuum x).read (QG.ScalarModel.outer x.o x.o) = 1 := by
    rw [terminalVacuum_read, ev, QG.ScalarModel.outer, InnerProductSpace.rankOne_apply, inner_smul_right,
      inner_self_eq_norm_sq_to_K, QG.Cutoffs.vacuumNorm x.D]
    norm_num
  have hread := (predualBound σ (terminalVacuum x) zero_lt_one hnorm).trans
    (by simpa only [one_mul] using hdist)
  rw [hvac] at hread
  have hreal := (Complex.abs_re_le_norm (σ.read (QG.ScalarModel.outer x.o x.o) - 1)).trans hread
  rw [Complex.sub_re, Complex.one_re] at hreal
  linarith [(abs_le.mp hreal).1]

/-- On field vacuum, the comparison is processed through the same
collection right leg and ordering used by the literal blank `Z.Y.blank`.
The only input promise needed for this estimate is the vacuum state. -/
theorem collection_blank_distance {e : ℝ} (Φ : Channel x.H Z.raw) (a : Z.tape.String)
    (compare : ErrorLE Z.collect.pull Φ.pull e {terminalVacuum x})
    (defaultRead : ∀ U, (stateAt a).read U = ev x.o (Φ.pull (Z.split.right.pull (Z.order.pull U)))) :
    predual Z.Y.blank (stateAt a) ≤ e := by
  have he := ErrorLE_post Z.order (ErrorLE_post Z.split.right compare)
  refine predual_of_error he (Set.mem_singleton _) ?_ ?_
  · intro U
    exact (Z.blank U).trans (terminalVacuum_read _).symm
  · intro U
    exact (defaultRead U).trans (terminalVacuum_read _).symm

/-- The literal blank tape entropy is controlled by the finite alphabet,
including the reserved failure string. -/
theorem collection_blank_entropy (a : Z.tape.String) {e : ℝ} (he : e ≤ 1)
    (close : predual Z.Y.blank (stateAt a) ≤ e) :
    ∃ s, EntropyRead Z.Y.blank s ∧
      s ≤ e * (2 + Real.log (Fintype.card Z.tape.String) - Real.log e) := by
  have hpure : Pure (H := Z.tape.H) (stateAt a) :=
    ⟨ket a, (EuclideanSpace.basisFun Z.tape.String ℂ).norm_eq_one a, pureRead _ _⟩
  have hzero : EntropyRead (stateAt a) 0 := by
    have hs := finiteEntropy (stateAt a)
    rwa [entropy_pure hpure] at hs
  have hs := finiteEntropy Z.Y.blank
  have hbound := entropy_continuity hs hzero close he
  change |entropy Z.Y.blank - 0| ≤
    e * (2 + Real.log (Module.finrank ℂ (EuclideanSpace ℂ Z.tape.String)) - Real.log e) at hbound
  rw [finrank_euclideanSpace, sub_zero, abs_of_nonneg hs.2.1] at hbound
  exact ⟨_, hs, hbound⟩

/-- The blank comparison already recorded by `JointSort` is an alternate
source of the complete-tape entropy bound. -/
theorem collection_blank_entropy_of_sort {e : ℝ} (S : JointSort Z e) (he : e ≤ 1) :
    ∃ s, EntropyRead Z.Y.blank s ∧
      s ≤ e * (2 + Real.log (Fintype.card Z.tape.String) - Real.log e) :=
  collection_blank_entropy Z S.layout.defaults he S.vacant.close

private theorem collection_settings_projection : IsStarProjection (∑ s ∈ Z.settings, Z.seen s) := by
  generalize Z.settings = S
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using IsStarProjection.zero (Op Z.K)
  | insert s S hs ih =>
    rw [Finset.sum_insert hs]
    have hp := Z.setting.1 s
    refine (show IsStarProjection (Z.seen s) from ⟨hp.2, hp.1⟩).add ih ?_
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun j hj => Z.setting.2 (fun e => hs (e ▸ hj))

private theorem collection_projection_weight {K : Hilbert} (P : Op K) (hP : IsStarProjection P)
    (v : K.E) : (ev v P).re = ‖P v‖ ^ 2 := by
  have he : P.adjoint = P := hP.isSelfAdjoint.star_eq
  have hp : P (P v) = P v := DFunLike.congr_fun hP.isIdempotentElem v
  have hh : ⟪P v, P v⟫_ℂ = ev v P := by
    rw [← P.adjoint_inner_right, he, hp]
    rfl
  rw [← hh, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

/-- The selected setting weights and the missed setting probability sum
to one on the actual reached column. -/
theorem collection_setting_complement (v : Letters.E) (hv : ‖v‖ = 1) :
    (∑ s ∈ Z.settings, Z.weight s v) + ‖(1 - ∑ s ∈ Z.settings, Z.seen s) (Z.state v)‖ ^ 2 = 1 := by
  have hsum : (∑ s ∈ Z.settings, Z.weight s v) =
      (ev (Z.state v) (∑ s ∈ Z.settings, Z.seen s)).re := by
    simp only [ev, sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    exact (collection_projection_weight (Z.seen s) ⟨(Z.setting.1 s).2, (Z.setting.1 s).1⟩
      (Z.state v)).symm
  rw [hsum, ← collection_projection_weight _ (collection_settings_projection Z).one_sub]
  have hone : (ev (Z.state v) (1 : Op Z.K)).re = 1 := by
    rw [ev, one_apply_eq_self, inner_self_eq_norm_sq_to_K, Z.state.norm_map, hv]
    norm_num
  have hsub : ev (Z.state v) (1 - ∑ s ∈ Z.settings, Z.seen s) =
      ev (Z.state v) 1 - ev (Z.state v) (∑ s ∈ Z.settings, Z.seen s) := by
    simp only [ev, sub_apply, inner_sub_right]
  rw [hsub, Complex.sub_re, hone, add_sub_cancel]

/-- Assemble `oneCollection` on the original terminal split. The spatial
aperture, dates, uncollected setting probability and retimed column remain
calibrations of the actual field. -/
theorem oneCollection_of_joint {ε δ C e β γ : ℝ} (a : Z.tape.String)
    (joint : ErrorLE (isometry (actualAt A i h Z.col) ∘ Z.collect.pull) (isometry (collectionIdeal Z)) e)
    (legBudget : e ≤ δ) (angle : angularReach Z δ) (width : Z.width ≤ C)
    (date : |Z.col / R ^ 3 - QG.Canonical.BH.extinction B.pair F i| ≤ ε)
    (rank : Real.log (Fintype.card Z.tape.String) ≤ R ^ C)
    (oldDate : Z.tape.time Z.lastOld ∈ Set.Ico (QG.Canonical.BH.sourceEnd B.pair i - ε) (QG.Canonical.BH.sourceEnd B.pair i))
    (last : Z.Y.last ≤ Z.col / R ^ 3)
    (blank : predual Z.Y.blank (stateAt a) ≤ β) (hβ : β ≤ 1)
    (blankBudget : β * (2 + Real.log (Fintype.card Z.tape.String) - Real.log β) ≤ δ)
    (missed : ∀ v : Letters.E, ‖v‖ = 1 →
      ‖(1 - ∑ s ∈ Z.settings, Z.seen s) (Z.state v)‖ ^ 2 ≤ δ)
    (column : ∀ v : Letters.E, ‖v‖ = 1 →
      ∃ W : ∀ s, Lp (T.atKey s).join.total.E 2 (terminalMeasure (T.atKey s).frame.μ),
        (∀ s ∈ Z.settings, ∀ᵐ q ∂terminalMeasure (T.atKey s).frame.μ,
          W s q = idealExit N A i h s Z.col v q.1 q.2.1 q.2.2) ∧
        (∑ s ∈ Z.settings, ‖Z.view s (Z.state v) - W s‖ ^ 2) ≤ γ ^ 2)
    (columnBudget : γ ^ 2 ≤ δ ^ 2) : oneCollection Z ε δ C := by
  obtain ⟨⟨σ, hσ, X, Y, hleft, hleftBudget⟩, U, V, hright, hrightBudget⟩ :=
    collection_leg_errors Z joint
  obtain ⟨s, hs, hblank⟩ := collection_blank_entropy Z a hβ blank
  unfold oneCollection
  refine ⟨angle, width, date, rank, oldDate, last,
    ⟨σ, hσ, X, Y, hleft, hleftBudget.trans legBudget⟩,
    ⟨U, V, hright, hrightBudget.trans legBudget⟩, ⟨s, hs, hblank.trans blankBudget⟩,
    fun v hv => ?_⟩
  obtain ⟨W, hW, hcol⟩ := column v hv
  exact ⟨by linarith [collection_setting_complement Z v hv, missed v hv], W, hW, hcol.trans columnBudget⟩

end QG.Scalar.Evaporation
