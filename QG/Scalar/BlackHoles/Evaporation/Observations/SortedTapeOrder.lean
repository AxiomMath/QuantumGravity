import QG.Scalar.BlackHoles.Evaporation.Observations.SortedSectionClock
import QG.Canonical.BlackHoles.PaddedSort
import QG.Scalar.BlackHoles.Records.Memory.Inverse
import QG.Scalar.BlackHoles.Records.Memory.Readout
import QG.Scalar.BlackHoles.Records.Memory.Tensor
import QG.Scalar.BlackHoles.Records.Memory.Reference

/-! The padded tape order on the full sorted carrier. -/

noncomputable section

open MeasureTheory
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.ScalarModel.RecordTape
open QG.Canonical.BH.IdleLaw
open QG.Scalar.Records QG.Recognition QG.Witness

namespace QG.Scalar.Evaporation.SortedTapeOrder

open SortedSectionClock

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {R : ℝ}
  {T : Table B} {P : Tape} {settings : Finset (Live B)}
  {lastOld : Fin P.n} {release : Live B → ℕ → Fin P.n}
  (L : QG.Canonical.PaddedSort.Layout T R P settings lastOld release)

/-- The physical terminal sections are square integrable and have the
Kronecker Gram matrix within each retained setting. -/
structure SectionGram : Prop where
  memLp : ∀ s ∈ settings, ∀ a, L.accepts s a →
    MemLp (L.vector s a) 2 (terminalMeasure (T.atKey s).frame.μ)
  gram : ∀ s ∈ settings, ∀ a b, L.accepts s a → L.accepts s b →
    (∫ p, ⟪L.vector s a p, L.vector s b p⟫_ℂ ∂terminalMeasure (T.atKey s).frame.μ) =
      if a = b then 1 else 0

/-- All strings accepted at a retained setting of the fixed layout. -/
abbrev Accepted := {a : P.String // ∃ s ∈ settings, L.accepts s a}

variable (G : SectionGram L) (fail : Hilbert)

private def chosenSetting (a : Accepted L) : settings :=
  ⟨a.property.choose, a.property.choose_spec.1⟩

private theorem chosen_accepts (a : Accepted L) :
    L.accepts (chosenSetting L a).val a.val :=
  a.property.choose_spec.2

private def sectionVector {s : Live B} (hs : s ∈ settings) {a : P.String}
    (ha : L.accepts s a) : Section T s :=
  (G.memLp s hs a ha).toLp (L.vector s a)

private theorem sectionVector_ae {s : Live B} (hs : s ∈ settings) {a : P.String}
    (ha : L.accepts s a) :
    sectionVector L G hs ha =ᵐ[terminalMeasure (T.atKey s).frame.μ] L.vector s a :=
  (G.memLp s hs a ha).coeFn_toLp

private theorem sectionVector_inner {s : Live B} (hs : s ∈ settings) {a b : P.String}
    (ha : L.accepts s a) (hb : L.accepts s b) :
    ⟪sectionVector L G hs ha, sectionVector L G hs hb⟫_ℂ = if a = b then 1 else 0 := by
  rw [L2.inner_def, ← G.gram s hs a b ha hb]
  apply integral_congr_ae
  filter_upwards [sectionVector_ae L G hs ha, sectionVector_ae L G hs hb] with p hp hq
  rw [hp, hq]

/-- Insert each accepted tape string's physical wave in its unique setting. -/
def column (a : Accepted L) : (carrier T settings fail).E :=
  insert T settings fail (some (chosenSetting L a))
    (sectionVector L G (chosenSetting L a).property (chosen_accepts L a))

theorem view_column {s : Live B} (hs : s ∈ settings) (a : Accepted L) :
    view T settings fail s (column L G fail a) =ᵐ[terminalMeasure (T.atKey s).frame.μ]
      L.vector s a.val := by
  by_cases h : (chosenSetting L a).val = s
  · have step (t : settings) (ha : L.accepts t.val a.val) (he : (t : Live B) = s) :
        view T settings fail s (insert T settings fail (some t) (sectionVector L G t.property ha))
          =ᵐ[terminalMeasure (T.atKey s).frame.μ] L.vector s a.val := by
      have ht : t = ⟨s,hs⟩ := Subtype.ext he
      subst t
      rw [view_of_mem T settings fail hs, coordinate_insert T settings fail (some ⟨s,hs⟩)]
      exact sectionVector_ae L G hs ha
    exact step _ (chosen_accepts L a) h
  · have hn : ¬ L.accepts s a.val := fun ha => h (L.singleSetting (chosen_accepts L a) ha)
    have hk : (some ⟨s,hs⟩ : Index settings) ≠ some (chosenSetting L a) :=
      fun he => h (congrArg Subtype.val (Option.some.inj he)).symm
    simp only [view_of_mem T settings fail hs, column, coordinate_insert_of_ne T settings fail hk]
    filter_upwards [Lp.coeFn_zero (T.atKey s).join.total.E 2
      (terminalMeasure (T.atKey s).frame.μ)] with p hp
    simpa only [QG.Canonical.PaddedSort.Layout.vector, ite_eq_right hn] using (show (0 : Section T s) p = 0 from hp)

theorem failure_column (a : Accepted L) :
    SortedSectionClock.failure T settings fail (column L G fail a) = 0 := by
  unfold SortedSectionClock.failure column
  exact coordinate_insert_of_ne T settings fail (by simp) _

private theorem insertSection_inner (s t : settings) {a b : P.String}
    (ha : L.accepts s.val a) (hb : L.accepts t.val b) :
    ⟪insert T settings fail (some s) (sectionVector L G s.property ha),
      insert T settings fail (some t) (sectionVector L G t.property hb)⟫_ℂ =
        if a = b then 1 else 0 := by
  change ⟪lp.single (E := fun k => (block T settings fail k).E) 2 (some s)
      (sectionVector L G s.property ha),
    lp.single 2 (some t) (sectionVector L G t.property hb)⟫_ℂ = _
  rw [lp.inner_single_left]
  by_cases h : s = t
  · subst t
    rw [lp.single_apply_self, sectionVector_inner]
  · have hn : a ≠ b := fun he => h (Subtype.ext (L.singleSetting ha (he.symm ▸ hb)))
    have hk : (some s : Index settings) ≠ some t := fun he => h (Option.some.inj he)
    change ⟪sectionVector L G s.property ha,
      coordinate T settings fail (some s)
        (insert T settings fail (some t) (sectionVector L G t.property hb))⟫_ℂ = _
    rw [coordinate_insert_of_ne T settings fail hk, inner_zero_right, ite_eq_right hn]

private theorem column_inner (a b : Accepted L) :
    ⟪column L G fail a, column L G fail b⟫_ℂ = if a = b then 1 else 0 := by
  simpa only [column, Subtype.coe_inj] using
    insertSection_inner L G fail (chosenSetting L a) (chosenSetting L b)
      (chosen_accepts L a) (chosen_accepts L b)

private def registerIso {ι : Type} [Fintype ι] {K : Hilbert} (u : ι → K.E)
    (hu : Orthonormal ℂ u) : Iso (Register ι) K :=
  let b := EuclideanSpace.basisFun ι ℂ
  let g := b.toBasis.constr ℂ u
  g.isometryOfOrthonormal (v := b.toBasis) b.orthonormal (by
    have h : g ∘ b.toBasis = u := funext (b.toBasis.constr_basis ℂ u)
    exact h.symm ▸ hu)

private theorem registerIso_ket {ι : Type} [Fintype ι] {K : Hilbert}
    (u : ι → K.E) (hu : Orthonormal ℂ u) (a : ι) : registerIso u hu (ket a) = u a :=
  (EuclideanSpace.basisFun ι ℂ).toBasis.constr_basis ℂ u a

/-- Isometry of the accepted tape subregister into the full sorted carrier. -/
def acceptedIso : Iso (Register (Accepted L)) (carrier T settings fail) :=
  registerIso (column L G fail) (orthonormal_iff_ite.mpr (column_inner L G fail))

@[simp] theorem acceptedIso_ket (a : Accepted L) :
    acceptedIso L G fail (ket a) = column L G fail a :=
  registerIso_ket _ _ a

/-- The accepted labels keep their literal positions in the full tape. -/
def tapeIso : Iso (Register (Accepted L)) P.H :=
  labelIso ⟨Subtype.val, Subtype.val_injective⟩

@[simp] theorem tapeIso_ket (a : Accepted L) : tapeIso L (ket a) = ket a.val :=
  labelIso_ket _ a

private abbrev Padded := Register (Option (Accepted L))

private def someIso : Iso (Register (Accepted L)) (Padded L) :=
  labelIso ⟨some, fun _ _ h => Option.some.inj h⟩

private theorem someIso_ket (a : Accepted L) : someIso L (ket a) = ket (some a) :=
  labelIso_ket _ a

private theorem someIso_adjoint_none :
    (someIso L).toContinuousLinearMap.adjoint (ket none) = 0 := by
  apply eqByTotal (ket_total (Accepted L))
  intro a
  rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
  change ⟪someIso L (ket a), ket none⟫_ℂ = 0
  rw [someIso_ket, ket_inner, ite_eq_right (Option.some_ne_none a)]

private theorem someIso_adjoint_some (a : Accepted L) :
    (someIso L).toContinuousLinearMap.adjoint (ket (some a)) = ket a := by
  rw [← someIso_ket L a]
  exact adjointIso (someIso L) (ket a)

variable (u : fail.E) (hu : ‖u‖ = 1)

private def paddedColumn : Option (Accepted L) → (carrier T settings fail).E
  | none => insert T settings fail none u
  | some a => column L G fail a

private theorem paddedColumn_orthonormal (hu : ‖u‖ = 1) : Orthonormal ℂ (paddedColumn L G fail u) := by
  rw [orthonormal_iff_ite]
  intro a b
  cases a <;> cases b
  · change ⟪lp.single (E := fun k => (block T settings fail k).E) 2 none u,
      lp.single 2 none u⟫_ℂ = _
    rw [lp.inner_single_left, lp.single_apply_self, inner_self_eq_norm_sq_to_K, hu]
    simp
  · rename_i b
    change ⟪lp.single (E := fun k => (block T settings fail k).E) 2 none u,
      column L G fail b⟫_ℂ = _
    rw [lp.inner_single_left]
    change ⟪u, SortedSectionClock.failure T settings fail (column L G fail b)⟫_ℂ = _
    rw [failure_column L G fail b, inner_zero_right]
    simp
  · rename_i a
    change ⟪column L G fail a,
      lp.single (E := fun k => (block T settings fail k).E) 2 none u⟫_ℂ = _
    rw [lp.inner_single_right]
    change ⟪SortedSectionClock.failure T settings fail (column L G fail a), u⟫_ℂ = _
    rw [failure_column L G fail a, inner_zero_left, ite_eq_right (Option.some_ne_none a)]
  · simpa only [paddedColumn, Option.some.injEq] using column_inner L G fail _ _

private def paddedIso : Iso (Padded L) (carrier T settings fail) :=
  registerIso (paddedColumn L G fail u) (paddedColumn_orthonormal L G fail u hu)

private theorem paddedIso_ket (a : Option (Accepted L)) :
    paddedIso L G fail u hu (ket a) = paddedColumn L G fail u a :=
  registerIso_ket _ _ a

private theorem paddedIso_comp_someIso :
    (paddedIso L G fail u hu).comp (someIso L) = acceptedIso L G fail := by
  apply LinearIsometry.ext
  intro v
  have h : ((paddedIso L G fail u hu).comp (someIso L)).toContinuousLinearMap =
      (acceptedIso L G fail).toContinuousLinearMap := by
    apply onTotal (ket_total (Accepted L))
    intro a
    change paddedIso L G fail u hu (someIso L (ket a)) = acceptedIso L G fail (ket a)
    rw [someIso_ket, paddedIso_ket, acceptedIso_ket]
    rfl
  exact DFunLike.congr_fun h v

private def tapeLabel : Option (Accepted L) → P.String
  | none => L.defaults
  | some a => a.val

private def tapeColumn (a : Option (Accepted L)) : (joint P.H Bool).E :=
  (idleSplit P.String Bool).pair (ket (tapeLabel L a)) (ket a.isSome)

private theorem tapeColumn_orthonormal : Orthonormal ℂ (tapeColumn L) := by
  rw [orthonormal_iff_ite]
  intro a b
  rw [tapeColumn, tapeColumn, (idleSplit P.String Bool).inner, ket_inner, ket_inner]
  cases a <;> cases b <;> simp [tapeLabel, Subtype.coe_inj]

private def readTape : Channel (Padded L) P.H :=
  process (idleSplit P.String Bool).left
    (registerIso (tapeColumn L) (tapeColumn_orthonormal L))

private theorem readTape_entry (U : Op P.H) (a b : Option (Accepted L)) :
    ⟪ket a, (readTape L).pull U (ket b)⟫_ℂ =
      ⟪ket (tapeLabel L a), U (ket (tapeLabel L b))⟫_ℂ * ⟪ket a.isSome, ket b.isSome⟫_ℂ := by
  change ⟪ket a, sandwich
    (registerIso (tapeColumn L) (tapeColumn_orthonormal L)).toContinuousLinearMap
    ((idleSplit P.String Bool).left.pull U) (ket b)⟫_ℂ = _
  rw [sandwichEntry]
  change ⟪registerIso (tapeColumn L) (tapeColumn_orthonormal L) (ket a),
    (idleSplit P.String Bool).left.pull U
      (registerIso (tapeColumn L) (tapeColumn_orthonormal L) (ket b))⟫_ℂ = _
  rw [registerIso_ket, registerIso_ket]
  rw [tapeColumn, tapeColumn, (idleSplit P.String Bool).first, (idleSplit P.String Bool).inner]

private def includeMap {H K : Hilbert} (V : Iso H K) : Op H →L[ℂ] Op K :=
  sandwich V.toContinuousLinearMap.adjoint

private theorem includeMap_apply {H K : Hilbert} (V : Iso H K) (U : Op H) :
    includeMap V U = includeOp V U := by
  change V.toContinuousLinearMap.adjoint.adjoint.comp (U.comp V.toContinuousLinearMap.adjoint) = _
  rw [ContinuousLinearMap.adjoint_adjoint]
  rfl

private theorem includeMap_one {H K : Hilbert} (V : Iso H K) :
    includeMap V 1 = projector V := by
  rw [includeMap_apply]
  apply ContinuousLinearMap.ext
  intro v
  change V ((1 : Op H) (V.toContinuousLinearMap.adjoint v)) = V (V.toContinuousLinearMap.adjoint v)
  rw [one_apply_eq_self]

private theorem includeMap_comp {H K M : Hilbert} (V : Iso K M) (W : Iso H K)
    (U : Op H) : includeMap V (includeMap W U) = includeMap (V.comp W) U := by
  simp only [includeMap_apply]
  apply ContinuousLinearMap.ext
  intro v
  change V (W (U (W.toContinuousLinearMap.adjoint (V.toContinuousLinearMap.adjoint v)))) =
    V (W (U ((V.toContinuousLinearMap.comp W.toContinuousLinearMap).adjoint v)))
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]

private theorem readTape_pull (U : Op P.H) :
    (readTape L).pull U = includeMap (someIso L) (isometry (tapeIso L) U) +
      ev (ket L.defaults) U • diag (none : Option (Accepted L)) := by
  apply op_ext_ket
  intro a b
  rw [readTape_entry, add_apply, inner_add_right, smul_apply, inner_smul_right,
    includeMap, sandwichEntry, diag, ketEntry, ket_inner]
  cases a <;> cases b
  · rw [someIso_adjoint_none L, inner_zero_left]
    simp [tapeLabel, ev]
  · rw [someIso_adjoint_none L, inner_zero_left]
    simp
  · rw [someIso_adjoint_none L, map_zero, inner_zero_right]
    simp
  · rename_i a b
    rw [someIso_adjoint_some L a, someIso_adjoint_some L b]
    have h : ⟪ket a, isometry (tapeIso L) U (ket b)⟫_ℂ =
        ⟪ket a.val, U (ket b.val)⟫_ℂ := by
      change ⟪ket a, sandwich (tapeIso L).toContinuousLinearMap U (ket b)⟫_ℂ = _
      rw [sandwichEntry]
      change ⟪tapeIso L (ket a), U (tapeIso L (ket b))⟫_ℂ = _
      rw [tapeIso_ket, tapeIso_ket]
    simp [tapeLabel, h]

private theorem padded_split :
    includeMap (someIso L) 1 + diag (none : Option (Accepted L)) = 1 := by
  have h := readTape_pull L (1 : Op P.H)
  rw [(readTape L).total] at h
  have h₁ : isometry (tapeIso L) (1 : Op P.H) = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    change (tapeIso L).toContinuousLinearMap.adjoint ((1 : Op P.H) (tapeIso L v)) = v
    rw [one_apply_eq_self, adjointIso]
  have h₂ : ev (ket L.defaults) (1 : Op P.H) = 1 := by
    rw [ev, one_apply_eq_self, ket_inner, ite_eq_left rfl]
  rw [h₁, h₂, one_smul] at h
  exact h.symm

private theorem readTape_default (U : Op P.H) :
    (stateAt (none : Option (Accepted L))).read ((readTape L).pull U) = ev (ket L.defaults) U := by
  have h : (stateAt (none : Option (Accepted L))).read ((readTape L).pull U) =
      ⟪ket none, (readTape L).pull U (ket none)⟫_ℂ :=
    pureRead (H := Padded L) _ _ _
  rw [h, readTape_entry, ket_inner]
  simp [ev, tapeLabel]

/-- The accepted columns keep their coherent tape labels. All other
input mass returns the literal default tape string. -/
def order : Channel (carrier T settings fail) P.H :=
  postChannel (inverseChannel (paddedIso L G fail u hu) (stateAt none)) (readTape L)

theorem order_pull (U : Op P.H) :
    (order L G fail u hu).pull U =
      includeOp (acceptedIso L G fail) (isometry (tapeIso L) U) +
        ev (ket L.defaults) U • (1 - projector (acceptedIso L G fail)) := by
  let V := paddedIso L G fail u hu
  have h := congrArg (includeMap V) (padded_split L)
  have hparts : projector (acceptedIso L G fail) +
      includeMap V (diag (none : Option (Accepted L))) = projector V := by
    change includeMap V (includeMap (someIso L) 1 + diag (none : Option (Accepted L))) =
      includeMap V 1 at h
    have hc : V.comp (someIso L) = acceptedIso L G fail := paddedIso_comp_someIso L G fail u hu
    rw [map_add, includeMap_comp V (someIso L) 1, hc, includeMap_one, includeMap_one] at h
    exact h
  rw [order, postChannel_pull, inverseChannel_pull, readTape_default, ← includeMap_apply,
    readTape_pull, map_add, map_smul, includeMap_comp, paddedIso_comp_someIso, includeMap_apply]
  rw [add_assoc, ← smul_add]
  have he : includeMap V (diag (none : Option (Accepted L))) + (1 - projector V) =
      1 - projector (acceptedIso L G fail) := by
    rw [← hparts]
    abel
  rw [he]

/-- On the accepted subspace the order is the coherent compression of
the full tape observable, with all accepted off-diagonal entries retained. -/
theorem order_on_accepted (U : Op P.H) (v : (Register (Accepted L)).E) :
    (order L G fail u hu).pull U (acceptedIso L G fail v) =
      acceptedIso L G fail (isometry (tapeIso L) U v) := by
  rw [order_pull, add_apply, includeApply, smul_apply]
  have he : (1 - projector (acceptedIso L G fail)) (acceptedIso L G fail v) = 0 := by
    change acceptedIso L G fail v -
      acceptedIso L G fail ((acceptedIso L G fail).toContinuousLinearMap.adjoint
        (acceptedIso L G fail v)) = 0
    rw [adjointIso, sub_self]
  rw [he, smul_zero, add_zero]

theorem order_on_column (U : Op P.H) (a : Accepted L) :
    (order L G fail u hu).pull U (column L G fail a) =
      acceptedIso L G fail (isometry (tapeIso L) U (ket a)) := by
  rw [← acceptedIso_ket L G fail a, order_on_accepted]

/-- The complement has the same reading on every vector, including the
failure fibre and all unused directions in the retained fibres. -/
theorem order_on_complement (U : Op P.H) (v : (carrier T settings fail).E)
    (hv : (acceptedIso L G fail).toContinuousLinearMap.adjoint v = 0) :
    (order L G fail u hu).pull U v = ev (ket L.defaults) U • v := by
  rw [order_pull]
  change acceptedIso L G fail (isometry (tapeIso L) U
      ((acceptedIso L G fail).toContinuousLinearMap.adjoint v)) +
    ev (ket L.defaults) U • (v - acceptedIso L G fail
      ((acceptedIso L G fail).toContinuousLinearMap.adjoint v)) = _
  simp [hv]

theorem order_on_failure (U : Op P.H) (z : fail.E) :
    (order L G fail u hu).pull U (insert T settings fail none z) =
      ev (ket L.defaults) U • insert T settings fail none z := by
  apply order_on_complement
  apply eqByTotal (ket_total (Accepted L))
  intro a
  rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
  change ⟪acceptedIso L G fail (ket a),
    lp.single (E := fun k => (block T settings fail k).E) 2 none z⟫_ℂ = 0
  rw [acceptedIso_ket, lp.inner_single_right]
  change ⟪SortedSectionClock.failure T settings fail (column L G fail a), z⟫_ℂ = 0
  rw [failure_column, inner_zero_left]

end QG.Scalar.Evaporation.SortedTapeOrder
