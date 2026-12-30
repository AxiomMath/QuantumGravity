import QG.Scalar.BlackHoles.Microscopic.Partners.VisitPortModes
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitExit
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

/-! Finite-slot Fock inputs and vacuum incidence in the stationary walk. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Boson QG.Recognition
open scoped Classical InnerProductSpace ENNReal Topology

namespace QG.Scalar.Microscopic

variable {s : IdleLaw.Setting} {F : Barrier} {c : Constants} (x : Realized c)
  (H : Harmonics) (d : Mesh s) (hs : 0 < spacing s)

private abbrev SlotMode := VisitPositiveBin × ℤ

private abbrev fullWave (i : SlotMode) : Amp := IdleLaw.wave c H d i.1.val i.2

include hs in
private theorem fullWave_valid (i : SlotMode) : Amplitude (fullWave (c := c) H d i) :=
  visitWave_valid d hs c H i.1.val i.1.property i.2

include hs in
private theorem fullWave_gram (i j : SlotMode) :
    pairAmp (fullWave (c := c) H d i) (fullWave (c := c) H d j) = if i = j then 1 else 0 := by
  rw [visitWave_orthonormal d hs c H _ _ i.1.property j.1.property]
  simp only [Prod.ext_iff, Subtype.ext_iff]

abbrev visitPhysicalSlot : Columns x.H VisitSlotWord :=
  visitSlot x H d
    (fun i => fullWave_valid H d hs (i, 0))
    (fun i j => by simpa only [Prod.mk.injEq, and_true] using fullWave_gram (c := c) H d hs (i, 0) (j, 0))

abbrev visitVacuumWord : VisitSlotWord := ⟨0, by simp⟩

/-- The closed Fock span allowing the indicated integer slots and the
entire one-particle complement of the port family. -/
def visitSlotSpace (p : ℤ → Prop) : Submodule ℂ x.H.E :=
  visitCoherentSubspace (visitSectors x) (fullWave (c := c) H d) (fun i => p i.2)

private theorem visitSlotSpace_mono {p q : ℤ → Prop} (h : ∀ n, p n → q n) :
    visitSlotSpace x H d p ≤ visitSlotSpace x H d q := by
  apply closure_minimal _ (Submodule.isClosed_topologicalClosure _)
  apply Submodule.span_le.mpr
  rintro _ ⟨f, hf, hcut, rfl⟩
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span
    ⟨f, hf, fun i hi => hcut i (fun hp => hi (h i.2 hp)), rfl⟩)

theorem visitSlotSpace_vacuum :
    Set.range ((visitPhysicalSlot x H d hs).V visitVacuumWord) =
      (visitSlotSpace x H d (· ≠ 0) : Set x.H.E) := by
  rw [visitSlot_zero_range]
  unfold visitSlotSpace visitCoherentSubspace
  change closure ((Submodule.span ℂ {v | ∃ f, Amplitude f ∧
      (∀ i : VisitPositiveBin, pairAmp (IdleLaw.wave c H d i.val 0) f = 0) ∧
      v = x.F.expVec f}) : Set x.H.E) = _
  rw [Submodule.topologicalClosure_coe]
  apply congrArg closure
  apply congrArg (fun A : Set x.H.E => (Submodule.span ℂ A : Set x.H.E))
  ext v
  constructor
  · rintro ⟨f, hf, hcut, rfl⟩
    refine ⟨f, hf, ?_, (visitSectors_expVec x f hf).symm⟩
    rintro ⟨i, n⟩ hn
    have hn' : n = 0 := not_ne_iff.mp hn
    subst n
    exact hcut i
  · rintro ⟨f, hf, hcut, rfl⟩
    exact ⟨f, hf, fun i => hcut (i, 0) (by simp), visitSectors_expVec x f hf⟩

private abbrev slotProjection (p : ℤ → Prop) : x.H.E →L[ℂ] x.H.E :=
  visitCoherentProjection (visitSectors x) (fullWave (c := c) H d) (fun i => p i.2)

private theorem slotProjection_fixed (p : ℤ → Prop) (v : x.H.E) :
    slotProjection x H d p v = v ↔ v ∈ visitSlotSpace x H d p :=
  visitCoherentProjection_eq_self _ _ _ _

private theorem slotProjection_inner (p : ℤ → Prop) (v w : x.H.E) :
    ⟪slotProjection x H d p v, w⟫_ℂ = ⟪v, slotProjection x H d p w⟫_ℂ :=
  visitCoherentProjection_inner _ _ _ _ _

include hs in
/-- The one-period free action advances every allowed time by one. -/
theorem visitSlotSpace_shift (p : ℤ → Prop) {v : x.H.E}
    (hv : v ∈ visitSlotSpace x H d p) :
    visitFree d x v ∈ visitSlotSpace x H d (fun n => p (n - 1)) := by
  let Z := visitSlotSpace x H d (fun n => p (n - 1))
  have hh : Submodule.span ℂ {v | ∃ f, Amplitude f ∧
      (∀ i : SlotMode, ¬p i.2 → pairAmp (fullWave (c := c) H d i) f = 0) ∧
      v = (visitSectors x).expVec f} ≤ Z.comap (visitFree d x).toLinearEquiv.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, hcut, rfl⟩
    have hm := visitFreeAmplitude_valid (c := c) d hf
    change visitFree d x ((visitSectors x).expVec f) ∈ Z
    rw [visitSectors_expVec x f hf, visitFree_expVec d x f hf]
    apply Submodule.le_topologicalClosure _
    apply Submodule.subset_span
    refine ⟨visitFreeAmplitude (c := c) d f, hm, ?_, (visitSectors_expVec x _ hm).symm⟩
    intro i hi
    have hp := visitFreeAmplitude_pair (c := c) d hs H i.1.val (i.2 - 1) f
    rw [sub_add_cancel] at hp
    exact hp.trans (hcut (i.1, i.2 - 1) hi)
  exact closure_minimal hh ((Submodule.isClosed_topologicalClosure _).preimage
    (visitFree d x).continuous) hv

private abbrev finiteWindow (N : ℕ) (n : ℤ) : Prop := -(N : ℤ) ≤ n ∧ n ≤ N

private theorem visitWindow_mono : Monotone (fun N => visitSlotSpace x H d (finiteWindow N)) := by
  intro M N h
  apply visitSlotSpace_mono
  intro t ht
  have hc : (M : ℤ) ≤ (N : ℤ) := by exact_mod_cast h
  exact ⟨(neg_le_neg hc).trans ht.1, ht.2.trans hc⟩

/-- The increasing union of bounded-slot Fock spaces. -/
def visitFiniteFock : Submodule ℂ x.H.E := ⨆ N : ℕ, visitSlotSpace x H d (finiteWindow N)

theorem visitFiniteFock_mem (v : x.H.E) :
    v ∈ visitFiniteFock x H d ↔ ∃ N : ℕ, v ∈ visitSlotSpace x H d (finiteWindow N) :=
  Submodule.mem_iSup_of_directed _ (visitWindow_mono x H d).directed_le

include hs in
/-- Finite-slot inputs approximate the full physical Fock space in Hilbert
norm, including the complementary freely moving modes. -/
theorem visitFiniteFock_dense : Dense (visitFiniteFock x H d : Set x.H.E) := by
  apply Dense.of_closure
  apply ((totalSpan _).mp (physicalCoherent_total (fullWave (c := c) H d)
    (fullWave_valid H d hs) (visitSectors x))).mono
  change _ ≤ (visitFiniteFock x H d).topologicalClosure
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨z, r⟩, rfl⟩
  let N := z.support.sup fun i : SlotMode => i.2.natAbs
  apply Submodule.le_topologicalClosure _
  apply (visitFiniteFock_mem x H d _).mpr
  refine ⟨N, Submodule.le_topologicalClosure _ (Submodule.subset_span
    ⟨portSum (fullWave (c := c) H d) z + r.val.val,
      amplitude_add (portSum_valid _ (fullWave_valid H d hs) z) r.val.property, ?_, rfl⟩)⟩
  intro i hi
  rw [pair_add_right (portSum_valid _ (fullWave_valid H d hs) z) r.val.property
    (fullWave_valid H d hs i), pairAmp_portSum_right _ (fullWave_valid H d hs)
      (fullWave_gram H d hs), r.property, add_zero]
  by_contra hn
  have hb : i.2.natAbs ≤ N := Finset.le_sup (f := fun j : SlotMode => j.2.natAbs)
    (Finsupp.mem_support_iff.mpr hn)
  exact hi (by dsimp [finiteWindow]; omega)


private theorem slotProjection_columns (p : ℤ → Prop) (hp : p 0)
    (v : (visitPhysicalSlot x H d hs).rem.E) :
    ∃ u : (visitPhysicalSlot x H d hs).rem.E, ∀ ν,
      slotProjection x H d p ((visitPhysicalSlot x H d hs).V ν v) =
        (visitPhysicalSlot x H d hs).V ν u := by
  let A := visitPhysicalSlot x H d hs
  let P := slotProjection x H d p
  let R := slotProjection x H d (· ≠ 0)
  have hv : R (A.V visitVacuumWord v) = A.V visitVacuumWord v := by
    apply (slotProjection_fixed x H d _ _).mpr
    change A.V visitVacuumWord v ∈ (visitSlotSpace x H d (· ≠ 0) : Set x.H.E)
    rw [← visitSlotSpace_vacuum x H d hs]
    exact Set.mem_range_self _
  have hh := DFunLike.congr_fun (visitCoherentProjection_commute (visitSectors x)
    (fullWave (c := c) H d) (fullWave_valid H d hs) (fullWave_gram H d hs)
    (fun i => p i.2) (fun i => i.2 ≠ 0)) (A.V visitVacuumWord v)
  change P (R (A.V visitVacuumWord v)) = R (P (A.V visitVacuumWord v)) at hh
  rw [hv] at hh
  have hm : P (A.V visitVacuumWord v) ∈ Set.range (A.V visitVacuumWord) := by
    rw [show Set.range (A.V visitVacuumWord) = (visitSlotSpace x H d (· ≠ 0) : Set x.H.E) from
      visitSlotSpace_vacuum x H d hs]
    exact (slotProjection_fixed x H d _ _).mp hh.symm
  obtain ⟨u, hu⟩ := hm
  refine ⟨u, fun ν => ?_⟩
  apply eqByTotal (physicalCoherent_total (fullWave (c := c) H d)
    (fullWave_valid H d hs) (visitSectors x))
  rintro ⟨z, r⟩
  let e := fullWave (c := c) H d
  let f := portSum e z + r.val.val
  let f' := portSum e (z.filter (fun i => p i.2)) + r.val.val
  have hf : Amplitude f := amplitude_add (portSum_valid _ (fullWave_valid H d hs) _) r.val.property
  have hf' : Amplitude f' := amplitude_add (portSum_valid _ (fullWave_valid H d hs) _) r.val.property
  have hP : P ((visitSectors x).expVec f) = (visitSectors x).expVec f' :=
    visitCoherentProjection_filter (visitSectors x) e (fullWave_valid H d hs)
      (fullWave_gram H d hs) (fun i => p i.2) z r
  have hcoeff (i : VisitPositiveBin) :
      pairAmp (e (i, 0)) f' = pairAmp (e (i, 0)) f := by
    dsimp only [f, f']
    rw [pair_add_right (portSum_valid _ (fullWave_valid H d hs) _) r.val.property
      (fullWave_valid H d hs (i, 0)),
      pair_add_right (portSum_valid _ (fullWave_valid H d hs) _) r.val.property
      (fullWave_valid H d hs (i, 0)),
      pairAmp_portSum_right _ (fullWave_valid H d hs) (fullWave_gram H d hs),
      pairAmp_portSum_right _ (fullWave_valid H d hs) (fullWave_gram H d hs),
      Finsupp.filter_apply_pos (fun j : SlotMode => p j.2) z (a := (i, 0)) hp]
  have hwords : insertions c H d f' ν.val = insertions c H d f ν.val := by
    apply Finset.prod_congr rfl
    intro i hi
    have hc : pairAmp (IdleLaw.wave c H d i 0) f' = pairAmp (IdleLaw.wave c H d i 0) f :=
      hcoeff ⟨i, ν.property i hi⟩
    exact congrArg (fun a : ℂ => a ^ ν.val i / (Real.sqrt (ν.val i).factorial : ℂ)) hc
  change ⟪(visitSectors x).expVec f, P (A.V ν v)⟫_ℂ =
    ⟪(visitSectors x).expVec f, A.V ν u⟫_ℂ
  rw [← inner_conj_symm ((visitSectors x).expVec f) (P (A.V ν v)),
    ← inner_conj_symm ((visitSectors x).expVec f) (A.V ν u)]
  congr 1
  rw [slotProjection_inner, hP, visitSectors_expVec x f' hf', visitSectors_expVec x f hf,
    visitSlot_allocation _ _ _ _ _ _ _ hf', visitSlot_allocation _ _ _ _ _ _ _ hf,
    hwords, ← visitSectors_expVec x f' hf', ← visitSectors_expVec x f hf,
    ← hP, ← slotProjection_inner, hu]

variable (g : Gates F d)

private abbrev BodyColumnIndex := VisitBodyIndex d × VisitSlotWord

private abbrev bodyColumn (i : BodyColumnIndex d) (v : (visitPhysicalSlot x H d hs).rem.E) :
    (visitHilbert d x.H).E :=
  visitBody d x.H i.1.1 i.1.2 ((visitPhysicalSlot x H d hs).V i.2 v)

private theorem bodyColumn_total :
    Total (fun t : (BodyColumnIndex d) × (visitPhysicalSlot x H d hs).rem.E =>
      bodyColumn x H d hs t.1 t.2) := by
  rw [totalSpan]
  let Z := (Submodule.span ℂ (Set.range (fun t : (BodyColumnIndex d) ×
    (visitPhysicalSlot x H d hs).rem.E => bodyColumn x H d hs t.1 t.2))).topologicalClosure
  apply Dense.of_closure
  apply (visitBody_dense d x.H).mono
  change _ ≤ Z
  apply Submodule.span_le.mpr
  intro y hy
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hy
  obtain ⟨j, v, rfl⟩ := Set.mem_iUnion.mp hm
  let B := visitBody d x.H m j
  have hsub : Submodule.span ℂ (⋃ ν, Set.range ((visitPhysicalSlot x H d hs).V ν)) ≤
      Z.comap B.toLinearMap := by
    apply Submodule.span_le.mpr
    intro a ha
    obtain ⟨ν, u, rfl⟩ := Set.mem_iUnion.mp ha
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨((⟨m, j⟩, ν), u), rfl⟩)
  exact closure_minimal hsub ((Submodule.isClosed_topologicalClosure _).preimage B.continuous)
    ((visitPhysicalSlot x H d hs).total v)

private abbrev bodyProjection (p : ℤ → Prop) :=
  amplify (VisitBodyIndex d) (slotProjection x H d p)

private theorem bodyProjection_inner (p : ℤ → Prop) (v w : (visitHilbert d x.H).E) :
    ⟪bodyProjection x H d p v, w⟫_ℂ = ⟪v, bodyProjection x H d p w⟫_ℂ := by
  rw [← (lp.hasSum_inner (𝕜 := ℂ) _ _).tsum_eq, ← (lp.hasSum_inner (𝕜 := ℂ) v _).tsum_eq]
  apply tsum_congr
  intro i
  exact slotProjection_inner x H d p (v i) (w i)

private theorem bodyProjection_col (p : ℤ → Prop) (i : BodyColumnIndex d)
    (v u : (visitPhysicalSlot x H d hs).rem.E)
    (h : slotProjection x H d p ((visitPhysicalSlot x H d hs).V i.2 v) =
      (visitPhysicalSlot x H d hs).V i.2 u) :
    bodyProjection x H d p (bodyColumn x H d hs i v) = bodyColumn x H d hs i u := by
  apply lp.ext
  funext j
  change slotProjection x H d p ((visitBody d x.H i.1.1 i.1.2
    ((visitPhysicalSlot x H d hs).V i.2 v)) j) =
      (visitBody d x.H i.1.1 i.1.2 ((visitPhysicalSlot x H d hs).V i.2 u)) j
  rw [visitBody_apply, visitBody_apply]
  by_cases hj : j = i.1
  · subst j
    simpa only [lp.single_apply_self] using h
  · rw [lp.single_apply_ne _ _ _ hj, lp.single_apply_ne _ _ _ hj, map_zero]

/-- Contact commutes with removal of all occupations in any specified
collection of slots disjoint from slot zero. -/
theorem visitContact_slotProjection (p : ℤ → Prop) (hp : p 0) (v : (visitHilbert d x.H).E) :
    bodyProjection x H d p (visitContact g (visitPhysicalSlot x H d hs) v) =
      visitContact g (visitPhysicalSlot x H d hs) (bodyProjection x H d p v) := by
  let P := bodyProjection x H d p
  let C := visitContact g (visitPhysicalSlot x H d hs)
  have he : P.comp (unitaryOp C) = (unitaryOp C).comp P := by
    apply onTotal (bodyColumn_total x H d hs)
    rintro ⟨i, u⟩
    apply eqByTotal (bodyColumn_total x H d hs)
    rintro ⟨j, w⟩
    obtain ⟨u', hu⟩ := slotProjection_columns x H d hs p hp u
    obtain ⟨w', hw⟩ := slotProjection_columns x H d hs p hp w
    change ⟪bodyColumn x H d hs j w, P (C (bodyColumn x H d hs i u))⟫_ℂ =
      ⟪bodyColumn x H d hs j w, C (P (bodyColumn x H d hs i u))⟫_ℂ
    rw [← bodyProjection_inner, bodyProjection_col x H d hs p j w w' (hw j.2),
      bodyProjection_col x H d hs p i u u' (hu i.2)]
    unfold bodyColumn
    dsimp only [C]
    rw [visitContact_matrix, visitContact_matrix]
    congr 1
    let V := (visitPhysicalSlot x H d hs).V visitVacuumWord
    rw [← V.inner_map_map w' u, ← V.inner_map_map w u']
    exact (congrArg (fun y => ⟪y, V u⟫_ℂ) (hw visitVacuumWord).symm).trans
      ((slotProjection_inner x H d p (V w) (V u)).trans
        (congrArg (fun y => ⟪V w, y⟫_ℂ) (hu visitVacuumWord)))
  exact DFunLike.congr_fun he v


/-- The slot restriction in every body coordinate. -/
def visitBodySpace (p : ℤ → Prop) : Submodule ℂ (visitHilbert d x.H).E where
  carrier := {v | ∀ i, v i ∈ visitSlotSpace x H d p}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' := fun hv hw i => Submodule.add_mem _ (hv i) (hw i)
  smul_mem' := fun a _ hv i => Submodule.smul_mem _ a (hv i)

private theorem visitBodySpace_mono {p q : ℤ → Prop} (h : ∀ n, p n → q n) :
    visitBodySpace x H d p ≤ visitBodySpace x H d q :=
  fun _ hv i => visitSlotSpace_mono x H d h (hv i)

private theorem visitBodySpace_fixed (p : ℤ → Prop) (v : (visitHilbert d x.H).E) :
    bodyProjection x H d p v = v ↔ v ∈ visitBodySpace x H d p := by
  constructor
  · intro h i
    apply (slotProjection_fixed x H d p _).mp
    exact congrArg (fun w : (visitHilbert d x.H).E => w i) h
  · intro h
    apply lp.ext
    exact funext fun i => (slotProjection_fixed x H d p _).mpr (h i)

private theorem visitContact_support (p : ℤ → Prop) (hp : p 0)
    {v : (visitHilbert d x.H).E} (hv : v ∈ visitBodySpace x H d p) :
    visitContact g (visitPhysicalSlot x H d hs) v ∈ visitBodySpace x H d p := by
  apply (visitBodySpace_fixed x H d p _).mp
  rw [visitContact_slotProjection x H d hs g p hp, (visitBodySpace_fixed x H d p v).mpr hv]

/-- The exact order of one visit in the canonical walk. -/
def visitStep : Unitary (visitHilbert d x.H) (visitHilbert d x.H) :=
  (visitContact g (visitPhysicalSlot x H d hs)).trans (visitFreeLift d (visitFree d x))

/-- A contact can introduce occupation at slot zero only. The following
free step advances the lower bound by one. -/
theorem visitStep_support (t : ℤ) {v : (visitHilbert d x.H).E}
    (hv : v ∈ visitBodySpace x H d (t ≤ ·)) :
    visitStep x H d hs g v ∈ visitBodySpace x H d (min t 0 + 1 ≤ ·) := by
  have hv' := visitBodySpace_mono x H d (fun _ h => (min_le_left t 0).trans h) hv
  have hc := visitContact_support x H d hs g (fun n => min t 0 ≤ n) (min_le_right t 0) hv'
  intro i
  change visitFree d x ((visitContact g (visitPhysicalSlot x H d hs) v) i) ∈ _
  exact visitSlotSpace_mono x H d (fun n h => by change min t 0 ≤ n - 1 at h; omega)
    (visitSlotSpace_shift x H d hs _ (hc i))

/-- A finite lower bound on the initial occupied slots gives an explicit
last possible incident step, uniformly over every body coordinate. -/
theorem visitStep_iterate_support (t : ℤ) (k : ℕ) {v : (visitHilbert d x.H).E}
    (hv : v ∈ visitBodySpace x H d (t ≤ ·)) :
    (visitStep x H d hs g)^[k] v ∈ visitBodySpace x H d (min (t + k) 1 ≤ ·) := by
  induction k with
  | zero =>
      simp only [Function.iterate_zero_apply, Nat.cast_zero, add_zero]
      exact visitBodySpace_mono x H d (fun _ h => (min_le_left t 1).trans h) hv
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have he : min (min (t + (k : ℤ)) 1) 0 + 1 = min (t + ((k + 1 : ℕ) : ℤ)) 1 := by
        push_cast
        omega
      have hstep := visitStep_support x H d hs g (min (t + (k : ℤ)) 1)
        (v := (visitStep x H d hs g)^[k] v) ih
      rwa [he] at hstep

/-- Simultaneous finite windows of field slots over the body Hilbert sum. -/
def visitFiniteInputs : Submodule ℂ (visitHilbert d x.H).E :=
  ⨆ N : ℕ, visitBodySpace x H d (finiteWindow N)

theorem visitFiniteInputs_mem (v : (visitHilbert d x.H).E) :
    v ∈ visitFiniteInputs x H d ↔
      ∃ N : ℕ, v ∈ visitBodySpace x H d (finiteWindow N) := by
  apply Submodule.mem_iSup_of_directed
  apply Monotone.directed_le
  intro M N h _ hv i
  exact visitWindow_mono x H d h (hv i)

include hs in
theorem visitFiniteInputs_dense : Dense (visitFiniteInputs x H d : Set (visitHilbert d x.H).E) := by
  apply Dense.of_closure
  apply (visitBody_dense d x.H).mono
  change _ ≤ (visitFiniteInputs x H d).topologicalClosure
  apply Submodule.span_le.mpr
  intro y hy
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hy
  obtain ⟨j, v, rfl⟩ := Set.mem_iUnion.mp hm
  let B := visitBody d x.H m j
  apply closure_minimal (s := (visitFiniteFock x H d : Set x.H.E))
    (t := B ⁻¹' (visitFiniteInputs x H d).topologicalClosure)
    _ ((Submodule.isClosed_topologicalClosure _).preimage B.continuous)
    (visitFiniteFock_dense x H d hs v)
  intro w hw
  obtain ⟨N, hN⟩ := (visitFiniteFock_mem x H d w).mp hw
  apply Submodule.le_topologicalClosure _
  apply (visitFiniteInputs_mem x H d _).mpr
  refine ⟨N, fun i => ?_⟩
  change (visitBody d x.H m j w) i ∈ _
  rw [visitBody_apply]
  by_cases hi : i = ⟨m, j⟩
  · rw [hi, lp.single_apply_self]
    exact hN
  · rw [lp.single_apply_ne _ _ _ hi]
    exact Submodule.zero_mem _

theorem visitFiniteInputs_eventually (v : (visitHilbert d x.H).E)
    (hv : v ∈ visitFiniteInputs x H d) :
    ∀ᶠ n : ℕ in atTop, (visitStep x H d hs g)^[n] v ∈ visitBodySpace x H d (1 ≤ ·) := by
  obtain ⟨N, hN⟩ := (visitFiniteInputs_mem x H d v).mp hv
  refine eventually_atTop.mpr ⟨N + 1, fun n hn => ?_⟩
  have h := visitStep_iterate_support x H d hs g (-(N : ℤ)) n
    (visitBodySpace_mono x H d (fun _ h => h.1) hN)
  apply visitBodySpace_mono x H d _ h
  intro a ha
  omega

/-- On a ground-body state with slot zero empty, the contact is the identity. -/
theorem visitContact_empty {w : x.H.E} (hw : w ∈ visitSlotSpace x H d (· ≠ 0)) :
    visitContact g (visitPhysicalSlot x H d hs) (visitEmpty d x.H w) = visitEmpty d x.H w := by
  change w ∈ (visitSlotSpace x H d (· ≠ 0) : Set x.H.E) at hw
  rw [← visitSlotSpace_vacuum x H d hs] at hw
  obtain ⟨u, rfl⟩ := hw
  let j : Fin (dimension d 0) := ⟨0, by simp [visit_dimension_zero]⟩
  let V := (visitPhysicalSlot x H d hs).V visitVacuumWord
  let b := visitBody d x.H 0 j (V u)
  let C := visitContact g (visitPhysicalSlot x H d hs)
  change C b = b
  have h := visitContact_matrix g (visitPhysicalSlot x H d hs) 0 0 j j visitVacuumWord visitVacuumWord u u
  change ⟪b, C b⟫_ℂ = g.C (0, 0, 0) (0, 0, 0) * ⟪u, u⟫_ℂ at h
  rw [g.ground, one_mul] at h
  apply eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℂ) (by rw [C.norm_map])
  rw [← inner_conj_symm, RCLike.conj_re, h, inner_self_eq_norm_sq_to_K]
  rw [(visitBody d x.H 0 j).norm_map, V.norm_map]
  change Complex.re ((‖u‖ : ℂ) ^ 2) = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

include hs in
private theorem visitFree_positive {w : x.H.E} (hw : w ∈ visitSlotSpace x H d (1 ≤ ·)) :
    visitFree d x w ∈ visitSlotSpace x H d (1 ≤ ·) :=
  visitSlotSpace_mono x H d (fun _ h => by
    change (1 : ℤ) ≤ _ - 1 at h
    omega) (visitSlotSpace_shift x H d hs _ hw)

private theorem visitStep_empty_positive {w : x.H.E} (hw : w ∈ visitSlotSpace x H d (1 ≤ ·)) :
    visitStep x H d hs g (visitEmpty d x.H w) = visitEmpty d x.H (visitFree d x w) := by
  change visitFreeLift d (visitFree d x) (visitContact g (visitPhysicalSlot x H d hs)
    (visitEmpty d x.H w)) = _
  rw [visitContact_empty x H d hs g
    (visitSlotSpace_mono x H d (fun _ _ => by omega) hw)]
  exact visitFreeLift_body d _ 0 _ w

/-- Once the empty component is entirely past the contact, it always
follows the same free unitary. -/
theorem visitStep_empty_iterate {w : x.H.E} (hw : w ∈ visitSlotSpace x H d (1 ≤ ·)) (k : ℕ) :
    (visitStep x H d hs g)^[k] (visitEmpty d x.H w) =
      visitEmpty d x.H ((visitFree d x)^[k] w) := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply (visitStep x H d hs g),
        visitStep_empty_positive x H d hs g hw, ih (visitFree_positive x H d hs hw),
        Function.iterate_succ_apply (visitFree d x)]

private theorem visitEmpty_adjoint_coord (v : (visitHilbert d x.H).E) :
    (visitEmpty d x.H).toContinuousLinearMap.adjoint v =
      v ⟨0, ⟨0, by simp [visit_dimension_zero]⟩⟩ := by
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact lp.inner_single_left _ _ _

/-- The free-tail premise of the strong outgoing wave operator on the
dense finite-slot input space. -/
theorem visitFiniteInputs_empty_free (v : (visitHilbert d x.H).E) (hv : v ∈ visitFiniteInputs x H d) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      (visitStep x H d hs g)^[k] (visitEmpty d x.H
        ((visitEmpty d x.H).toContinuousLinearMap.adjoint ((visitStep x H d hs g)^[n] v))) =
      visitEmpty d x.H ((visitFree d x)^[k]
        ((visitEmpty d x.H).toContinuousLinearMap.adjoint ((visitStep x H d hs g)^[n] v))) := by
  filter_upwards [visitFiniteInputs_eventually x H d hs g v hv] with n hn
  intro k
  apply visitStep_empty_iterate x H d hs g _ k
  rw [visitEmpty_adjoint_coord]
  exact hn _

include hs in
private theorem visitFree_iterate_support (t : ℤ) (k : ℕ) {w : x.H.E}
    (hw : w ∈ visitSlotSpace x H d (t ≤ ·)) :
    (visitFree d x)^[k] w ∈ visitSlotSpace x H d (t + k ≤ ·) := by
  induction k with
  | zero => simpa only [Nat.cast_zero, add_zero, Function.iterate_zero_apply] using hw
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      apply visitSlotSpace_mono x H d _ (visitSlotSpace_shift x H d hs _ ih)
      intro n hn
      change t + (k : ℤ) ≤ n - 1 at hn
      omega

/-- Finite outgoing vectors have the eventual free orbit needed to use
the preimage (U^{-n}P_0^*S^n w) in the strong exit construction. -/
theorem visitFiniteFock_outgoing_free (w : x.H.E) (hw : w ∈ visitFiniteFock x H d) :
    ∃ n : ℕ, ∀ k : ℕ,
      (visitStep x H d hs g)^[k] (visitEmpty d x.H ((visitFree d x)^[n] w)) =
        visitEmpty d x.H ((visitFree d x)^[k + n] w) := by
  obtain ⟨N, hN⟩ := (visitFiniteFock_mem x H d w).mp hw
  refine ⟨N + 1, fun k => ?_⟩
  rw [Function.iterate_add_apply (visitFree d x) k (N + 1)]
  apply visitStep_empty_iterate x H d hs g _ k
  apply visitSlotSpace_mono x H d _ (visitFree_iterate_support x H d hs (-(N : ℤ)) (N + 1)
    (visitSlotSpace_mono x H d (fun _ h => h.1) hN))
  intro a ha
  omega

/-- Every finite-slot outgoing vector has an explicit inverse-shift
preimage whose extracted orbit is eventually equal to that vector. -/
theorem visitFiniteFock_outgoing_witness (w : x.H.E) (hw : w ∈ visitFiniteFock x H d) :
    ∃ n : ℕ, ∀ᶠ m : ℕ in atTop,
      visitExitAt (visitStep x H d hs g) (visitFree d x) (visitEmpty d x.H) m
        ((visitStep x H d hs g).symm^[n] (visitEmpty d x.H ((visitFree d x)^[n] w))) = w := by
  obtain ⟨n, hn⟩ := visitFiniteFock_outgoing_free x H d hs g w hw
  refine ⟨n, eventually_atTop.mpr ⟨n, fun m hm => ?_⟩⟩
  let U := visitStep x H d hs g
  let S := visitFree d x
  let E := visitEmpty d x.H
  let v := U.symm^[n] (E (S^[n] w))
  change visitExitAt U S E m v = w
  have hvinv : U^[n] v = E (S^[n] w) :=
    (show Function.LeftInverse U U.symm from U.apply_symm_apply).iterate n _
  have hE (a : x.H.E) : E.toContinuousLinearMap.adjoint (E a) = a := by
    exact DFunLike.congr_fun
      (E.toContinuousLinearMap.isometry_iff_adjoint_comp_self.mp E.isometry) a
  rw [visitExitAt_apply, show m = (m - n) + n by omega,
    Function.iterate_add_apply U, hvinv, hn, hE]
  exact (show Function.LeftInverse S.symm S from S.symm_apply_apply).iterate _ w

/-- The physical wave operator when the live component drains on the
dense finite-slot input space. Its free-tail and onto hypotheses follow
from the exact contact and shift. -/
theorem visitExit_of_finite_escape
    (hescape : ∀ v ∈ visitFiniteInputs x H d,
      Tendsto (fun n : ℕ => ‖liveResidual (visitEmpty d x.H) ((visitStep x H d hs g)^[n] v)‖)
        atTop (𝓝 0)) :
    ∃ out : Unitary (visitHilbert d x.H) x.H, ∀ v,
      Tendsto (fun n : ℕ =>
        visitExitAt (visitStep x H d hs g) (visitFree d x) (visitEmpty d x.H) n v) atTop (𝓝 (out v)) :=
  visitExit_exists (visitStep x H d hs g) (visitFree d x) (visitEmpty d x.H)
    (visitFiniteInputs x H d) (visitFiniteInputs_dense x H d hs)
    (visitFiniteFock x H d) (visitFiniteFock_dense x H d hs)
    hescape (visitFiniteInputs_empty_free x H d hs g) (visitFiniteFock_outgoing_free x H d hs g)

private theorem visitPast_finiteBody_dense (v : (visitHilbert d x.H).E)
    (hv : v ∈ visitBodySpace x H d (1 ≤ ·)) :
    v ∈ closure {w | w ∈ visitBodySpace x H d (1 ≤ ·) ∧
      ∃ M : ℕ, ∀ i : VisitBodyIndex d, M < i.1 → w i = 0} := by
  apply mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top v)
  apply Eventually.of_forall
  intro A
  constructor
  · apply Submodule.sum_mem
    intro j _ i
    change (lp.single (E := fun _ : VisitBodyIndex d => x.H.E) 2 j (v j)) i ∈ visitSlotSpace x H d (1 ≤ ·)
    by_cases hi : i = j
    · rw [hi, lp.single_apply_self]
      exact hv j
    · rw [lp.single_apply_ne _ _ _ hi]
      exact Submodule.zero_mem _
  · refine ⟨A.sup fun i : VisitBodyIndex d => i.1, fun i hi => ?_⟩
    rw [lp.coeFn_sum, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have hji : i ≠ j := by
      intro he
      subst j
      exact (not_lt_of_ge (Finset.le_sup (f := fun j : VisitBodyIndex d => j.1) hj)) hi
    exact lp.single_apply_ne _ _ _ hji

/-- For the finite-slot escape premise it suffices to establish drain
from strictly outgoing states whose body level is bounded. The reduction
uses Hilbert norm approximation after the final incident slot. -/
theorem visitFiniteInputs_escape_of_bounded_past
    (hbounded : ∀ w ∈ visitBodySpace x H d (1 ≤ ·),
      (∃ M : ℕ, ∀ i : VisitBodyIndex d, M < i.1 → w i = 0) →
      Tendsto (fun n : ℕ => ‖liveResidual (visitEmpty d x.H) ((visitStep x H d hs g)^[n] w)‖)
        atTop (𝓝 0)) (v : (visitHilbert d x.H).E) (hv : v ∈ visitFiniteInputs x H d) :
    Tendsto (fun n : ℕ => ‖liveResidual (visitEmpty d x.H) ((visitStep x H d hs g)^[n] v)‖)
      atTop (𝓝 0) := by
  let U := visitStep x H d hs g
  let E := visitEmpty d x.H
  let R : Op (visitHilbert d x.H) := 1 - projector E
  have hR (w : (visitHilbert d x.H).E) : R w = liveResidual E w := rfl
  have hi (n : ℕ) (w : (visitHilbert d x.H).E) : ‖U^[n] w‖ = ‖w‖ := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', U.norm_map, ih]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (visitFiniteInputs_eventually x H d hs g v hv)
  let a := U^[N] v
  have ha : a ∈ visitBodySpace x H d (1 ≤ ·) := hN N le_rfl
  change Tendsto (fun n : ℕ => ‖liveResidual E (U^[n] v)‖) atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hp : 0 < 1 + ‖R‖ := by positivity
  obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.mp (visitPast_finiteBody_dense x H d a ha)
    (ε / (2 * (1 + ‖R‖))) (div_pos hε (by positivity))
  have hd' : ‖R‖ * ‖a - w‖ < ε / 2 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * (1 + ‖R‖))).mp hd
    rw [dist_eq_norm] at h
    nlinarith [norm_nonneg (a - w)]
  have ht := Metric.tendsto_atTop.mp (hbounded w hw.1 hw.2) (ε / 2) (by linarith)
  obtain ⟨M, hM⟩ := ht
  refine ⟨M + N, fun n hn => ?_⟩
  have he : U^[n] v = U^[n - N] a := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
  have hb : ‖R (U^[n - N] w)‖ < ε / 2 := by
    have hm := hM (n - N) (by omega)
    simpa only [U, E, hR, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hm
  have hc : ‖R (U^[n - N] a) - R (U^[n - N] w)‖ ≤ ‖R‖ * ‖a - w‖ := by
    have hdiff : U^[n - N] a - U^[n - N] w = U^[n - N] (a - w) := by
      induction n - N with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply' U, Function.iterate_succ_apply' U,
          Function.iterate_succ_apply' U, ← map_sub, ih]
    rw [← map_sub, hdiff]
    exact (R.le_opNorm _).trans_eq (congrArg (‖R‖ * ·) (hi _ _))
  rw [he, ← hR, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact (norm_le_insert' (R (U^[n - N] a)) (R (U^[n - N] w))).trans_lt (by linarith)

end QG.Scalar.Microscopic
