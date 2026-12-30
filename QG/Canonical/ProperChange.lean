import QG.Canonical.EndFamily
import QG.Canonical.Evolution
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Coordinate changes for Theorem 16. Transport under proper changes of coordinates on
marked waits. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Canonical.ProperChange
open QG.ScalarModel

/-- The coordinate map goes from the moved chart to the original chart. -/
def pullback (u : OpenPartialHomeomorph Four Four) (Z : Development) : Development :=
  (fun p => Matrix.of fun i j => metricPair (Z.1 (u p))
    (fderiv ℝ u p (unit4 i)) (fderiv ℝ u p (unit4 j)), Z.2 ∘ u)

def movedMark (u : OpenPartialHomeomorph Four Four) (p : Four) : Four := u.symm p

structure SmoothChange (u : OpenPartialHomeomorph Four Four) : Prop where
  smooth (n : ℕ) : ContDiffOn ℝ n u u.source
  smoothInverse (n : ℕ) : ContDiffOn ℝ n u.symm u.target

private theorem SmoothChange.diffAt {u : OpenPartialHomeomorph Four Four} (h : SmoothChange u)
    {q : Four} (hq : q ∈ u.source) : DifferentiableAt ℝ u q :=
  ((h.smooth 1).contDiffAt (u.open_source.mem_nhds hq)).differentiableAt_one

theorem SmoothChange.symm {u : OpenPartialHomeomorph Four Four} (h : SmoothChange u) :
    SmoothChange u.symm := ⟨h.smoothInverse, h.smooth⟩

theorem SmoothChange.comp {u v : OpenPartialHomeomorph Four Four}
    (hu : SmoothChange u) (hv : SmoothChange v) : SmoothChange (v.trans u) := by
  constructor
  · intro n
    rw [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.trans_source]
    exact (hu.smooth n).comp ((hv.smooth n).mono Set.inter_subset_left) fun _ hq => hq.2
  · intro n
    rw [OpenPartialHomeomorph.coe_trans_symm, OpenPartialHomeomorph.trans_target]
    exact (hv.smoothInverse n).comp ((hu.smoothInverse n).mono Set.inter_subset_left)
      fun _ hq => hq.2

structure SmoothEnd (u : OpenPartialHomeomorph Four Four) (t : ℝ) : Prop
    extends SmoothChange u where
  endValue : Tendsto (fun r => u (t, r) - (t, r)) (cocompact Space3) (𝓝 0)
  endDerivative (v : Four) :
    Tendsto (fun r => fderiv ℝ u (t, r) v) (cocompact Space3) (𝓝 v)

private def coordinate (i : Index) : Four →L[ℝ] ℝ :=
  Fin.cases (ContinuousLinearMap.fst ℝ ℝ Space3)
    (fun j => (EuclideanSpace.proj j).comp (ContinuousLinearMap.snd ℝ ℝ Space3)) i

private theorem coordinate_apply (p : Four) (i : Index) : coordinate i p = at4 p i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

private theorem coordinate_unit (i j : Index) :
    coordinate i (unit4 j) = if i = j then 1 else 0 := by
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [coordinate, unit4, axis, PiLp.single_apply]
  exact (Fin.succ_ne_zero j).symm

private theorem sum_unit (v : Four) : (∑ i, coordinate i v • unit4 i) = v := by
  have h (i : Index) : coordinate i (∑ j, coordinate j v • unit4 j) = coordinate i v := by
    simp [map_sum, map_smul, coordinate_unit, mul_ite]
  apply Prod.ext
  · exact h 0
  · ext i
    exact h i.succ

private def metricBilinear (g : Tensor) : Four →L[ℝ] Four →L[ℝ] ℝ :=
  ∑ i, ∑ j, g i j • (coordinate i).smulRight (coordinate j)

private theorem metricBilinear_apply (g : Tensor) (v w : Four) :
    metricBilinear g v w = metricPair g v w := by
  simp only [metricBilinear, metricPair, sum_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    coordinate_apply, smul_eq_mul, mul_assoc]

private theorem metricPair_unit (g : Tensor) (i j : Index) :
    metricPair g (unit4 i) (unit4 j) = g i j := by
  simp [metricPair, ← coordinate_apply, coordinate_unit, mul_ite]

theorem metricPair_pullback (u : OpenPartialHomeomorph Four Four) (Z : Development) (p v w : Four) :
    metricPair ((pullback u Z).1 p) v w =
      metricPair (Z.1 (u p)) (fderiv ℝ u p v) (fderiv ℝ u p w) := by
  let D := fderiv ℝ u p
  let g := Z.1 (u p)
  have hD (v : Four) : D v = ∑ i, coordinate i v • D (unit4 i) := by
    conv_lhs => rw [← sum_unit v]
    simp only [map_sum, map_smul]
  calc
    metricPair ((pullback u Z).1 p) v w =
        ∑ i, ∑ j, metricPair g (D (unit4 i)) (D (unit4 j)) *
          coordinate i v * coordinate j w := by
      simp only [metricPair, pullback, Matrix.of_apply, coordinate_apply, D, g]
    _ = metricBilinear g (D v) (D w) := by
      rw [hD v, hD w]
      simp only [map_sum, map_smul, sum_apply,
        smul_apply, smul_eq_mul, Finset.mul_sum, metricBilinear_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := metricBilinear_apply _ _ _

/-- Agreement of two ambient representatives on the given open patch. -/
def AgreesOn (O : Set Four) (Z W : Development) : Prop :=
  Set.EqOn Z.1 W.1 O ∧ Set.EqOn Z.2 W.2 O

theorem AgreesOn.pullback {u : OpenPartialHomeomorph Four Four} {Z W : Development}
    {old new : Set Four} (h : AgreesOn old Z W) (hm : Set.MapsTo u new old) :
    AgreesOn new (pullback u Z) (pullback u W) := by
  constructor
  · intro q hq
    exact congrArg (fun g : Tensor => Matrix.of fun i j => metricPair g
      (fderiv ℝ u q (unit4 i)) (fderiv ℝ u q (unit4 j))) (h.1 (hm hq))
  · intro q hq
    exact h.2 (hm hq)

@[simp] theorem pullback_refl (Z : Development) :
    pullback (OpenPartialHomeomorph.refl Four) Z = Z := by
  refine Prod.ext ?_ rfl
  funext p
  apply Matrix.ext
  intro i j
  change metricPair (Z.1 p) (fderiv ℝ id p (unit4 i)) (fderiv ℝ id p (unit4 j)) = Z.1 p i j
  rw [fderiv_id]
  exact metricPair_unit _ _ _

theorem pullback_inverse {u : OpenPartialHomeomorph Four Four} (hu : SmoothChange u)
    (Z : Development) : AgreesOn u.target (pullback u.symm (pullback u Z)) Z := by
  constructor
  · intro p hp
    apply Matrix.ext
    intro i j
    change metricPair ((pullback u Z).1 (u.symm p))
      (fderiv ℝ u.symm p (unit4 i)) (fderiv ℝ u.symm p (unit4 j)) = Z.1 p i j
    have hcomp : (fderiv ℝ u (u.symm p)).comp (fderiv ℝ u.symm p) =
        ContinuousLinearMap.id ℝ Four := by
      rw [← fderiv_comp p (hu.diffAt (u.map_target hp)) (hu.symm.diffAt hp)]
      have he : (u : Four → Four) ∘ u.symm =ᶠ[𝓝 p] id := by
        filter_upwards [u.open_target.mem_nhds hp] with q hq
        exact u.right_inv hq
      rw [he.fderiv_eq, fderiv_id]
    have hd (v : Four) : fderiv ℝ u (u.symm p) (fderiv ℝ u.symm p v) = v :=
      DFunLike.congr_fun hcomp v
    rw [metricPair_pullback, hd, hd, u.right_inv hp, metricPair_unit]
  · intro p hp
    exact congrArg Z.2 (u.right_inv hp)

/-- If `v` goes into the moved chart of `u`, the composition is valid on
exactly the source of `v.trans u`. -/
theorem pullback_comp {u v : OpenPartialHomeomorph Four Four}
    (hu : SmoothChange u) (hv : SmoothChange v) (Z : Development) :
    AgreesOn (v.trans u).source (pullback (v.trans u) Z) (pullback v (pullback u Z)) := by
  constructor
  · intro q hq
    rw [OpenPartialHomeomorph.trans_source] at hq
    have hd : fderiv ℝ (v.trans u) q =
        (fderiv ℝ u (v q)).comp (fderiv ℝ v q) :=
      fderiv_comp q (hu.diffAt hq.2) (hv.diffAt hq.1)
    apply Matrix.ext
    intro i j
    change metricPair (Z.1 (u (v q))) (fderiv ℝ (v.trans u) q (unit4 i))
      (fderiv ℝ (v.trans u) q (unit4 j)) =
        metricPair ((pullback u Z).1 (v q)) (fderiv ℝ v q (unit4 i)) (fderiv ℝ v q (unit4 j))
    rw [hd, metricPair_pullback]
    rfl
  · intro q _
    rfl

theorem movedMark_comp (u v : OpenPartialHomeomorph Four Four) (p : Four)
    (hp : p ∈ (v.trans u).target) :
    p ∈ u.target ∧ movedMark u p ∈ v.target ∧
      movedMark (v.trans u) p ∈ (v.trans u).source ∧
      movedMark (v.trans u) p = movedMark v (movedMark u p) := by
  have hs := (v.trans u).map_target hp
  rw [OpenPartialHomeomorph.trans_target] at hp
  exact ⟨hp.1, hp.2, hs, rfl⟩

structure RegularOn (Z : Development) (O : Set Four) : Prop where
  metric (i j : Index) (n : ℕ) : ContDiffOn ℝ n (fun p => Z.1 p i j) O
  scalar (n : ℕ) : ContDiffOn ℝ n Z.2 O
  signature (p : Four) (hp : p ∈ O) :
    (Z.1 p).IsSymm ∧ (spatialBlock (Z.1 p)).PosDef ∧ (Z.1 p).det < 0

/-- The marked point and the ends of its coordinate slices lie in the two
regular domains. The Einstein equations constrain the original development. -/
structure Overlap (c : Constants) (Z : Development) (u : OpenPartialHomeomorph Four Four)
    (old new : Set Four) (p : Four) : Prop where
  newOpen : IsOpen new
  newSubset : new ⊆ u.source
  image : u '' new = old
  mark : p ∈ old
  oldEnd : ∀ᶠ r : Space3 in cocompact Space3, (p.1, r) ∈ old
  newEnd : ∀ᶠ r : Space3 in cocompact Space3, ((movedMark u p).1, r) ∈ new
  original : RegularOn Z old
  constrained (q : Four) (hq : q ∈ old) : fieldEq c Z.1 Z.2 q = 0
  moved : RegularOn (pullback u Z) new
  future (q : Four) (hq : q ∈ new) (v : Four)
      (hv : metricPair ((pullback u Z).1 q) v v < 0) :
    0 < v.1 ↔ 0 < (fderiv ℝ u q v).1

variable {c : Constants} {Z : Development} {u : OpenPartialHomeomorph Four Four}
variable {old new : Set Four} {p : Four}

theorem Overlap.oldOpen (h : Overlap c Z u old new p) : IsOpen old :=
  h.image ▸ u.isOpen_image_of_subset_source h.newOpen h.newSubset

theorem Overlap.oldSubset (h : Overlap c Z u old new p) : old ⊆ u.target := by
  rw [← h.image]
  rintro _ ⟨q, hq, rfl⟩
  exact u.map_source (h.newSubset hq)

theorem Overlap.maps (h : Overlap c Z u old new p) : Set.MapsTo u new old := by
  rw [← h.image]
  exact Set.mapsTo_image u new

theorem Overlap.movedMark_mem (h : Overlap c Z u old new p) : movedMark u p ∈ new := by
  have hp := h.mark
  rw [← h.image] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  simpa only [movedMark, u.left_inv (h.newSubset hq)] using hq

/-- Apparatus marks can be reindexed together on the overlap. -/
def Overlap.markEquiv (h : Overlap c Z u old new p) : old ≃ new where
  toFun q := ⟨movedMark u q, by
    obtain ⟨z, hz, hzq⟩ := (Set.ext_iff.mp h.image (q : Four)).mpr q.property
    rw [← hzq, movedMark, u.left_inv (h.newSubset hz)]
    exact hz⟩
  invFun q := ⟨u q, h.maps q.property⟩
  left_inv q := Subtype.ext (u.right_inv (h.oldSubset q.property))
  right_inv q := Subtype.ext (u.left_inv (h.newSubset q.property))

private theorem end_surfaces {O : Set Four} {t : ℝ}
    (h : ∀ᶠ r : Space3 in cocompact Space3, (t, r) ∈ O) :
    ∀ᶠ R : ℝ in atTop, ∀ n : Geometry.UnitSphere, (t, R • n.val) ∈ O := by
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap] at h
  filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with R hR hpos n
  apply hR
  have hn := n.property
  rw [Metric.mem_sphere, dist_zero_right] at hn
  rw [norm_smul, Real.norm_of_nonneg hpos, hn, mul_one]

theorem Overlap.surfaceTests (h : Overlap c Z u old new p) :
    ∀ᶠ R : ℝ in atTop, ∀ n : Geometry.UnitSphere,
      (p.1, R • n.val) ∈ old ∧ ((movedMark u p).1, R • n.val) ∈ new := by
  filter_upwards [end_surfaces h.oldEnd, end_surfaces h.newEnd] with R hold hnew n
  exact ⟨hold n, hnew n⟩

/-- The two charges are measured in the actual developments at the corresponding
marks' coordinate times. -/
def MeasuredChargeChange (c : Constants) (Z : Development) (u : OpenPartialHomeomorph Four Four)
    (p before after : Four) : Prop :=
  Lab.EndCharge c Z p.1 before ∧ Lab.EndCharge c (pullback u Z) (movedMark u p).1 after

theorem MeasuredChargeChange.unique {before after before' after' : Four}
    (h : MeasuredChargeChange c Z u p before after)
    (h' : MeasuredChargeChange c Z u p before' after') : before = before' ∧ after = after' :=
  ⟨h.1.unique h'.1, h.2.unique h'.2⟩

def InfinitesimalEnd (u : ℝ → OpenPartialHomeomorph Four Four) (t : ℝ) : Prop :=
  let X := fun p : Four => deriv (fun a : ℝ => u a p) 0
  Tendsto (fun r => X (t, r)) (cocompact Space3) (𝓝 0) ∧
    ∀ v, Tendsto (fun r => fderiv ℝ X (t, r) v) (cocompact Space3) (𝓝 0)

/-- The parameter family is tested on an open neighbourhood of zero and on
fixed overlapping regular domains. Its charge curves are defined by the end
limits of the actual representatives. -/
structure ConstrainedFamily (c : Constants) (Z : Development) (u : OpenPartialHomeomorph Four Four)
    (old new : Set Four) (p : Four) where
  domain : Set ℝ
  domainOpen : IsOpen domain
  zero_mem : 0 ∈ domain
  developments : ℝ → Development
  changes : ℝ → OpenPartialHomeomorph Four Four
  marks : ℝ → Four
  before : ℝ → Four
  after : ℝ → Four
  base : developments 0 = Z ∧ changes 0 = u ∧ marks 0 = p
  metricSmooth (i j : Index) (n : ℕ) :
    ContDiffOn ℝ n (fun q : ℝ × Four => (developments q.1).1 q.2 i j) (domain ×ˢ old)
  scalarSmooth (n : ℕ) :
    ContDiffOn ℝ n (fun q : ℝ × Four => (developments q.1).2 q.2) (domain ×ˢ old)
  changeSmooth (n : ℕ) :
    ContDiffOn ℝ n (fun q : ℝ × Four => changes q.1 q.2) (domain ×ˢ new)
  inverseSmooth (n : ℕ) :
    ContDiffOn ℝ n (fun q : ℝ × Four => (changes q.1).symm q.2) (domain ×ˢ old)
  markSmooth (n : ℕ) : ContDiffOn ℝ n marks domain
  overlap (a : ℝ) (ha : a ∈ domain) :
    SmoothEnd (changes a) (movedMark (changes a) (marks a)).1 ∧
      Overlap c (developments a) (changes a) old new (marks a)
  ends : ∃ I ⊆ domain, IsOpen I ∧ 0 ∈ I ∧ ∃ R > (0 : ℝ),
    EndFamily.Regular c developments marks old I R ∧
    EndFamily.Regular c (fun a => pullback (changes a) (developments a))
      (fun a => movedMark (changes a) (marks a)) new I R
  infinitesimal : InfinitesimalEnd changes (movedMark u p).1
  charges (a : ℝ) (ha : a ∈ domain) :
    MeasuredChargeChange c (developments a) (changes a) (marks a) (before a) (after a)

structure ProperAt (c : Constants) (Z : Development) (u : OpenPartialHomeomorph Four Four)
    (old new : Set Four) (p : Four) : Prop where
  endChange : SmoothEnd u (movedMark u p).1
  overlap : Overlap c Z u old new p
  zeroCharge : ∃ P, MeasuredChargeChange c Z u p P P
  firstVariation (F : ConstrainedFamily c Z u old new p) :
    HasDerivAt (fun a : ℝ => F.after a - F.before a) 0 0

theorem ProperAt.surface_eq {before after : Four} (h : ProperAt c Z u old new p)
    (hm : MeasuredChargeChange c Z u p before after) : before = after := by
  obtain ⟨P, hP⟩ := h.zeroCharge
  obtain ⟨hb, ha⟩ := hm.unique hP
  exact hb.trans ha.symm

theorem ProperAt.variation_of_measured (h : ProperAt c Z u old new p)
    (F : ConstrainedFamily c Z u old new p) {before after : ℝ → Four}
    (hm : ∀ᶠ a in 𝓝 (0 : ℝ),
      MeasuredChargeChange c (F.developments a) (F.changes a) (F.marks a) (before a) (after a)) :
    HasDerivAt (fun a : ℝ => after a - before a) 0 0 := by
  apply (h.firstVariation F).congr_of_eventuallyEq
  filter_upwards [hm, F.domainOpen.mem_nhds F.zero_mem] with a ha hdom
  obtain ⟨hb, hAfter⟩ := ha.unique (F.charges a hdom)
  rw [hb, hAfter]

theorem movedMark_returns (u : OpenPartialHomeomorph Four Four) (p : Four)
    (hp : p ∈ u.target) : u (movedMark u p) = p := u.right_inv hp

theorem pullback_at_mark (u : OpenPartialHomeomorph Four Four) (Z : Development) (p : Four)
    (hp : p ∈ u.target) :
    (pullback u Z).2 (movedMark u p) = Z.2 p ∧
    ∀ v w, metricPair ((pullback u Z).1 (movedMark u p)) v w =
      metricPair (Z.1 p) (fderiv ℝ u (movedMark u p) v) (fderiv ℝ u (movedMark u p) w) := by
  refine ⟨congrArg Z.2 (movedMark_returns u p hp), fun v w => ?_⟩
  rw [metricPair_pullback, movedMark_returns u p hp]

/-- A physical prescription expressed in the moved chart, including its field
arguments and its point. Coordinate components of fields can be read directly
on the pullback when the prescription calls for those components. -/
def transportLaw {α : Type*} (u : OpenPartialHomeomorph Four Four) (F : Development → Four → α)
    (Z' : Development) (q : Four) : α :=
  F (pullback u.symm Z') (u q)

def LocalOn {α : Type*} (O : Set Four) (F : Development → Four → α) : Prop :=
  ∀ ⦃Z W : Development⦄, AgreesOn O Z W → ∀ ⦃p : Four⦄, p ∈ O → F Z p = F W p

theorem transportLaw_on {α : Type*} (hu : SmoothChange u) (h : Overlap c Z u old new p)
    {F : Development → Four → α} (hF : LocalOn old F) {q : Four} (hq : q ∈ new) :
    transportLaw u F (pullback u Z) q = F Z (u q) := by
  have hinv := pullback_inverse hu Z
  exact hF ⟨hinv.1.mono h.oldSubset, hinv.2.mono h.oldSubset⟩ (h.maps hq)

theorem transportLaw_at_mark {α : Type*} (hu : SmoothChange u) (h : Overlap c Z u old new p)
    {F : Development → Four → α} (hF : LocalOn old F) :
    transportLaw u F (pullback u Z) (movedMark u p) = F Z p := by
  simpa only [movedMark_returns u p (h.oldSubset h.mark)] using
    transportLaw_on hu h hF h.movedMark_mem

theorem Overlap.transport_marks {ι α : Type*} (h : Overlap c Z u old new p)
    (hu : SmoothChange u) (marks : ι → old) {F : Development → Four → α}
    (hF : LocalOn old F) (i : ι) :
    transportLaw u F (pullback u Z) (h.markEquiv (marks i)) = F Z (marks i) := by
  let q := h.markEquiv (marks i)
  have hq := transportLaw_on hu h hF q.property
  have hr : u q = (marks i : Four) :=
    congrArg Subtype.val (h.markEquiv.symm_apply_apply (marks i))
  rwa [hr] at hq

def readingLaw (r : Reading) (Z : Development) (p : Four) : ℝ := r.value Z.1 Z.2 p

private theorem d4_eqOn {O : Set Four} (hO : IsOpen O) {f g : Function4}
    (h : Set.EqOn f g O) (i : Index) : Set.EqOn (d4 f i) (d4 g i) O := by
  intro q hq
  have he : f =ᶠ[𝓝 q] g := by
    filter_upwards [hO.mem_nhds hq] with z hz
    exact h hz
  exact DFunLike.congr_fun he.fderiv_eq (unit4 i)

private theorem jet4_eqOn {O : Set Four} (hO : IsOpen O) {f g : Function4}
    (h : Set.EqOn f g O) (a : List Index) : Set.EqOn (jet4 f a) (jet4 g a) O := by
  induction a with
  | nil => exact h
  | cons i a ih => exact d4_eqOn hO ih i

private theorem connection_eqOn {O : Set Four} (hO : IsOpen O) {g k : Metric4}
    (hg : Set.EqOn g k O) (a i j : Index) :
    Set.EqOn (fun q => connection g q a i j) (fun q => connection k q a i j) O := by
  intro q hq
  have h (b c i : Index) : d4 (fun z => g z b c) i q = d4 (fun z => k z b c) i q :=
    d4_eqOn hO (fun _ hz => congrArg (fun T : Tensor => T b c) (hg hz)) i hq
  simp only [connection, hg hq, h]

private theorem riemann_eqOn {O : Set Four} (hO : IsOpen O) {g k : Metric4}
    (hg : Set.EqOn g k O) (a b i j : Index) :
    Set.EqOn (fun q => riemann g q a b i j) (fun q => riemann k q a b i j) O := by
  intro q hq
  simp only [riemann, d4_eqOn hO (connection_eqOn hO hg _ _ _) _ hq,
    connection_eqOn hO hg _ _ _ hq]

theorem readingLaw_local {O : Set Four} (hO : IsOpen O) (r : Reading) :
    LocalOn O (readingLaw r) := by
  intro Z W h q hq
  obtain ⟨hg, hs⟩ := h
  cases r with
  | metric i j a _ =>
    exact jet4_eqOn hO (fun _ hz => congrArg (fun T : Tensor => T i j) (hg hz)) a hq
  | scalar a _ => exact jet4_eqOn hO hs a hq
  | curvature a b i j => exact riemann_eqOn hO hg a b i j hq
  | einstein i j =>
    have hr : ricci Z.1 q = ricci W.1 q := by
      apply Matrix.ext
      intro a b
      simp only [ricci, Matrix.of_apply]
      exact Finset.sum_congr rfl fun k _ => riemann_eqOn hO hg k a k b hq
    simp only [readingLaw, Reading.value, ein, hg hq, hr]
  | matter i j =>
    simp only [readingLaw, Reading.value, stress, hg hq, d4_eqOn hO hs _ hq]

def waitDevelopment {c : Constants} {x : Realized c} (e : Background x)
    (d : History) (i : ℕ) : Development :=
  (waitMetric e d i, waitScalar e d i)

def CovariantOn (c : Constants) (Z : Development) (u : OpenPartialHomeomorph Four Four)
    (new : Set Four) : Prop :=
  ∀ q ∈ new, fieldEq c Z.1 Z.2 (u q) = 0 →
    fieldEq c (pullback u Z).1 (pullback u Z).2 q = 0

/-- Covariance and transport on the overlap of an actual regular wait, with
proper changes selected by the measured charge and its first variation. -/
def Transport {c : Constants} {x : Realized c} (e : Background x) : Prop :=
  ∀ d, Regular e d → ∀ i, i < d.length →
    ∀ (p : Four), p.1 ∈ Set.uIcc (0 : ℝ) (waitTime d i) →
    ∀ u old new, ProperAt c (waitDevelopment e d i) u old new p →
      let Z := waitDevelopment e d i
      let Z' := pullback u Z
      (∀ q ∈ old, fieldEq c Z.1 Z.2 q = 0) ∧
      (∀ q ∈ new, fieldEq c Z'.1 Z'.2 q = 0) ∧
      (∀ r : Reading, transportLaw u (readingLaw r) Z' (movedMark u p) = readingLaw r Z p) ∧
      (∀ (F : Development → Four → Op x.H), LocalOn old F → ∀ ρ : State x.H,
        ρ.read (transportLaw u F Z' (movedMark u p)) = ρ.read (F Z p)) ∧
      (∀ (F : Development → Four → Request x.H), LocalOn old F →
        transportLaw u F Z' (movedMark u p) = F Z p) ∧
      (∀ (K : Hilbert) (F : Development → Four → Operation x.H K), LocalOn old F →
        transportLaw u F Z' (movedMark u p) = F Z p)

theorem Transport.of_covariance {c : Constants} {x : Realized c} {e : Background x}
    (covariant : ∀ d, Regular e d → ∀ i, i < d.length →
      ∀ (p : Four), p.1 ∈ Set.uIcc (0 : ℝ) (waitTime d i) →
      ∀ u old new, ProperAt c (waitDevelopment e d i) u old new p →
        CovariantOn c (waitDevelopment e d i) u new) :
    Transport e := by
  intro d hd i hi p hp u old new h
  have htransport {α : Type} {F : Development → Four → α} (hF : LocalOn old F) :=
    transportLaw_at_mark h.endChange.toSmoothChange h.overlap hF
  refine ⟨h.overlap.constrained, ?_, fun r => htransport (readingLaw_local h.overlap.oldOpen r),
    fun _ hF ρ => congrArg ρ.read (htransport hF),
    fun _ hF => transportLaw_at_mark h.endChange.toSmoothChange h.overlap hF,
    fun _ _ hF => transportLaw_at_mark h.endChange.toSmoothChange h.overlap hF⟩
  exact fun q hq =>
    covariant d hd i hi p hp u old new h q hq (h.overlap.constrained _ (h.overlap.maps hq))

theorem actual_law {α : Type*} {c : Constants} {x : Realized c} {e : Background x}
    {d : History} {i : ℕ} {u : OpenPartialHomeomorph Four Four} {old new : Set Four} {p : Four}
    (h : ProperAt c (waitDevelopment e d i) u old new p) {F : Development → Four → α}
    (hF : LocalOn old F) :
    transportLaw u F (pullback u (waitDevelopment e d i)) (movedMark u p) =
      F (waitDevelopment e d i) p :=
  transportLaw_at_mark h.endChange.toSmoothChange h.overlap hF

theorem actual_reading {c : Constants} {x : Realized c} {e : Background x}
    {d : History} {i : ℕ} {u : OpenPartialHomeomorph Four Four} {old new : Set Four} {p : Four}
    (h : ProperAt c (waitDevelopment e d i) u old new p) (r : Reading) :
    transportLaw u (readingLaw r) (pullback u (waitDevelopment e d i)) (movedMark u p) =
      r.value (waitMetric e d i) (waitScalar e d i) p :=
  actual_law h (readingLaw_local h.overlap.oldOpen r)

section CanonicalPairing
open QG.Geometry (kappa_pos)
open QG.Geometry.SpatialSimilarity (scalarResidual momentumResidual)

/-- The slots are the spatial metric, the contravariant gravitational
momentum density, the scalar and the scalar momentum density. -/
abbrev SliceData := Metric3 × Metric3 × Function3 × Function3

def sliceData (c : Constants) (Z : Development) (t : ℝ) : SliceData :=
  (Lab.sliceMetric Z t, Lab.sliceMomentum c Z t,
    fun r => Z.2 (t,r), fun r => scalarPi Z (t,r))

def sliceDerivative (A : ℝ → SliceData) : SliceData :=
  (fun r => Matrix.of fun i j => deriv (fun a => (A a).1 r i j) 0,
    fun r => Matrix.of fun i j => deriv (fun a => (A a).2.1 r i j) 0,
    fun r => deriv (fun a => (A a).2.2.1 r) 0,
    fun r => deriv (fun a => (A a).2.2.2 r) 0)

def SliceDifferentiable (A : ℝ → SliceData) : Prop :=
  ∀ r, (∀ i j, DifferentiableAt ℝ (fun a => (A a).1 r i j) 0 ∧
      DifferentiableAt ℝ (fun a => (A a).2.1 r i j) 0) ∧
    DifferentiableAt ℝ (fun a => (A a).2.2.1 r) 0 ∧
    DifferentiableAt ℝ (fun a => (A a).2.2.2 r) 0

theorem sliceDerivative_congr {A B : ℝ → SliceData} (h : A =ᶠ[𝓝 0] B) :
    sliceDerivative A = sliceDerivative B := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext r
    apply Matrix.ext
    intro i j
    exact (h.fun_comp (fun z => z.1 r i j)).deriv_eq
  · funext r
    apply Matrix.ext
    intro i j
    exact (h.fun_comp (fun z => z.2.1 r i j)).deriv_eq
  · funext r
    exact (h.fun_comp (fun z => z.2.2.1 r)).deriv_eq
  · funext r
    exact (h.fun_comp (fun z => z.2.2.2 r)).deriv_eq

def directionAt (A : SliceData) (r : Space3) : QG.Geometry.Hamiltonian.Direction :=
  ⟨A.1 r, A.2.1 r, A.2.2.1 r, A.2.2.2 r⟩

def ofDirections (X : Space3 → QG.Geometry.Hamiltonian.Direction) : SliceData :=
  (fun r => (X r).metric, fun r => (X r).momentum, fun r => (X r).phi, fun r => (X r).pi)

def pairingDensity (A B : SliceData) (r : Space3) : ℝ :=
  QG.Geometry.Hamiltonian.pairing (directionAt A r) (directionAt B r)

/-- The approximation, when needed, acts linearly on the whole varying
slot and is shared by every pairing in the comparison. -/
inductive PairingDomain
  | integrable
  | regularized (approx : ℕ → SliceData →ₗ[ℝ] SliceData)

/-- A regularized pair must approximate each of the actual canonical
slots on the slice. -/
def ApproximatesSlice (A : ℕ → SliceData) (B : SliceData) : Prop :=
  ∀ r, (∀ i j, Tendsto (fun n => (A n).1 r i j) atTop (𝓝 (B.1 r i j)) ∧
      Tendsto (fun n => (A n).2.1 r i j) atTop (𝓝 (B.2.1 r i j))) ∧
    Tendsto (fun n => (A n).2.2.1 r) atTop (𝓝 (B.2.2.1 r)) ∧
    Tendsto (fun n => (A n).2.2.2 r) atTop (𝓝 (B.2.2.2 r))

def CanonicalPairing (D : PairingDomain) (A B : SliceData) (value : ℝ) : Prop :=
  match D with
  | .integrable => Integrable (pairingDensity A B) ∧ (∫ r, pairingDensity A B r) = value
  | .regularized approx =>
      (∀ n, Integrable (pairingDensity (approx n A) (approx n B))) ∧
      Tendsto (fun n => ∫ r, pairingDensity (approx n A) (approx n B) r) atTop (𝓝 value) ∧
      ApproximatesSlice (fun n => approx n A) A ∧ ApproximatesSlice (fun n => approx n B) B ∧
      (Integrable (pairingDensity A B) → (∫ r, pairingDensity A B r) = value)

theorem CanonicalPairing.unique {D : PairingDomain} {A B : SliceData} {v w : ℝ}
    (h : CanonicalPairing D A B v) (k : CanonicalPairing D A B w) : v = w := by
  cases D
  · exact h.2.symm.trans k.2
  · exact tendsto_nhds_unique h.2.1 k.2.1

/-- Encode unrestricted ADM data in the existing constraint formulas.
The two auxiliary slots are zero because the input already contains the
full metric and canonical momentum. -/
def sliceFields (c : Constants) (A : SliceData) : QG.Geometry.Fields where
  q i j r := (A.1 r i j - kr i j) / c.kappa
  p i j r := c.kappa * A.2.1 r i j
  phi := A.2.2.1
  pi := A.2.2.2

def slicePotentials : Potentials := ⟨0, 0⟩

theorem sliceFields_metric (c : Constants) (A : SliceData) :
    (sliceFields c A).metric c slicePotentials = A.1 := by
  funext r
  apply Matrix.ext
  intro i j
  simp [QG.Geometry.Fields.metric, sliceFields, slicePotentials, mul_div_cancel₀ _ (kappa_pos c).ne']

theorem sliceFields_momentum (c : Constants) (A : SliceData) :
    (sliceFields c A).momentum c slicePotentials = A.2.1 := by
  funext r
  apply Matrix.ext
  intro i j
  simp [QG.Geometry.Fields.momentum, sliceFields, slicePotentials, partialD, mul_div_cancel_left₀ _ (kappa_pos c).ne']

def SliceConstrained (c : Constants) (A : SliceData) : Prop :=
  ∀ r, scalarResidual c (sliceFields c A) slicePotentials r = 0 ∧
    ∀ i, momentumResidual c (sliceFields c A) slicePotentials r i = 0

def smeared (c : Constants) (A : SliceData) (m : Potentials) : ℝ :=
  ∫ r, m.u r * scalarResidual c (sliceFields c A) slicePotentials r +
    QG.Geometry.Hamiltonian.shiftDensity c (sliceFields c A) slicePotentials m.Y r

theorem SliceConstrained.smeared_eq_zero {A : SliceData} (h : SliceConstrained c A)
    (m : Potentials) : smeared c A m = 0 := by
  have hz (r : Space3) : m.u r * scalarResidual c (sliceFields c A) slicePotentials r +
      QG.Geometry.Hamiltonian.shiftDensity c (sliceFields c A) slicePotentials m.Y r = 0 := by
    simp [QG.Geometry.Hamiltonian.shiftDensity, (h r).1, (h r).2]
  simp [smeared, hz]

/-- The extra derivative from allowing the smearing to depend on the
fields vanishes along the constrained family. -/
theorem fieldDependentSmearing {A : ℝ → SliceData} (h : ∀ᶠ a in 𝓝 0, SliceConstrained c (A a))
    (m : ℝ → Potentials) :
    HasDerivAt (fun a => smeared c (A a) (m a) - smeared c (A a) (m 0)) 0 0 := by
  apply (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
  filter_upwards [h] with a ha
  rw [ha.smeared_eq_zero, ha.smeared_eq_zero, sub_self]

variable (F : ConstrainedFamily c Z u old new p)

def ConstrainedFamily.movedSlice (a : ℝ) : SliceData :=
  sliceData c (pullback (F.changes a) (F.developments a)) (movedMark (F.changes a) (F.marks a)).1

def ConstrainedFamily.movedTangent : SliceData := sliceDerivative F.movedSlice

theorem ConstrainedFamily.movedSlice_zero :
    F.movedSlice 0 = sliceData c (pullback u Z) (movedMark u p).1 := by
  rw [ConstrainedFamily.movedSlice, F.base.1, F.base.2.1, F.base.2.2]

/-- A regular canonical variation uses the whole coordinate slice on
which its canonical integral is taken. -/
structure SliceVariation (F : ConstrainedFamily c Z u old new p) : Prop where
  inside : ∀ᶠ a in 𝓝 0, ∀ r : Space3, ((movedMark (F.changes a) (F.marks a)).1, r) ∈ new
  differentiable : SliceDifferentiable F.movedSlice
  constrained : ∀ᶠ a in 𝓝 0, SliceConstrained c (F.movedSlice a)

/-- The orbit direction changes the coordinate map while keeping the
original solution and its apparatus mark fixed. -/
structure GaugeVariation (G : ConstrainedFamily c Z u old new p) : Prop extends SliceVariation G where
  fixed : ∀ᶠ a in 𝓝 0, G.developments a = Z ∧ G.marks a = p

/-- The normal and tangential components of the velocity in the base
moved chart. This includes the displacement of the marked time slice. -/
def ConstrainedFamily.smearing (G : ConstrainedFamily c Z u old new p) : Potentials :=
  let t := (movedMark u p).1
  let g := (pullback u Z).1
  let X : Space3 → Four := fun r =>
    deriv (fun a : ℝ => u.symm (G.changes a ((movedMark (G.changes a) p).1, r))) 0
  ⟨fun r => lapseOf (g (t,r)) * (X r).1,
   fun i r => (X r).2 i + shiftOf (g (t,r)) i * (X r).1⟩

def sliceGenerator (c : Constants) (A : SliceData) (m : Potentials) : SliceData :=
  ofDirections (QG.Geometry.Hamiltonian.generator c (sliceFields c A) slicePotentials m.u m.Y)

/-- The ADM Hamilton identity on the actual slice curves. The generator
identification and the analytic first variation are the input geometric
identities. The surface term uses the measured charge change. -/
structure HamiltonVariation (G F : ConstrainedFamily c Z u old new p)
    (D : PairingDomain) (m : ℝ → Potentials) (surfaceTest : Four →L[ℝ] ℝ) : Prop where
  gauge : GaugeVariation G
  test : SliceVariation F
  smearing : m 0 = G.smearing
  generator : G.movedTangent = sliceGenerator c (F.movedSlice 0) (m 0)
  variation : ∃ value, CanonicalPairing D (sliceGenerator c (F.movedSlice 0) (m 0)) F.movedTangent value ∧
    HasDerivAt (fun a => smeared c (F.movedSlice a) (m 0) +
      surfaceTest (F.after a - F.before a)) value 0

theorem HamiltonVariation.with_field_dependent_smearing
    {G F : ConstrainedFamily c Z u old new p} {D : PairingDomain} {m : ℝ → Potentials}
    {surfaceTest : Four →L[ℝ] ℝ} (h : HamiltonVariation G F D m surfaceTest) :
    ∃ value, CanonicalPairing D G.movedTangent F.movedTangent value ∧
      HasDerivAt (fun a => smeared c (F.movedSlice a) (m a) +
        surfaceTest (F.after a - F.before a)) value 0 := by
  obtain ⟨value, hpair, hvar⟩ := h.variation
  have hextra := fieldDependentSmearing h.test.constrained m
  refine ⟨value, h.generator ▸ hpair, ?_⟩
  convert hvar.add hextra using 1
  · funext a
    simp only [Pi.add_apply]
    ring
  · exact (add_zero value).symm

theorem ProperAt.canonical_horizontal (h : ProperAt c Z u old new p)
    {G F : ConstrainedFamily c Z u old new p} {D : PairingDomain} {m : ℝ → Potentials}
    {surfaceTest : Four →L[ℝ] ℝ} (H : HamiltonVariation G F D m surfaceTest) :
    CanonicalPairing D G.movedTangent F.movedTangent 0 := by
  obtain ⟨value, hpair, hvar⟩ := H.with_field_dependent_smearing
  have hs := (surfaceTest.hasFDerivAt.comp_hasDerivAt 0 (h.firstVariation F))
  have hb : HasDerivAt (fun a => surfaceTest (F.after a - F.before a)) 0 0 := by
    simpa only [Function.comp_def, map_zero] using! hs
  have hz : HasDerivAt (fun a => smeared c (F.movedSlice a) (m a) +
      surfaceTest (F.after a - F.before a)) 0 0 := by
    apply hb.congr_of_eventuallyEq
    filter_upwards [H.test.constrained] with a ha
    rw [ha.smeared_eq_zero, zero_add]
  exact (hvar.unique hz) ▸ hpair

/-- The first parameter is the proper motion. The other two parameters
vary the original solution and its marks. -/
abbrev MotionParameter := ℝ × ℝ × ℝ

def parameterLine (y : MotionParameter) (i : Axis) (a : ℝ) : MotionParameter :=
  (y.1 + (if i = 0 then a else 0),
    y.2.1 + (if i = 1 then a else 0), y.2.2 + (if i = 2 then a else 0))

theorem continuous_parameterLine (y : MotionParameter) (i : Axis) : Continuous (parameterLine y i) := by
  have h (j : Axis) : Continuous (fun a : ℝ => if i = j then a else 0) := by
    by_cases hij : i = j
    · simp only [ite_eq_left hij]
      exact continuous_id
    · simp only [ite_eq_right hij]
      exact continuous_const
  exact (continuous_const.add (h 0)).prodMk ((continuous_const.add (h 1)).prodMk
    (continuous_const.add (h 2)))

@[simp] theorem parameterLine_zero (y : MotionParameter) (i : Axis) :
    parameterLine y i 0 = y := by
  simp [parameterLine]

structure Motion (Z : Development) (u : OpenPartialHomeomorph Four Four) (p : Four) where
  original : ℝ → ℝ → Development
  mark : ℝ → ℝ → Four
  changes : MotionParameter → OpenPartialHomeomorph Four Four
  base : original 0 0 = Z ∧ mark 0 0 = p
  sourceChart (b d : ℝ) : changes (0,b,d) = OpenPartialHomeomorph.refl Four
  targetChart : changes (1,0,0) = u

namespace Motion

variable (M : Motion Z u p)

def slice (c : Constants) (y : MotionParameter) : SliceData :=
  sliceData c (pullback (M.changes y) (M.original y.2.1 y.2.2))
    (movedMark (M.changes y) (M.mark y.2.1 y.2.2)).1

theorem slice_source (c : Constants) (b d : ℝ) :
    M.slice c (0,b,d) = sliceData c (M.original b d) (M.mark b d).1 := by
  rw [slice, M.sourceChart, pullback_refl]
  rfl

theorem slice_target (c : Constants) :
    M.slice c (1,0,0) = sliceData c (pullback u Z) (movedMark u p).1 := by
  rw [slice, M.targetChart, M.base.1, M.base.2]

def tangent (c : Constants) (y : MotionParameter) (i : Axis) : SliceData :=
  sliceDerivative (fun a => M.slice c (parameterLine y i a))

def Represents {c : Constants} {Z₀ : Development} {u₀ : OpenPartialHomeomorph Four Four}
    {p₀ : Four} {old new : Set Four} (F : ConstrainedFamily c Z₀ u₀ old new p₀)
    (y : MotionParameter) (i : Axis) : Prop :=
  ∀ᶠ a in 𝓝 0, let q := parameterLine y i a
    F.developments a = M.original q.2.1 q.2.2 ∧
      F.changes a = M.changes q ∧ F.marks a = M.mark q.2.1 q.2.2

theorem Represents.slice_eq {c : Constants} {Z₀ : Development} {u₀ : OpenPartialHomeomorph Four Four}
    {p₀ : Four} {old new : Set Four} {F : ConstrainedFamily c Z₀ u₀ old new p₀}
    {y : MotionParameter} {i : Axis} (h : M.Represents F y i) :
    F.movedSlice =ᶠ[𝓝 0] fun a => M.slice c (parameterLine y i a) := by
  filter_upwards [h] with a ⟨hz, hu, hp⟩
  simp only [ConstrainedFamily.movedSlice, slice, hz, hu, hp]

/-- The Hamilton tests near the comparison use the gauge and transverse
curves of this motion, on regular overlaps which may depend on the point. -/
def HamiltonAt (c : Constants) (D : PairingDomain) (y : MotionParameter) (i : Axis) : Prop :=
  ∃ old new, let Z₀ := M.original y.2.1 y.2.2
    let u₀ := M.changes y
    let p₀ := M.mark y.2.1 y.2.2
    ∃ (_ : ProperAt c Z₀ u₀ old new p₀) (G F : ConstrainedFamily c Z₀ u₀ old new p₀)
      (m : ℝ → Potentials) (surf : Four →L[ℝ] ℝ),
      HamiltonVariation G F D m surf ∧
      M.Represents G y 0 ∧ M.Represents F y i

theorem HamiltonAt.horizontal {c : Constants} {D : PairingDomain} {y : MotionParameter}
    {i : Axis} (h : M.HamiltonAt c D y i) :
    CanonicalPairing D (M.tangent c y 0) (M.tangent c y i) 0 := by
  obtain ⟨_, _, hp, G, F, m, surf, hv, hg, hf⟩ := h
  rw [tangent, tangent, ← sliceDerivative_congr (hg.slice_eq M), ← sliceDerivative_congr (hf.slice_eq M)]
  exact hp.canonical_horizontal hv

/-- The values of the three pulled-back two-form components are measured
with one pairing domain. The closedness field supplies the exterior
derivative identity on this regular domain. -/
structure PairingPatch (c : Constants) (D : PairingDomain) (O : Set MotionParameter) where
  form : Axis → Axis → MotionParameter → ℝ
  measured : ∀ y ∈ O, ∀ i j,
    CanonicalPairing D (M.tangent c y i) (M.tangent c y j) (form i j y)
  closed : ∀ y ∈ O, ∃ v w : ℝ,
    HasDerivAt (fun a => form 1 2 (parameterLine y 0 a)) (v - w) 0 ∧
      HasDerivAt (fun a => form 0 2 (parameterLine y 1 a)) v 0 ∧
      HasDerivAt (fun a => form 0 1 (parameterLine y 2 a)) w 0

theorem finite_descent {c : Constants} {D : PairingDomain} {O : Set MotionParameter}
    (P : M.PairingPatch c D O) (hO : IsOpen O)
    (hpath : ∀ s ∈ Set.Icc (0 : ℝ) 1, (s,0,0) ∈ O)
    (hH : ∀ y ∈ O, M.HamiltonAt c D y 1 ∧ M.HamiltonAt c D y 2) :
    P.form 1 2 (1,0,0) = P.form 1 2 (0,0,0) := by
  have hd (y : MotionParameter) (hy : y ∈ O) :
      HasDerivAt (fun a => P.form 1 2 (parameterLine y 0 a)) 0 0 := by
    have mixed (i j : Axis) (hj : j = 1 ∨ j = 2) :
        HasDerivAt (fun a => P.form 0 j (parameterLine y i a)) 0 0 := by
      apply (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
      have hmem : ∀ᶠ a in 𝓝 0, parameterLine y i a ∈ O := by
        apply (continuous_parameterLine y i).continuousAt.eventually
        rw [parameterLine_zero]
        exact hO.mem_nhds hy
      filter_upwards [hmem] with a ha
      have H := hH _ ha
      rcases hj with rfl | rfl
      · exact (P.measured _ ha 0 1).unique (H.1.horizontal M)
      · exact (P.measured _ ha 0 2).unique (H.2.horizontal M)
    obtain ⟨v, w, h12, h02, h01⟩ := P.closed y hy
    rw [h02.unique (mixed 1 2 (Or.inr rfl)), h01.unique (mixed 2 1 (Or.inl rfl)), sub_self] at h12
    exact h12
  have ht (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun r : ℝ => P.form 1 2 (r,0,0)) 0 s := by
    have ht := (hd (s,0,0) (hpath s hs)).comp_of_eq s
      ((hasDerivAt_id s).sub_const s) (sub_self s).symm
    have he (r : ℝ) : parameterLine (s,0,0) 0 (r - s) = (r,0,0) := by
      simp [parameterLine]
    simpa only [Function.comp_def, id_eq, he, zero_mul] using! ht
  have hc : ContinuousOn (fun r : ℝ => P.form 1 2 (r,0,0)) (Set.Icc 0 1) :=
    fun s hs => (ht s hs).continuousAt.continuousWithinAt
  exact constant_of_has_deriv_right_zero hc
    (fun s hs => (ht s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
    1 (Set.right_mem_Icc.mpr zero_le_one)

end Motion

/-- Test the full slice motion, including the change of the marked slice
time. Vanishing displacement at a fixed coordinate time alone does not
identify a proper vertical velocity. -/
def Vertical (G : ConstrainedFamily c Z u old new p) : Prop :=
  GaugeVariation G ∧
    Tendsto (fun r : Space3 => G.smearing.u r) (cocompact Space3) (𝓝 0) ∧
    ∀ i, Tendsto (G.smearing.Y i) (cocompact Space3) (𝓝 0)

def Motion.regularPair (M : Motion Z u p) (c : Constants) (y : MotionParameter) (i : Axis) :=
  let Z₀ := M.original y.2.1 y.2.2
  let u₀ := M.changes y
  let p₀ := M.mark y.2.1 y.2.2
  ∃ old new, ProperAt c Z₀ u₀ old new p₀ ∧
    ∃ G F : ConstrainedFamily c Z₀ u₀ old new p₀,
      Vertical G ∧ SliceVariation F ∧ M.Represents G y 0 ∧ M.Represents F y i

namespace Motion

variable (M : Motion Z u p)

/-- Lapse and shift of the sweep in the current chart. The height of
the integration slice moves with the apparatus mark. -/
def smearing (y : MotionParameter) : Potentials :=
  let v := M.changes y
  let q := M.mark y.2.1 y.2.2
  let t := (movedMark v q).1
  let g := (pullback v (M.original y.2.1 y.2.2)).1
  let X : Space3 → Four := fun r =>
    deriv (fun a : ℝ =>
      let w := M.changes (parameterLine y 0 a)
      v.symm (w ((movedMark w q).1, r))) 0
  ⟨fun r => lapseOf (g (t,r)) * (X r).1,
   fun i r => (X r).2 i + shiftOf (g (t,r)) i * (X r).1⟩

theorem Represents.smearing_eq {y : MotionParameter}
    {G : ConstrainedFamily c (M.original y.2.1 y.2.2) (M.changes y) old new (M.mark y.2.1 y.2.2)}
    (h : M.Represents G y 0) : G.smearing = M.smearing y := by
  let velocity (r : Space3) (v : OpenPartialHomeomorph Four Four) :=
    (M.changes y).symm (v ((movedMark v (M.mark y.2.1 y.2.2)).1, r))
  have hd (r : Space3) : deriv (fun a => velocity r (G.changes a)) 0 =
      deriv (fun a => velocity r (M.changes (parameterLine y 0 a))) 0 := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [h] with a ha
    rw [ha.2.1]
  unfold velocity at hd
  simp only [ConstrainedFamily.smearing, smearing, hd]

/-- On each compact spatial set take an open neighbourhood of the sweep.
Its transverse width may depend on the set. -/
def JointSmooth (O : Set MotionParameter) (f : MotionParameter → Function3) : Prop :=
  ∀ K : Set Space3, IsCompact K → ∃ U ⊆ O, IsOpen U ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (s,0,0) ∈ U) ∧
    ∀ n : ℕ, ContDiffOn ℝ n (fun z : MotionParameter × Space3 => f z.1 z.2) (U ×ˢ K)

def transverse (f : MotionParameter → Function3) (i : Axis) (s : ℝ) : Function3 :=
  fun r => deriv (fun a => f (parameterLine (s,0,0) i a) r) 0

/-- One exterior and one bound for the whole central sweep, including
the first spatial derivatives of the two transverse variations. -/
def FieldProfile (O : Set MotionParameter) (R C : ℝ) (k : ℕ)
    (f : MotionParameter → Function3) : Prop :=
  JointSmooth O f ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ r : Space3, R < ‖r‖ → ∀ n : ℕ, n ≤ 1 →
    let bound := fun g : Function3 => bracket r ^ (n + k) * ‖iteratedFDeriv ℝ n g r‖ ≤ C
    bound (f (s,0,0)) ∧ bound (transverse f 1 s) ∧ bound (transverse f 2 s)

/-- L¹ in sweep time of the spatial sup norm on each closed annulus.
Explicit boundedness and integrability guard the two real-valued operations. -/
def AnnularDecay (f : ℝ → Function3) : Prop :=
  let values := fun R s : ℝ => (fun r => |f s r|) '' {r : Space3 | R ≤ ‖r‖ ∧ ‖r‖ ≤ 2 * R}
  (∀ R > 0, (∀ s ∈ Set.Icc (0 : ℝ) 1, BddAbove (values R s)) ∧
    IntegrableOn (fun s => sSup (values R s)) (Set.Icc (0 : ℝ) 1)) ∧
  Tendsto (fun R => ∫ s in Set.Icc (0 : ℝ) 1, sSup (values R s)) atTop (𝓝 0)

def SmearingProfile (O : Set MotionParameter) (f : MotionParameter → Function3) : Prop :=
  JointSmooth O f ∧ AnnularDecay (fun s => f (s,0,0)) ∧
    AnnularDecay (transverse f 1) ∧ AnnularDecay (transverse f 2)

/-- All tests are on the marked fields and the vertical smearing of this motion, before
forming any symplectic pairings. -/
def EndRegular (c : Constants) (O : Set MotionParameter) : Prop :=
  (∃ R > 0, ∃ C > 0,
    (∀ i j, FieldProfile O R C 1 (fun y r => (M.slice c y).1 r i j - kr i j)) ∧
    FieldProfile O R C 1 (fun y => (M.slice c y).2.2.1) ∧
    (∀ i j, FieldProfile O R C 2 (fun y r => (M.slice c y).2.1 r i j)) ∧
    FieldProfile O R C 2 (fun y => (M.slice c y).2.2.2)) ∧
  SmearingProfile O (fun y => (M.smearing y).u) ∧
  ∀ i, SmearingProfile O (fun y => (M.smearing y).Y i)

/-- A spatial endpoint admits the direct comparison for every regular
pair. General bent sweeps use the uniform spatial end tests. -/
def Admissible (c : Constants) (O : Set MotionParameter) : Prop :=
  (∃ v : Space3 → Space3, ∀ q, M.changes (1,0,0) q = (q.1, v q.2)) ∨ M.EndRegular c O

end Motion

/-- On every regular wait compare the actual constrained canonical
variations. The Hamilton identity and closedness are construction
obligations. They are not hypotheses on the experiment. -/
structure Descent {x : Realized c} (e : Background x) : Prop where
  horizontal : ∀ d, Regular e d → ∀ i, i < d.length →
    ∀ p : Four, p.1 ∈ Set.uIcc (0 : ℝ) (waitTime d i) →
    ∀ u old new, ProperAt c (waitDevelopment e d i) u old new p →
      ∀ G F : ConstrainedFamily c (waitDevelopment e d i) u old new p,
        Vertical G → SliceVariation F → ∀ b,
          CanonicalPairing .integrable G.movedTangent F.movedTangent b → b = 0
  finite : ∀ d, Regular e d → ∀ i, i < d.length →
    ∀ p : Four, p.1 ∈ Set.uIcc (0 : ℝ) (waitTime d i) →
    ∀ u (M : Motion (waitDevelopment e d i) u p) O, IsOpen O →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (t,0,0) ∈ O) →
      (∀ y ∈ O, M.regularPair c y 1 ∧ M.regularPair c y 2) →
      M.Admissible c O →
      ∀ a b, CanonicalPairing .integrable (M.tangent c (0,0,0) 1) (M.tangent c (0,0,0) 2) a →
        CanonicalPairing .integrable (M.tangent c (1,0,0) 1) (M.tangent c (1,0,0) 2) b → b = a

end CanonicalPairing

end QG.Canonical.ProperChange
