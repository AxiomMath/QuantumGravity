import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonMirror
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PackedShapeDigits

/-! Disjoint positive gauge patches for the colour, arm and odd
character of the physical carrier, with their reflected copies. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (Order Packed Shape41 reserve)
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalPolygonArmPatches

open QG.Canonical.PolygonView
open private ballCenter step step_pos closedBall_inside closedBalls_disjoint
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PackedShapeDigits

private def armCode : Arm → Fin 2 ⊕ (Fin 3 × Option ℕ)
  | .live a => .inl a
  | .spent a t => .inr (a, t)

private instance : Countable Arm :=
  Function.Injective.countable (f := armCode) (by
    intro a b h
    cases a <;> cases b <;> simp_all [armCode])

abbrev Index (ι : Type*) := ι × Arm × Bool

/-- A simultaneous allocation of disjoint open regions in the positive gauge. -/
structure Allocation (ι : Type*) (U : Set Shape41) where
  region : Index ι → Set Shape41
  region_open : ∀ i, IsOpen (region i)
  region_nonempty : ∀ i, (region i).Nonempty
  region_subset : ∀ i, region i ⊆ U
  region_disjoint : Pairwise (fun i j => Disjoint (region i) (region j))
  base_positive : ∀ y ∈ U, 0 < y 0

private theorem allocation_nonempty (ι : Type*) [Countable ι] {U : Set Shape41}
    (hU : IsOpen U) (hne : U.Nonempty) (hp : ∀ y ∈ U, 0 < y 0) :
    Nonempty (Allocation ι U) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (Index ι)
  let region (i : Index ι) := Metric.ball (ballCenter x ε (e i)) (step ε (e i) / 8)
  refine ⟨⟨region, fun _ => Metric.isOpen_ball, ?_, ?_, ?_, hp⟩⟩
  · intro i
    exact ⟨ballCenter x ε (e i), Metric.mem_ball_self (by positivity [step_pos hε (e i)])⟩
  · intro i
    exact Metric.ball_subset_closedBall.trans ((closedBall_inside x hε (e i)).trans hball)
  · intro i j hij
    exact (closedBalls_disjoint x hε (he.ne hij)).mono
      Metric.ball_subset_closedBall Metric.ball_subset_closedBall

def allocate (ι : Type*) [Countable ι] {U : Set Shape41}
    (hU : IsOpen U) (hne : U.Nonempty) (hp : ∀ y ∈ U, 0 < y 0) : Allocation ι U :=
  Classical.choice (allocation_nonempty ι hU hne hp)

namespace Allocation

variable {ι : Type*} {U : Set Shape41} (P : Allocation ι U)

def live (c : ι) (a : Fin 2) (odd : Bool) : Set Shape41 := P.region (c, .live a, odd)

def spent (c : ι) (a : Fin 3) (odd : Bool) (t : Option ℕ) : Set Shape41 :=
  P.region (c, .spent a t, odd)

/-- The union of all positive arm regions for one colour. -/
def positive (c : ι) : Set Shape41 := ⋃ a : Arm, ⋃ odd : Bool, P.region (c, a, odd)

theorem region_subset_positive (c : ι) (a : Arm) (odd : Bool) :
    P.region (c, a, odd) ⊆ P.positive c :=
  (subset_iUnion (fun b => P.region (c, a, b)) odd).trans
    (subset_iUnion (fun b : Arm => ⋃ o : Bool, P.region (c, b, o)) a)

theorem live_subset_positive (c : ι) (a : Fin 2) (odd : Bool) : P.live c a odd ⊆ P.positive c :=
  P.region_subset_positive c (.live a) odd

theorem spent_subset_positive (c : ι) (a : Fin 3) (odd : Bool) (t : Option ℕ) :
    P.spent c a odd t ⊆ P.positive c :=
  P.region_subset_positive c (.spent a t) odd

theorem positive_open (c : ι) : IsOpen (P.positive c) :=
  isOpen_iUnion fun a => isOpen_iUnion fun odd => P.region_open (c, a, odd)

theorem positive_nonempty (c : ι) : (P.positive c).Nonempty :=
  (P.region_nonempty (c, .live 0, false)).mono (P.region_subset_positive c (.live 0) false)

theorem positive_subset (c : ι) : P.positive c ⊆ U :=
  iUnion_subset fun a => iUnion_subset fun odd => P.region_subset (c, a, odd)

theorem positive_axis_pos (c : ι) (y : Shape41) (hy : y ∈ P.positive c) : 0 < y 0 :=
  P.base_positive y (P.positive_subset c hy)

theorem positive_disjoint {c d : ι} (h : c ≠ d) : Disjoint (P.positive c) (P.positive d) := by
  refine disjoint_left.mpr fun y hy hz => ?_
  obtain ⟨a, b, hab⟩ : ∃ a b, y ∈ P.region (c, a, b) := by simpa [positive] using hy
  obtain ⟨a', b', ha'b'⟩ : ∃ a b, y ∈ P.region (d, a, b) := by simpa [positive] using hz
  exact disjoint_left.mp (P.region_disjoint (h ∘ congrArg Prod.fst)) hab ha'b'

/-- The full positive and reflected chart patch for one colour. -/
def patch (c : ι) : Set Shape41 := PhysicalPolygonMirror.pairedPatch (P.positive c)

theorem patch_open (c : ι) : IsOpen (P.patch c) :=
  PhysicalPolygonMirror.pairedPatch_open (P.positive_open c)

theorem patch_nonempty (c : ι) : (P.patch c).Nonempty :=
  (P.positive_nonempty c).mono (fun _ hy => Or.inl hy)

theorem patch_subset (c : ι) : P.patch c ⊆ PhysicalPolygonMirror.pairedPatch U := by
  intro y hy
  rcases hy with hy | hy
  · exact Or.inl (P.positive_subset c hy)
  · exact Or.inr (P.positive_subset c hy)

theorem patch_disjoint {c d : ι} (h : c ≠ d) : Disjoint (P.patch c) (P.patch d) := by
  refine disjoint_left.mpr fun y hc hd => ?_
  exact disjoint_left.mp (P.positive_disjoint h)
    (PhysicalPolygonMirror.unsigned_mem (P.positive_axis_pos c) hc)
    (PhysicalPolygonMirror.unsigned_mem (P.positive_axis_pos d) hd)

private def lookup {β : Type*} (label : Index ι → β) (fallback : β) (y : Shape41) : β :=
  if h : ∃ i, y ∈ P.region i then label h.choose else fallback

private theorem lookup_of_mem {β : Type*} {label : Index ι → β} {fallback : β}
    {i : Index ι} {y : Shape41} (hy : y ∈ P.region i) : P.lookup label fallback y = label i := by
  have h : ∃ i, y ∈ P.region i := ⟨i, hy⟩
  rw [lookup, dite_eq_left h]
  have he : h.choose = i := by
    by_contra hh
    exact disjoint_left.mp (P.region_disjoint hh) h.choose_spec hy
  rw [he]

private theorem lookup_mem_measurable [Countable ι] {β : Type*} (label : Index ι → β)
    (fallback : β) (s : Set β) : MeasurableSet {y | P.lookup label fallback y ∈ s} := by
  let R := ⋃ i : Index ι, P.region i
  let L := ⋃ i : Index ι, if label i ∈ s then P.region i else ∅
  have hR : MeasurableSet R := MeasurableSet.iUnion fun i => (P.region_open i).measurableSet
  have hL : MeasurableSet L := by
    refine MeasurableSet.iUnion fun i => ?_
    by_cases h : label i ∈ s <;> simp [h, (P.region_open i).measurableSet]
  have he : {y | P.lookup label fallback y ∈ s} = L ∪ (if fallback ∈ s then Rᶜ else ∅) := by
    ext y
    constructor
    · intro hy
      by_cases h : ∃ i, y ∈ P.region i
      · have hs : label h.choose ∈ s := by
          simpa only [mem_ofPred_eq, lookup, dite_eq_left h] using hy
        exact Or.inl (mem_iUnion.mpr ⟨h.choose, by simpa only [ite_eq_left hs] using h.choose_spec⟩)
      · have hs : fallback ∈ s := by simpa only [mem_ofPred_eq, lookup, dite_eq_right h] using hy
        exact Or.inr (by simpa only [ite_eq_left hs, mem_compl_iff, R, mem_iUnion] using h)
    · rintro (hy | hy)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hy
        by_cases hs : label i ∈ s
        · rw [ite_eq_left hs] at hi
          simpa only [mem_ofPred_eq, P.lookup_of_mem hi] using hs
        · simp [hs] at hi
      · by_cases hs : fallback ∈ s
        · have h : ¬ ∃ i, y ∈ P.region i := by
            simpa only [ite_eq_left hs, mem_compl_iff, R, mem_iUnion] using hy
          simpa only [mem_ofPred_eq, lookup, dite_eq_right h] using hs
        · simp [hs] at hy
  rw [he]
  exact hL.union (by by_cases h : fallback ∈ s <;> simp [h, hR.compl])

/-- The odd-character label on the unsigned coordinate, with even default. -/
def oddShape (y : Shape41) : Bool :=
  P.lookup (fun i => i.2.2) false (PhysicalPolygonMirror.unsigned y)

/-- The arm label on the unsigned coordinate, with a fixed default outside the allocation. -/
def armAt (y : Shape41) : Arm :=
  P.lookup (fun i => i.2.1) (.live 0) (PhysicalPolygonMirror.unsigned y)

theorem oddShape_measurable [Countable ι] : Measurable P.oddShape := by
  intro s _
  exact PhysicalPolygonMirror.unsigned_measurable (P.lookup_mem_measurable (fun i => i.2.2) false s)

theorem armAt_preimage_measurable [Countable ι] (s : Set Arm) :
    MeasurableSet (P.armAt ⁻¹' s) :=
  PhysicalPolygonMirror.unsigned_measurable (P.lookup_mem_measurable (fun i => i.2.1) (.live 0) s)

theorem oddShape_mirror (y : Shape41) : P.oddShape (PhysicalPolygonMirror.mirror y) = P.oddShape y := by
  rw [oddShape, PhysicalPolygonMirror.unsigned_mirror]
  rfl

theorem armAt_mirror (y : Shape41) : P.armAt (PhysicalPolygonMirror.mirror y) = P.armAt y := by
  rw [armAt, PhysicalPolygonMirror.unsigned_mirror]
  rfl

theorem region_labels {i : Index ι} {y : Shape41} (hy : y ∈ P.region i) :
    (PhysicalPolygonMirror.isMirror y, P.oddShape y) = (false, i.2.2) ∧ P.armAt y = i.2.1 := by
  have hp := P.base_positive y (P.region_subset i hy)
  rw [PhysicalPolygonMirror.isMirror_pos hp, oddShape, armAt, PhysicalPolygonMirror.unsigned_pos hp,
    P.lookup_of_mem hy, P.lookup_of_mem hy]
  exact ⟨rfl, rfl⟩

theorem reflected_region_labels {i : Index ι} {y : Shape41} (hy : y ∈ P.region i) :
    (PhysicalPolygonMirror.isMirror (PhysicalPolygonMirror.mirror y),
      P.oddShape (PhysicalPolygonMirror.mirror y)) = (true, i.2.2) ∧
      P.armAt (PhysicalPolygonMirror.mirror y) = i.2.1 := by
  obtain ⟨hs, ha⟩ := P.region_labels hy
  rw [PhysicalPolygonMirror.isMirror_mirror, P.oddShape_mirror, P.armAt_mirror]
  exact ⟨congrArg (fun s : Bool × Bool => (!s.1, s.2)) hs, ha⟩

theorem live_labels {c : ι} {a : Fin 2} {odd : Bool} {y : Shape41} (hy : y ∈ P.live c a odd) :
    (PhysicalPolygonMirror.isMirror y, P.oddShape y) = (false, odd) ∧ P.armAt y = .live a :=
  P.region_labels hy

theorem spent_labels {c : ι} {a : Fin 3} {odd : Bool} {t : Option ℕ} {y : Shape41}
    (hy : y ∈ P.spent c a odd t) :
    (PhysicalPolygonMirror.isMirror y, P.oddShape y) = (false, odd) ∧ P.armAt y = .spent a t :=
  P.region_labels hy

/-- Turn one colour's regions into the input for the canonical signed
shape digits, using the supplied Cartesian row fibres. -/
def physicalPatches {s : IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}
    (c : ι) (A : Chart s μ shape) (p : Packed s)
    (hpatch : A.patch = P.patch c) (hmirror : A.mirror = PhysicalPolygonMirror.mirror)
    (hsigns : A.isMirror = PhysicalPolygonMirror.isMirror)
    (hodd : A.oddShape = P.oddShape) (harm : A.armAt = P.armAt)
    (hcoords : ∀ y ∈ P.positive c, ∀ ζ ∈ Icc (reserve s / 2) (2 * reserve s), A.hasCoordinates y ζ)
    (hpulse : ∀ j, tsupport (p.pulse j) ⊆ Icc (reserve s / 2) (2 * reserve s)) :
    PackedShapeDigits.PhysicalPatches A p := by
  let mk (a : Arm) (odd : Bool) (E : Set ℝ) (hE : E ⊆ Icc (reserve s / 2) (2 * reserve s)) :
      PackedShapeDigits.PhysicalPatch A a odd E :=
    { region := P.region (c, a, odd)
      isOpen := P.region_open _
      nonempty := P.region_nonempty _
      subsetPatch := fun y hy => hpatch.symm ▸ Or.inl (P.region_subset_positive c a odd hy)
      signs := fun y hy => by
        rw [Chart.signs, hsigns, hodd]
        exact (P.region_labels hy).1
      armAt := fun y hy => by
        rw [harm]
        exact (P.region_labels hy).2
      reflectedArmAt := fun y hy => by
        rw [harm, hmirror, P.armAt_mirror]
        exact (P.region_labels hy).2
      coordinates := fun y hy ζ hζ => hcoords y (P.region_subset_positive c a odd hy) ζ (hE hζ) }
  exact ⟨fun a odd => mk (.live a) odd _ (iUnion_subset hpulse),
    fun a odd t => mk (.spent a t) odd _ Subset.rfl⟩

end Allocation
end QG.Scalar.Microscopic.PhysicalPolygonArmPatches
