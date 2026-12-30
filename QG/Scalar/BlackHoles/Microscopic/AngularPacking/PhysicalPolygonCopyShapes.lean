import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
import QG.Canonical.BlackHoles.EmissionSpace

/-! Countable signed shape copies inside the original ordered polygon chart. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PolygonView
open scoped Classical Topology ComplexConjugate

namespace QG.Scalar.Microscopic.PhysicalPolygonCopyShapes

open PackedShapeDigits (PhysicalPatch PhysicalPatches SignedPackets shapesOfPackets)
open private mirror_support from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PackedShapeDigits

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {s : QG.ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}
  {A : Chart s μ shape} {p : Packed s}

private abbrev BinIndex (p : Packed s) := Σ j, Fin (p.size j)

private def stockSupport {ι : Type*} {U : Set Shape41} (L : SignedPackets A ι U) : Set Shape41 :=
  ⋃ i : ι, tsupport (L.packet false i).wave

private theorem stockSupport_subset {ι : Type*} {U : Set Shape41} (L : SignedPackets A ι U) :
    stockSupport L ⊆ U :=
  iUnion_subset fun i => L.located false i

private theorem reserve_nonempty {ι : Type*} [Finite ι] {U : Set Shape41}
    (L : SignedPackets A ι U) (hU : IsOpen U) (hne : U.Nonempty) :
    (U \ stockSupport L).Nonempty := by
  by_contra h
  have he : U = stockSupport L :=
    subset_antisymm (fun y hy => not_not.mp fun hn => h ⟨y, hy, hn⟩) (stockSupport_subset L)
  have hk : IsCompact (stockSupport L) := isCompact_iUnion fun i => (L.packet false i).compact
  have hu : IsClosed U := by rw [he]; exact hk.isClosed
  have hall : U = univ := IsClopen.eq_univ ⟨hu, hU⟩ hne
  have hcompact : IsCompact (univ : Set Shape41) := by rw [← hall, he]; exact hk
  have hproj := hcompact.image (continuous_apply 0 : Continuous (fun y : Shape41 => y 0))
  obtain ⟨u, hu⟩ := hproj.bddAbove
  have hu' : u + 1 ∈ (fun y : Shape41 => y 0) '' univ :=
    ⟨fun _ => u + 1, mem_univ _, rfl⟩
  exact (not_lt_of_ge (hu hu')) (lt_add_one u)

private def reservePackets {ι : Type*} [Finite ι] {U : Set Shape41}
    (L : SignedPackets A ι U) (hU : IsOpen U) (hne : U.Nonempty)
    (hpatch : U ⊆ A.patch) : SignedPackets A (ℕ × ι) (U \ stockSupport L) := by
  have hk : IsCompact (stockSupport L) := isCompact_iUnion fun i => (L.packet false i).compact
  exact Classical.choice (PackedShapeDigits.exists_signedPackets A _ (hU.sdiff hk.isClosed)
    (reserve_nonempty L hU hne) (sdiff_subset.trans hpatch))

private def depthPackets {ι : Type*} {U : Set Shape41}
    (base : SignedPackets A ι U) (rest : SignedPackets A (ℕ × ι) (U \ stockSupport base)) :
    ℕ → SignedPackets A ι U
  | 0 => base
  | k + 1 =>
    { packet := fun m i => rest.packet m (k,i)
      located := fun m i => by
        have h := rest.located m (k,i)
        cases m
        · exact h.trans sdiff_subset
        · exact h.trans (image_mono sdiff_subset)
      radius := fun m i => rest.radius m (k,i)
      mirror := fun m i => rest.mirror m (k,i)
      null := fun m i => rest.null m (k,i)
      separate := fun m _ _ h => rest.separate m (fun e => h (congrArg Prod.snd e)) }

private theorem stock_mem {ι : Type*} {U : Set Shape41} (base : SignedPackets A ι U)
    (m : Bool) (i : ι) :
    tsupport (base.packet m i).wave ⊆ if m then A.mirror '' stockSupport base else stockSupport base := by
  cases m
  · exact subset_iUnion (fun j => tsupport (base.packet false j).wave) i
  · let F := base.packet true i
    let G := base.packet false i
    have hFG : F.wave = G.wave ∘ A.mirror := by
      funext y
      exact (base.mirror true i y).symm
    rw [show (base.packet true i).wave = G.wave ∘ A.mirror from hFG]
    exact (mirror_support A subset_rfl G).trans
      (image_mono (subset_iUnion (fun j => tsupport (base.packet false j).wave) i))

private theorem depthPackets_disjoint {ι : Type*} {U : Set Shape41}
    (base : SignedPackets A ι U) (rest : SignedPackets A (ℕ × ι) (U \ stockSupport base))
    {k l : ℕ} (h : k ≠ l) (m : Bool) (i j : ι) :
    Disjoint (tsupport ((depthPackets base rest k).packet m i).wave)
      (tsupport ((depthPackets base rest l).packet m j).wave) := by
  cases k with
  | zero =>
    cases l with
    | zero => exact (h rfl).elim
    | succ l =>
      apply Disjoint.mono (stock_mem base m i) (rest.located m (l,j))
      cases m
      · exact disjoint_left.mpr fun _ hi hj => hj.2 hi
      · refine disjoint_left.mpr ?_
        rintro y ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
        exact hv.2 ((A.reflection.injective huv).symm ▸ hu)
  | succ k =>
    cases l with
    | zero =>
      apply Disjoint.symm
      apply Disjoint.mono (stock_mem base m j) (rest.located m (k,i))
      cases m
      · exact disjoint_left.mpr fun _ hi hj => hj.2 hi
      · refine disjoint_left.mpr ?_
        rintro y ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
        exact hv.2 ((A.reflection.injective huv).symm ▸ hu)
    | succ l =>
      exact rest.separate m (fun e => h (congrArg (Nat.succ ∘ Prod.fst) e))

variable (Q : PhysicalPatches A p)
  (L : ∀ (a : Fin 2) odd, SignedPackets A (BinIndex p) (Q.live a odd).region)
  (S : ∀ (a : Fin 3) odd t, SignedPackets A Unit (Q.spent a odd t).region)

private def liveDepth (a : Fin 2) (odd : Bool) : ℕ → SignedPackets A (BinIndex p) (Q.live a odd).region :=
  depthPackets (L a odd) (reservePackets (L a odd) (Q.live a odd).isOpen
    (Q.live a odd).nonempty (Q.live a odd).subsetPatch)

private def spentDepth (a : Fin 3) (odd : Bool) (t : Option ℕ) :
    ℕ → SignedPackets A Unit (Q.spent a odd t).region :=
  depthPackets (S a odd t) (reservePackets (S a odd t) (Q.spent a odd t).isOpen
    (Q.spent a odd t).nonempty (Q.spent a odd t).subsetPatch)

/-- Keep the original shape packages at depth zero. Each positive depth
uses the original chart, signs, arm, slot dates, radial bins and rank. -/
def shapes (k : ℕ) : Shapes A p :=
  shapesOfPackets A Q (fun a odd => liveDepth Q L a odd k) (fun a odd t => spentDepth Q S a odd t k)

theorem shapes_zero : shapes Q L S 0 = shapesOfPackets A Q L S := rfl

def colours (k : ℕ) : Set Shape41 :=
  {y | (∃ (a : Fin 2) (e : PartnerFrame.Signs) (i : BinIndex p), y ∈ tsupport ((shapes Q L S k).live a e i.1 i.2)) ∨
    (∃ a e t, y ∈ tsupport ((shapes Q L S k).spent a e t))}

theorem colours_disjoint : Pairwise (fun k l => Disjoint (colours Q L S k) (colours Q L S l)) := by
  intro k l hkl
  refine disjoint_left.mpr ?_
  rintro y (⟨a,e,i,hy⟩ | ⟨a,e,t,hy⟩) (⟨a',e',i',hy'⟩ | ⟨a',e',t',hy'⟩)
  · obtain ⟨ha, he, _, _⟩ := ((shapes Q L S k).liveLaw a e i.1 i.2).2.2.2.1 y hy
    obtain ⟨ha', he', _, _⟩ := ((shapes Q L S l).liveLaw a' e' i'.1 i'.2).2.2.2.1 y hy'
    cases Arm.live.inj (ha.symm.trans ha')
    cases he.symm.trans he'
    exact disjoint_left.mp (depthPackets_disjoint (L a e.2) _ hkl e.1 i i') hy hy'
  · exact Arm.noConfusion ((((shapes Q L S k).liveLaw a e i.1 i.2).2.2.2.1 y hy).1.symm.trans
      (((shapes Q L S l).spentLaw a' e' t').2.2.2 y hy').1)
  · exact Arm.noConfusion ((((shapes Q L S k).spentLaw a e t).2.2.2 y hy).1.symm.trans
      (((shapes Q L S l).liveLaw a' e' i'.1 i'.2).2.2.2.1 y hy').1)
  · obtain ⟨ha, he, _, _⟩ := ((shapes Q L S k).spentLaw a e t).2.2.2 y hy
    obtain ⟨ha', he', _, _⟩ := ((shapes Q L S l).spentLaw a' e' t').2.2.2 y hy'
    obtain ⟨rfl, rfl⟩ := Arm.spent.inj (ha.symm.trans ha')
    cases he.symm.trans he'
    exact disjoint_left.mp (depthPackets_disjoint (S a e.2 t) _ hkl e.1 () ()) hy hy'

private theorem slotWave_zero (d : Mesh s) (k : ℕ) (z : QG.ScalarModel.BH.IdleLaw.Slot)
    (e : PartnerFrame.Signs) (j : Fin p.n) (ζ : ℝ) {y : Shape41} (hy : y ∉ colours Q L S k) :
    EmissionRadial.slotWave (shapes Q L S k) d z e j ζ y = 0 := by
  cases z with
  | resident a m j =>
    have h (b : Fin p.bins) (i : Fin (p.size b)) : (shapes Q L S k).live a e b i y = 0 :=
      not_ne_iff.mp (fun hn => hy (Or.inl ⟨a, e, ⟨b,i⟩, subset_tsupport _ hn⟩))
    simp [EmissionRadial.slotWave, Shapes.liveWave, h]
  | departed a t =>
    have h : (shapes Q L S k).spent a e t y = 0 :=
      not_ne_iff.mp (fun hn => hy (Or.inr ⟨a, e, t, subset_tsupport _ hn⟩))
    simp [EmissionRadial.slotWave, h]

theorem slotWave_mirror (M : Shapes A p) (d : Mesh s) (z : QG.ScalarModel.BH.IdleLaw.Slot)
    (e : PartnerFrame.Signs) (j : Fin p.n) (ζ : ℝ) (y : Shape41) :
    EmissionRadial.slotWave M d z e j ζ (A.mirror y) =
      EmissionRadial.slotWave M d z (flipSpatial e) j ζ y := by
  have flip : flipSpatial (flipSpatial e) = e := by cases e; simp [flipSpatial]
  cases z with
  | resident a m j =>
    unfold EmissionRadial.slotWave Shapes.liveWave
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro b _
    rw [show M.live a e l b (A.mirror y) = M.live a (flipSpatial e) l b y by
      simpa only [flip] using M.liveMirror a (flipSpatial e) l b y]
  | departed a t =>
    simp only [EmissionRadial.slotWave]
    rw [show M.spent a e t (A.mirror y) = M.spent a (flipSpatial e) t y by
      simpa only [flip] using M.spentMirror a (flipSpatial e) t y]

theorem support (d : Mesh s) (k : ℕ) (z : QG.ScalarModel.BH.IdleLaw.Slot) (e : PartnerFrame.Signs)
    (j : Fin p.n) (rev : Bool) (ζ : ℝ) {y : Shape41}
    (hy : EmissionSpace.signed (shapes Q L S k) d z e j rev ζ y ≠ 0) :
    y ∈ colours Q L S k := by
  by_contra hm
  apply hy
  cases rev
  · exact slotWave_zero Q L S d k z e j ζ hm
  · simp [EmissionSpace.signed, Chart.timeReverse, slotWave_mirror,
      slotWave_zero Q L S d k z (flipSpatial e) j ζ hm]

/-- The signed radial columns of one chart, prior to Fock placement. -/
structure Chain (d : Mesh s) (M : Shapes A p) where
  shapes : ℕ → Shapes A p
  original : shapes 0 = M
  colours : ℕ → Set Shape41
  disjoint : Pairwise (fun k l => Disjoint (colours k) (colours l))
  support : ∀ k z e j rev ζ y,
    EmissionSpace.signed (shapes k) d z e j rev ζ y ≠ 0 → y ∈ colours k

def chain (d : Mesh s) : Chain d (shapesOfPackets A Q L S) where
  shapes := shapes Q L S
  original := shapes_zero Q L S
  colours := colours Q L S
  disjoint := colours_disjoint Q L S
  support := fun k z e j rev ζ _ => support Q L S d k z e j rev ζ

section Selected

open QG.Canonical.BH.IdleLaw (Live)
open PhysicalShapeDemand (LiveKey)
open PhysicalPolygonArmPatches (Allocation)
open PhysicalOpeningFrames (frameHaar_uniform)
open private patches from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalQuantitativeShapes
open private reserveAllocation half_radius_lt patches_disjoint from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalShapeDyads
open private key from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalShapeDyads
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {period copies j : ℕ} {hp : 0 < period} {δ : ℝ}

private def dyadChain (D : PhysicalShapeDyads.Dyad B hp copies j δ)
    {μ : Measure Mat3} (hμ : uniformFrames μ) (q : Fin copies) (l : LiveKey B j)
    (d : Mesh l.val.val) : Chain d (D.shapes hμ q l) := by
  letI := D.countable
  let i := PhysicalPolygonDyadColours.colour hp j
  let R := reserveAllocation D
  let hFin := Allocation.region_subset (PhysicalShapeDyads.residueRegions period) (i, Arm.live 0, false)
  let hRes := Allocation.region_subset (PhysicalShapeDyads.residueRegions period) (i, Arm.live 0, true)
  let hSep := patches_disjoint i
  let hρ := half_radius_lt D
  let hw := D.window l
  exact chain (patches D.grid R hFin hRes hSep hρ hμ q l hw)
    (PhysicalQuantitativeShapes.livePackets D.grid R hFin hRes hSep hρ hμ q l hw)
    (PhysicalQuantitativeShapes.spentPackets D.grid R hFin hRes hSep hρ hμ q l hw) d

/-- The actual selected opening keeps its packed clock and chart literally, with
all original forward and time-reversed columns at depth zero. -/
def selected (S : PhysicalStationaryOpening.Family B) (l : Live B) :
    Chain (S.table.atKey l).d (S.table.atKey l).polygonShapes :=
  let a := late S.charts S.floor l
  dyadChain (S.charts.dyad l.val.1 a.property) frameHaar_uniform S.copy (key S.charts a)
    (S.table.atKey l).d

end Selected

end QG.Scalar.Microscopic.PhysicalPolygonCopyShapes
