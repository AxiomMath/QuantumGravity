import QG.Approximation.FiniteNets.PricedLists

/-! Equal-time Gram comparisons at the common cut. A prescribed
energy uses its own prices, compressed lines and placements. The
smaller label sets still cover a neighborhood of every sample. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Witness
open ScalarModel QG.Approximation QG.Boson

def jointLists (L M : LabelLists) : LabelLists where
  sets n j := L.sets n j ∩ M.sets n j
  grows n _ _ h := Set.inter_subset_inter (L.grows n h) (M.grows n h)
  cover n z := by
    obtain ⟨i,hi⟩ := L.cover n z
    obtain ⟨j,hj⟩ := M.cover n z
    exact ⟨max i j,inter_mem (mem_of_superset hi (L.grows n (le_max_left ..)))
      (mem_of_superset hj (M.grows n (le_max_right ..)))⟩

variable {c : Constants} {P : WeightedAxes} {L M : LabelLists} {l : ℕ → ℕ}
    {H : Hilbert} {D : Dynamics H c.hbar} {S : Sectors H} {A : Snapshot H}
    {j k : ℕ} {d : Levels k} {v : Fin k → H.E}

theorem restrictPrices (hp : PricedLists (c := c) D M l) (L : LabelLists) :
    PricedLists (c := c) D (jointLists L M) l :=
  ⟨hp.stable,hp.words,fun n i => (hp.small n i).subset (Set.image_mono Set.inter_subset_right)⟩

theorem restrictTable (hs : Simulates c P A L j d v) (M : LabelLists) :
    Simulates c P A (jointLists L M) j d v := by
  intro η hη
  obtain ⟨N,hN⟩ := hs η hη
  refine ⟨N,fun B hB => ?_⟩
  obtain ⟨r,f,hf,hg⟩ := hN B hB
  have hsub : ∀ u, (jointLists L M).tested j u → L.tested j u := by
    rintro u ⟨n,hn,hw,h⟩
    exact ⟨n,hn,hw,fun a ha => (h a ha).1⟩
  let includeTest (a : SlotTest (jointLists L M) j k) : SlotTest L j k :=
    (⟨a.1.val,hsub _ a.1.property⟩,a.2)
  exact ⟨r,f,hf,fun θ a b => hg θ (includeTest a) (includeTest b)⟩

def EqualTime (c : Constants) (P : WeightedAxes) (L : LabelLists) : Prop :=
  let D := (Boson.continuum c).D
  ∀ j : ℕ, 0 < j → ∀ {k} (d : Levels k) (v : Fin k → completedHilbert.E), Orthonormal ℂ v →
    (∀ i, v i ∈ admissible D completedSectors (d.sign i)) →
    Simulates c P (current D) L j d v

variable {m : Identification completedHilbert} (h : MapLaws (elementaryBoundary c) m)

theorem MapLaws.sameSnapshot : current h.onCut.dynamics = current (Boson.continuum c).D := by
  apply congrArg₂ Snapshot.mk
  · exact funext fun _ => LinearIsometryEquiv.ext fun _ => rfl
  refine funext fun z => Recognition.graphExt fun v w => ?_
  exact (Spectral.transportGraph
    (carried (cutMaps m).field ((elementaryBoundary c).laws.field z)) Recognition.freqMeas v w).symm

theorem MapLaws.sameLines (s : ℂ) :
    admissible h.onCut.dynamics completedSectors s =
      admissible (Boson.continuum c).D completedSectors s := by
  ext x
  exact and_congr ⟨fun hx => regular_inverse h.onCut hx,fun hx => regular_forward h.onCut hx⟩ Iff.rfl

variable (e : EqualTime c P L)
include e

theorem EqualTime.free :
    ∃ F, Prepares c P (Boson.values c) F := by
  obtain ⟨M,l,hp,_⟩ := free_matrices c
  have hc := (restrictPrices hp L).matrix (Boson.parity c) (Boson.runs c)
  exact ⟨_,prepares_from_grams (continuum_dimension (c := c) P (Boson.continuum c)) hc
    fun j hj _ d v hv ha => restrictTable (e j hj d v hv ha) M⟩

theorem EqualTime.prescribed :
    ∃ F, Prepares c P (prescribedActions h.onCut).values F := by
  obtain ⟨M,l,hp,_⟩ := prescribed_matrices h
  have hc := (restrictPrices hp L).matrix (prescribedParity h.onCut)
    (prescribedActions h.onCut).runs
  refine ⟨_,prepares_from_grams
    (continuum_dimension (c := c) P (h.onCut.continuum (Boson.cutPowerCore c))) hc ?_⟩
  intro j hj k d v hv ha
  rw [h.sameSnapshot]
  exact restrictTable (e j hj d v hv fun i => h.sameLines _ ▸ ha i) M

end QG.Witness
