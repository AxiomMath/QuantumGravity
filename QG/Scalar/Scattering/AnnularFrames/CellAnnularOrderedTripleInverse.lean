import QG.Scalar.Scattering.AnnularFrames.CellAnnularOrderedTripleOccupation

/-! Reading the exact counted triple/spectator coefficients in the physical cut. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical.LogMass

open private measurable_tripleRestShape
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularOrderedTripleMeasure
open private activeTripleWeight measurable_activeTripleWeight
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularOrderedTripleSpectators

local instance : MeasurableSpace Component := ⊤
local instance : MeasurableSingletonClass Component := ⟨fun _ => trivial⟩

abbrev OrderedTripleSpinCoordinates (b : Bool) (n : ℕ) :=
  (Shell n × OrderedTripleCoordinates b) × (Spins n × Spins 3)

abbrev OrderedTripleOccupationSpin (n : ℕ) :=
  Shell (2+(1+n)) × Spins (2+(1+n))

abbrev orderedTripleSpinCoordinateMeasure (b : Bool) (n : ℕ) (P : Four) :
    Measure (OrderedTripleSpinCoordinates b n) :=
  (orderedTripleSpectatorMeasure b n P).prod
    ((Measure.count : Measure (Spins n)).prod (Measure.count : Measure (Spins 3)))

abbrev orderedTripleCutSpinMeasure (b : Bool) (n : ℕ) (P : Four) :
    Measure (OrderedTripleOccupationSpin n) :=
  ((occupationFibreMeasure (1+n) P).restrict (orderedTripleOccupationCut b n)).prod
    (Measure.count : Measure (Spins (2+(1+n))))

abbrev orderedTripleSpinCoordinateMap (b : Bool) (n : ℕ) (P : Four) :
    OrderedTripleSpinCoordinates b n → OrderedTripleOccupationSpin n :=
  Prod.map (orderedTripleOccupationMap b n P) (occupationSlotEquiv 1 n Component)

private def orderedTripleSpinCut (b : Bool) (n : ℕ) : Set (OrderedTripleOccupationSpin n) :=
  Prod.fst ⁻¹' orderedTripleOccupationCut b n

private theorem measurableSet_orderedTripleSpinCut (b : Bool) (n : ℕ) :
    MeasurableSet (orderedTripleSpinCut b n) :=
  (measurableSet_orderedTripleOccupationCut b n).preimage measurable_fst

private def readCutCoordinates (b : Bool) (n : ℕ) (p : orderedTripleSpinCut b n) :
    OrderedTripleSpinCoordinates b n :=
  let z := (occupationSlotEquiv 1 n Space3).symm p.val.1
  ((z.1, (orderedTripleChart b).symm ⟨restShape z.2, p.property⟩),
    (occupationSlotEquiv 1 n Component).symm p.val.2)

private theorem measurable_readCutCoordinates (b : Bool) (n : ℕ) :
    Measurable (readCutCoordinates b n) := by
  have hz := (occupationSlotEquiv 1 n Space3).symm.measurable.comp
    (measurable_fst.comp (measurable_subtype_coe :
      Measurable (Subtype.val : orderedTripleSpinCut b n → OrderedTripleOccupationSpin n)))
  have hq := measurable_tripleRestShape.comp hz.snd
  have hshape : Measurable (fun p : orderedTripleSpinCut b n =>
      (⟨restShape ((occupationSlotEquiv 1 n Space3).symm p.val.1).2, p.property⟩ :
        tripleLabelledPiece b)) := hq.subtype_mk
  have hi := (occupationSlotEquiv 1 n Component).symm.measurable.comp
    (measurable_snd.comp (measurable_subtype_coe :
      Measurable (Subtype.val : orderedTripleSpinCut b n → OrderedTripleOccupationSpin n)))
  exact (hz.fst.prodMk ((orderedTripleChart b).symm.measurable.comp hshape)).prodMk hi

private theorem ae_orderedTripleResidual_future (b : Bool) (n : ℕ) (P : Four) :
    ∀ᵐ z ∂orderedTripleSpinCoordinateMeasure b n P, P - total z.1.1 ∈ futureCone := by
  have h : ∀ᵐ k ∂(spectatorMomentumMeasure n).withDensity (activeTripleWeight n P),
      P - total k ∈ futureCone :=
    (ae_withDensity_iff (measurable_activeTripleWeight n P)).mpr <| ae_of_all _ fun k hk => by
      by_contra hn
      exact hk (indicator_of_notMem hn _)
  have h₁ : ∀ᵐ z ∂orderedTripleSpectatorMeasure b n P, P - total z.1 ∈ futureCone :=
    (Measure.quasiMeasurePreserving_fst (ν := orderedTripleMeasure b)).ae h
  exact Measure.quasiMeasurePreserving_fst.ae h₁

private theorem readCutCoordinates_leftInverse (b : Bool) (n : ℕ) (P : Four)
    (z : OrderedTripleSpinCoordinates b n) (h : P - total z.1.1 ∈ futureCone) :
    ∃ hp : orderedTripleSpinCoordinateMap b n P z ∈ orderedTripleSpinCut b n,
      readCutCoordinates b n ⟨orderedTripleSpinCoordinateMap b n P z, hp⟩ = z := by
  let e := occupationSlotEquiv 1 n Space3
  let s := occupationSlotEquiv 1 n Component
  let q := orderedTripleSpectatorMap b n P z.1
  have hq : restShape q.2 = (orderedTripleChart b z.1.2).val :=
    restShape_orderedTripleAt b h z.1.2
  have hp : orderedTripleSpinCoordinateMap b n P z ∈ orderedTripleSpinCut b n := by
    change restShape (e.symm (e q)).2 ∈ tripleLabelledPiece b
    rw [e.symm_apply_apply, hq]
    exact (orderedTripleChart b z.1.2).property
  refine ⟨hp, ?_⟩
  have hr : ((e.symm (e q)).1,
      (orderedTripleChart b).symm ⟨restShape (e.symm (e q)).2, hp⟩) = z.1 := by
    have ht : (⟨restShape (e.symm (e q)).2, hp⟩ : tripleLabelledPiece b) =
        orderedTripleChart b z.1.2 := Subtype.ext
      ((congrArg (fun y : Shell n × Shell 3 => restShape y.2) (e.symm_apply_apply (x := q))).trans hq)
    rw [ht, (orderedTripleChart b).symm_apply_apply, e.symm_apply_apply]
    rfl
  exact Prod.ext hr (s.symm_apply_apply z.2)

/-- Read a coefficient by the inverse cut chart and extend by zero outside its domain. -/
def orderedTripleReadCoefficient (b : Bool) (n : ℕ)
    (f : OrderedTripleSpinCoordinates b n → ℂ) (p : OrderedTripleOccupationSpin n) : ℂ :=
  if hp : p ∈ orderedTripleSpinCut b n then f (readCutCoordinates b n ⟨p, hp⟩) else 0

theorem measurable_orderedTripleReadCoefficient (b : Bool) (n : ℕ)
    {f : OrderedTripleSpinCoordinates b n → ℂ} (hf : Measurable f) :
    Measurable (orderedTripleReadCoefficient b n f) :=
  (hf.comp (measurable_readCutCoordinates b n)).dite measurable_const
    (measurableSet_orderedTripleSpinCut b n)

theorem ae_orderedTripleReadCoefficient (b : Bool) (n : ℕ) (P : Four)
    (f : OrderedTripleSpinCoordinates b n → ℂ) :
    orderedTripleReadCoefficient b n f ∘ orderedTripleSpinCoordinateMap b n P
      =ᵐ[orderedTripleSpinCoordinateMeasure b n P] f := by
  filter_upwards [ae_orderedTripleResidual_future b n P] with z hz
  obtain ⟨hp, hinv⟩ := readCutCoordinates_leftInverse b n P z hz
  simp only [Function.comp_apply, orderedTripleReadCoefficient, dite_eq_left hp, hinv]

/-- Pullback is onto the counted cut coefficients, with the reciprocal read-coordinate formula. -/
def orderedTripleOccupationSpinLpEquiv (b : Bool) (n : ℕ) (P : Four) :
    Lp ℂ 2 (orderedTripleCutSpinMeasure b n P) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (orderedTripleSpinCoordinateMeasure b n P) := by
  let hp := orderedTripleOccupationSpinMap_measurePreserving b n P
  apply LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ _ hp)
  intro f
  let g := orderedTripleReadCoefficient b n f
  have hg : Measurable g := measurable_orderedTripleReadCoefficient b n
    (Lp.stronglyMeasurable f).measurable
  have hcomp : MemLp (g ∘ orderedTripleSpinCoordinateMap b n P) 2
      (orderedTripleSpinCoordinateMeasure b n P) :=
    (Lp.memLp f).ae_eq (ae_orderedTripleReadCoefficient b n P f).symm
  have hgm : AEStronglyMeasurable g (Measure.map (orderedTripleSpinCoordinateMap b n P)
      (orderedTripleSpinCoordinateMeasure b n P)) := hg.aestronglyMeasurable
  have hm := (memLp_map_measure_iff hgm hp.measurable.aemeasurable).mpr hcomp
  rw [hp.map_eq] at hm
  refine ⟨hm.toLp g, Lp.ext ?_⟩
  have hgf : (fun z => hm.toLp g (orderedTripleSpinCoordinateMap b n P z))
      =ᵐ[orderedTripleSpinCoordinateMeasure b n P]
        (fun z => g (orderedTripleSpinCoordinateMap b n P z)) :=
    hp.quasiMeasurePreserving.ae (MemLp.coeFn_toLp hm)
  exact (Lp.coeFn_compMeasurePreserving (hm.toLp g) hp).trans
    (hgf.trans (ae_orderedTripleReadCoefficient b n P f))

theorem ae_orderedTripleOccupationSpinLpEquiv_symm (b : Bool) (n : ℕ) (P : Four)
    (f : Lp ℂ 2 (orderedTripleSpinCoordinateMeasure b n P)) :
    ⇑((orderedTripleOccupationSpinLpEquiv b n P).symm f)
      =ᵐ[orderedTripleCutSpinMeasure b n P] orderedTripleReadCoefficient b n f := by
  let E := orderedTripleOccupationSpinLpEquiv b n P
  let g := E.symm f
  let hp := orderedTripleOccupationSpinMap_measurePreserving b n P
  have h := Lp.coeFn_compMeasurePreserving g hp
  change ⇑(E g) =ᵐ[orderedTripleSpinCoordinateMeasure b n P]
    (g ∘ orderedTripleSpinCoordinateMap b n P) at h
  rw [E.apply_symm_apply] at h
  have hg : Measurable (orderedTripleReadCoefficient b n f) :=
    measurable_orderedTripleReadCoefficient b n (Lp.stronglyMeasurable f).measurable
  have he : Measure.map (orderedTripleSpinCoordinateMap b n P)
      (orderedTripleSpinCoordinateMeasure b n P) = orderedTripleCutSpinMeasure b n P := hp.map_eq
  have ha := (ae_map_iff hp.measurable.aemeasurable
    (measurableSet_eq_fun (Lp.stronglyMeasurable g).measurable hg)).mpr
    (h.symm.trans (ae_orderedTripleReadCoefficient b n P f).symm)
  exact (congrArg (fun μ : Measure (OrderedTripleOccupationSpin n) =>
    ∀ᵐ p ∂μ, g p = orderedTripleReadCoefficient b n f p) he).mp ha

end QG.Scalar.Scattering.AnnularFrame
