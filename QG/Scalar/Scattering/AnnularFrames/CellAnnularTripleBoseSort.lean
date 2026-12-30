import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleCutChart
import QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocitySpin

/-! Disjoint labellings of the two regular sorted three-particle cuts. -/

noncomputable section
open Filter Function MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson QG.Scalar.Binding

open private tripleSort_eq_refl from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleChart
open private tripleSort_unique from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleFrame
open private rotationIdentity from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit
open private restTriplePerm from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleRegular

private abbrev TriplePerm := Equiv.Perm (Fin 3)

local instance : MeasurableSpace TriplePerm := ⊤
local instance : MeasurableSingletonClass TriplePerm := ⟨fun _ => trivial⟩

private def triplePermute (σ : TriplePerm) : Shell 3 ≃ᵐ Shell 3 where
  toFun q := q ∘ σ
  invFun q := q ∘ σ.symm
  left_inv q := by funext i; exact congrArg q (σ.apply_symm_apply i)
  right_inv q := by funext i; exact congrArg q (σ.symm_apply_apply i)
  measurable_toFun := (Boson.shell_perm_preserving σ).measurable
  measurable_invFun := (Boson.shell_perm_preserving σ.symm).measurable

/-- The copies of a sorted cut in all six label orderings. -/
def tripleLabelledPiece (b : Bool) : Set (Shell 3) :=
  ⋃ σ : TriplePerm, triplePermute σ '' sortedTriplePiece b

theorem measurableSet_tripleLabelledPiece (b : Bool) : MeasurableSet (tripleLabelledPiece b) :=
  MeasurableSet.iUnion fun σ =>
    (triplePermute σ).measurableSet_image.mpr (measurableSet_sortedTriplePiece b)

theorem tripleLabelledPiece_perm (b : Bool) (σ : Equiv.Perm (Fin 3)) (q : Shell 3) :
    q ∘ σ ∈ tripleLabelledPiece b ↔ q ∈ tripleLabelledPiece b := by
  have h (τ : TriplePerm) : ∀ {p : Shell 3}, p ∈ tripleLabelledPiece b →
      p ∘ τ ∈ tripleLabelledPiece b := by
    intro p hp
    obtain ⟨ρ, r, hr, rfl⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨τ.trans ρ, r, hr, rfl⟩
  refine ⟨fun hq => ?_, h σ⟩
  have hh := h σ.symm hq
  have he : (q ∘ σ) ∘ σ.symm = q := by
    funext i
    exact congrArg q (σ.apply_symm_apply i)
  rwa [he] at hh

theorem tripleSort_labelled (b : Bool) (q : sortedTriplePiece b) (σ : Equiv.Perm (Fin 3)) :
    tripleSort (q.val ∘ σ) = σ.symm := by
  apply (tripleSort_unique (σ := σ.symm) ?_).symm
  change StrictMono (fun i => ‖q.val (σ (σ.symm i))‖)
  have hp : StrictMono (fun i => ‖q.val i‖) := (sortedTriplePiece_subset b q.property).1.2
  simpa only [Equiv.apply_symm_apply] using hp

theorem tripleSort_reconstruct (b : Bool) (q : sortedTriplePiece b) (σ : Equiv.Perm (Fin 3)) :
    (q.val ∘ σ) ∘ tripleSort (q.val ∘ σ) = q.val := by
  rw [tripleSort_labelled b q σ]
  funext i
  exact congrArg q.val (σ.apply_symm_apply i)

theorem tripleLabelledPiece_disjoint : Disjoint (tripleLabelledPiece true) (tripleLabelledPiece false) := by
  apply disjoint_left.mpr
  intro q h₁ h₂
  obtain ⟨σ, p, hp, hq⟩ := mem_iUnion.mp h₁
  obtain ⟨τ, r, hr, ht⟩ := mem_iUnion.mp h₂
  change p ∘ σ = q at hq
  change r ∘ τ = q at ht
  have hq₁ := tripleSort_reconstruct true ⟨p, hp⟩ σ
  have hq₂ := tripleSort_reconstruct false ⟨r, hr⟩ τ
  change (p ∘ σ) ∘ tripleSort (p ∘ σ) = p at hq₁
  change (r ∘ τ) ∘ tripleSort (r ∘ τ) = r at hq₂
  rw [hq] at hq₁
  rw [ht] at hq₂
  exact hr.2 ((hq₁.symm.trans hq₂) ▸ hp.2)

theorem pairwiseDisjoint_tripleLabelledPiece (b : Bool) :
    Pairwise (Disjoint on fun σ : Equiv.Perm (Fin 3) => triplePermute σ '' sortedTriplePiece b) := by
  intro σ τ h
  refine disjoint_left.mpr ?_
  intro q hσ hτ
  obtain ⟨p, hp, hq⟩ := hσ
  obtain ⟨r, hr, hqr⟩ := hτ
  apply h
  have h₁ := tripleSort_labelled b ⟨p, hp⟩ σ
  have h₂ := tripleSort_labelled b ⟨r, hr⟩ τ
  change p ∘ σ = q at hq
  change r ∘ τ = q at hqr
  rw [hq] at h₁
  rw [hqr] at h₂
  simpa only [Equiv.symm_symm] using congrArg Equiv.symm (h₁.symm.trans h₂)

theorem ae_mem_tripleLabelledPieces :
    ∀ᵐ q ∂occupationRestMeasure 1, q ∈ tripleLabelledPiece true ∪ tripleLabelledPiece false := by
  filter_upwards [ae_tripleFrameDomain, ae_occupationRestMeasure_total 1] with q hq ht
  let σ := tripleSort q
  let p := q ∘ σ
  have hp : p ∈ sortedUnitRestTriple :=
    ⟨⟨tripleFrameDomain_rotate_perm hq rotationIdentity σ, tripleSort_strict hq.1⟩,
      (total_perm σ q).trans ht⟩
  have he : triplePermute σ.symm p = q := by
    funext i
    exact congrArg q (σ.apply_symm_apply i)
  by_cases h : p ∈ balancedSortedTriplePatch
  · exact Or.inl (mem_iUnion.mpr ⟨σ.symm, p, ⟨hp, h⟩, he⟩)
  · exact Or.inr (mem_iUnion.mpr ⟨σ.symm, p, ⟨hp, h⟩, he⟩)

def labelSortedTriple (b : Bool) (z : sortedTriplePiece b × TriplePerm) : Shell 3 :=
  z.1.val ∘ z.2

private theorem measurable_labelSortedTriple (b : Bool) : Measurable (labelSortedTriple b) := by
  apply measurable_from_prod_countable_left
  intro σ
  exact (triplePermute σ).measurable.comp measurable_subtype_coe

theorem labelSortedTriple_embedding (b : Bool) : MeasurableEmbedding (labelSortedTriple b) := by
  refine ⟨?_, measurable_labelSortedTriple b, ?_⟩
  · intro s t h
    have he : s.2 = t.2 := by
      have h₁ := tripleSort_labelled b s.1 s.2
      have h₂ := tripleSort_labelled b t.1 t.2
      change s.1.val ∘ s.2 = t.1.val ∘ t.2 at h
      rw [h] at h₁
      simpa only [Equiv.symm_symm] using congrArg Equiv.symm (h₁.symm.trans h₂)
    refine Prod.ext (Subtype.ext ?_) he
    change s.1.val ∘ s.2 = t.1.val ∘ t.2 at h
    rw [he] at h
    exact (triplePermute t.2).injective h
  · intro A hA
    have he : labelSortedTriple b '' A = ⋃ σ : TriplePerm,
        (fun q : sortedTriplePiece b => triplePermute σ q.val) '' ((fun q => (q, σ)) ⁻¹' A) := by
      ext q
      constructor
      · rintro ⟨⟨p, σ⟩, hp, rfl⟩
        exact mem_iUnion.mpr ⟨σ, p, hp, rfl⟩
      · intro hq
        obtain ⟨σ, p, hp, rfl⟩ := mem_iUnion.mp hq
        exact ⟨(p, σ), hp, rfl⟩
    rw [he]
    exact MeasurableSet.iUnion fun σ => (((triplePermute σ).measurableEmbedding).comp
      (MeasurableEmbedding.subtype_coe (measurableSet_sortedTriplePiece b))).measurableSet_image.mpr
        ((measurable_id.prodMk measurable_const) hA)

theorem labelSortedTriple_range (b : Bool) : range (labelSortedTriple b) = tripleLabelledPiece b := by
  ext q
  constructor
  · rintro ⟨⟨p, σ⟩, rfl⟩
    exact mem_iUnion.mpr ⟨σ, p.val, p.property, rfl⟩
  · intro hq
    obtain ⟨σ, p, hp, he⟩ := mem_iUnion.mp hq
    exact ⟨(⟨p, hp⟩, σ), he⟩

/-- The counting weights of the six actual labels. -/
def tripleLabelMeasure : Measure TriplePerm := Measure.sum fun σ : TriplePerm => Measure.dirac σ

theorem labelSortedTriple_measurePreserving (b : Bool) :
    MeasurePreserving (labelSortedTriple b)
      ((Measure.comap (Subtype.val : sortedTriplePiece b → Shell 3)
        (occupationRestMeasure 1)).prod tripleLabelMeasure)
      ((occupationRestMeasure 1).restrict (tripleLabelledPiece b)) := by
  let μ : Measure (Shell 3) := occupationRestMeasure 1
  let _ : IsFiniteMeasure μ := finite_occupationRestMeasure 1
  let ν := Measure.comap (Subtype.val : sortedTriplePiece b → Shell 3) μ
  let _ : IsFiniteMeasure ν := inferInstanceAs
    (IsFiniteMeasure (Measure.comap (Subtype.val : sortedTriplePiece b → Shell 3) μ))
  have hmap (σ : TriplePerm) : Measure.map (fun q : sortedTriplePiece b => triplePermute σ q.val) ν =
      μ.restrict (triplePermute σ '' sortedTriplePiece b) := by
    let e := triplePermute σ
    have hex : e ⁻¹' (e '' sortedTriplePiece b) = sortedTriplePiece b :=
      e.injective.preimage_image _
    have hp : Measure.map e μ = μ := (restTriplePerm σ).map_eq
    rw [show (fun q : sortedTriplePiece b => e q.val) = e ∘ Subtype.val from rfl,
      ← Measure.map_map e.measurable measurable_subtype_coe,
      (MeasurableEmbedding.subtype_coe (measurableSet_sortedTriplePiece b)).map_comap,
      Subtype.range_coe]
    calc
      _ = (Measure.map e μ).restrict (e '' sortedTriplePiece b) := by rw [e.restrict_map, hex]
      _ = _ := by rw [hp]
  have hmeas := measurable_labelSortedTriple b
  refine ⟨hmeas, ?_⟩
  change Measure.map (labelSortedTriple b) (ν.prod tripleLabelMeasure) = _
  unfold tripleLabelMeasure
  rw [Measure.prod_sum_right, Measure.map_sum hmeas.aemeasurable]
  simp_rw [Measure.prod_dirac, Measure.map_map hmeas measurable_prodMk_right]
  change (Measure.sum fun σ : TriplePerm => Measure.map
    (fun q : sortedTriplePiece b => triplePermute σ q.val) ν) = _
  simp_rw [hmap]
  apply Measure.ext
  intro A hA
  rw [Measure.sum_apply _ hA, Measure.restrict_apply hA]
  simp_rw [Measure.restrict_apply hA]
  rw [tripleLabelledPiece, inter_iUnion]
  exact (measure_iUnion ((pairwiseDisjoint_tripleLabelledPiece b).mono fun i j hij =>
    hij.mono inter_subset_right inter_subset_right) (fun σ => hA.inter
      ((triplePermute σ).measurableSet_image.mpr (measurableSet_sortedTriplePiece b)))).symm

/-- Separate the physically ordered momenta from the discrete label. -/
def sortedTripleLabelChart (b : Bool) : (sortedTriplePiece b × TriplePerm) ≃ᵐ tripleLabelledPiece b := by
  let f (z : sortedTriplePiece b × TriplePerm) : tripleLabelledPiece b :=
    ⟨labelSortedTriple b z, labelSortedTriple_range b ▸ mem_range_self z⟩
  have he := labelSortedTriple_embedding b
  have hf : Bijective f := ⟨fun x y h => he.injective (congrArg Subtype.val h), fun z => by
    have hz : z.val ∈ range (labelSortedTriple b) := by
      rw [labelSortedTriple_range]
      exact z.property
    obtain ⟨x, hx⟩ := hz
    exact ⟨x, Subtype.ext hx⟩⟩
  let e := Equiv.ofBijective f hf
  refine ⟨e, he.measurable.subtype_mk, ?_⟩
  intro A hA
  have hpre : e.symm ⁻¹' A = Subtype.val ⁻¹' (labelSortedTriple b '' A) := by
    ext z
    constructor
    · intro hz
      exact ⟨e.symm z, hz, congrArg Subtype.val (e.apply_symm_apply z)⟩
    · rintro ⟨x, hx, hz⟩
      have heq : e x = z := Subtype.ext hz
      exact show e.symm z ∈ A by simpa only [← heq, Equiv.symm_apply_apply] using hx
  rw [hpre]
  exact measurable_subtype_coe (he.measurableSet_image.mpr hA)

theorem sortedTripleLabelChart_apply (b : Bool) (z : sortedTriplePiece b × TriplePerm) :
    (sortedTripleLabelChart b z).val = labelSortedTriple b z := rfl

theorem sortedTripleLabelChart_measurePreserving (b : Bool) :
    MeasurePreserving (sortedTripleLabelChart b)
      ((Measure.comap (Subtype.val : sortedTriplePiece b → Shell 3)
        (occupationRestMeasure 1)).prod tripleLabelMeasure)
      (Measure.comap (Subtype.val : tripleLabelledPiece b → Shell 3) (occupationRestMeasure 1)) := by
  let e := sortedTripleLabelChart b
  let h := MeasurableEmbedding.subtype_coe (measurableSet_tripleLabelledPiece b)
  refine ⟨e.measurable, h.map_injective ?_⟩
  rw [Measure.map_map h.measurable e.measurable, h.map_comap, Subtype.range_coe]
  exact (labelSortedTriple_measurePreserving b).map_eq

private def tripleSpinIndexRelabel (σ : TriplePerm) : Spins 3 ≃ Spins 3 where
  toFun i := i ∘ σ
  invFun i := i ∘ σ.symm
  left_inv i := by funext l; exact congrArg i (σ.apply_symm_apply l)
  right_inv i := by funext l; exact congrArg i (σ.symm_apply_apply l)

/-- Relabel the spin indices in the same order as the labelled momentum. -/
def tripleSpinRelabel (σ : Equiv.Perm (Fin 3)) : FixedTotalSpin 1 ≃ₗᵢ[ℂ] FixedTotalSpin 1 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (tripleSpinIndexRelabel σ)

theorem tripleSpinRelabel_apply (σ : Equiv.Perm (Fin 3)) (v : FixedTotalSpin 1) (i : Spins 3) :
    (tripleSpinRelabel σ v).ofLp i = v.ofLp (i ∘ σ.symm) := rfl

theorem tripleSpinRelabel_screen (σ : Equiv.Perm (Fin 3)) {q : Shell 3} {v : FixedTotalSpin 1}
    (hv : SpinScreened q v.ofLp) : SpinScreened (q ∘ σ) (tripleSpinRelabel σ v).ofLp := by
  intro l i
  have hupdate (a : ScalarModel.Component) :
      update i l a ∘ σ.symm = update (i ∘ σ.symm) (σ l) a := by
    simpa only [Equiv.symm_apply_apply] using
      (update_comp_eq_of_injective i σ.symm.injective (σ l) a)
  simpa only [tripleSpinRelabel_apply, Function.comp_apply, hupdate] using
    hv (σ l) (i ∘ σ.symm)

theorem tripleSpinRelabel_weight (σ : Equiv.Perm (Fin 3)) (i : Spins 3) :
    RowSign.weight (i ∘ σ) = RowSign.weight i := by
  unfold RowSign.weight
  exact Fintype.prod_equiv σ (fun l => if i (σ l) = sc then (-1 : ℂ) else 1)
    (fun l => if i l = sc then (-1 : ℂ) else 1) (fun _ => rfl)

end QG.Scalar.Scattering.AnnularFrame
