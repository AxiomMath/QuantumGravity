import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonParameter

/-! Lift the exact centred-leg geometry to the total momentum and
optional scalar factors in the physical Cartesian coordinates. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.BH (spinFrame)
open QG.ScalarModel.BH.IdleLaw (Shape41)
open QG.Canonical.PolygonView
open scoped ENNReal

namespace QG.Scalar.Microscopic.PhysicalPolygonProductMeasure

open PhysicalPolygonRows (Windows domain chartScale)
open PhysicalPolygonRowMeasure (Base scaleDomain)
open PhysicalPolygonMeasureTransport (baseMeasure scaleMomenta withScalar_scaleMomenta map_restricted_withDensity_pullback)
open PhysicalPolygonParameter (geometry)

abbrev CentredParameter := (Mat3 × Shape41) × ℝ
abbrev CentredLegs := PhysicalPolygonCentre.FreeLegs
abbrev LiftedParameter := (Space3 × CentredParameter) × Space3
abbrev LiftedLegs := (Space3 × CentredLegs) × Space3

def centredParameter (p : Base × ℝ) : CentredParameter := ((p.1.1, p.1.2.2.1), p.2)

def centreDomain (U : Set Shape41) : Set CentredParameter :=
  {p | spinFrame p.1.1 ∧ p.1.2 ∈ PhysicalPolygonMirror.pairedPatch U ∧ 0 < p.2}

def centredPrefix (p : CentredParameter) : CentredLegs :=
  fun j => p.2 • rotate p.1.1 (PhysicalPolygonMirror.shape p.1.2 j.castSucc)

open private continuous_rotate from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonFrame
open private spinFrame_measurable from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRows

theorem centreDomain_measurable {U : Set Shape41} (hU : IsOpen U) : MeasurableSet (centreDomain U) :=
  (measurable_fst.fst spinFrame_measurable).inter
    ((measurable_fst.snd (PhysicalPolygonMirror.pairedPatch_open hU).measurableSet).inter
      (measurable_snd measurableSet_Ioi))

theorem centredPrefix_measurable : Measurable centredPrefix := by
  refine Measurable.of_eval fun j => ?_
  have hy : Measurable (fun p : CentredParameter => PhysicalPolygonMirror.shape p.1.2 j.castSucc) :=
    (measurable_pi_apply j.castSucc).comp (PhysicalPolygonMirror.shape_measurable.comp measurable_fst.snd)
  exact measurable_snd.smul (continuous_rotate.measurable.comp (measurable_fst.fst.prodMk hy))

def reorder (p : Base × ℝ) : LiftedParameter := ((p.1.2.1, centredParameter p), p.1.2.2.2)

private theorem swap_first {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) (τ : Measure Z) [SFinite μ] [SFinite ν] [SFinite τ] :
    MeasurePreserving (fun p : X × Y × Z => (p.2.1, p.1, p.2.2))
      (μ.prod (ν.prod τ)) (ν.prod (μ.prod τ)) :=
  (measurePreserving_prodAssoc ν μ τ).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id τ)).comp
      (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μ ν τ)))

private theorem reorder_preserving (μ : Measure Mat3) [SFinite μ] (odd : Bool) :
    MeasurePreserving reorder ((baseMeasure μ odd).prod volume)
      (((volume : Measure Space3).prod ((μ.prod (volume : Measure Shape41)).prod (volume : Measure ℝ))).prod
        (scalarMeasure odd)) := by
  let ν := scalarMeasure odd
  let : SFinite ν := by
    cases odd
    · exact inferInstanceAs (SFinite (Measure.dirac (0 : Space3)))
    · exact inferInstanceAs (SFinite (volume : Measure Space3))
  let p : Measure Space3 := volume
  let y : Measure Shape41 := volume
  let t : Measure ℝ := volume
  have h₁ := measurePreserving_prodAssoc μ (p.prod (y.prod ν)) t
  have h₂ := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc p (y.prod ν) t)
  have h₃ := (MeasurePreserving.id μ).prod ((MeasurePreserving.id p).prod
    (measurePreserving_prodAssoc y ν t))
  have h₄ := (MeasurePreserving.id μ).prod ((MeasurePreserving.id p).prod
    ((MeasurePreserving.id y).prod (Measure.measurePreserving_swap (μ := ν) (ν := t))))
  have h₅ := swap_first μ p (y.prod (t.prod ν))
  have h₆ := (MeasurePreserving.id p).prod ((MeasurePreserving.id μ).prod
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc y t ν)))
  have h₇ := (MeasurePreserving.id p).prod
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μ (y.prod t) ν))
  have h₈ := (MeasurePreserving.id p).prod
    ((MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μ y t)).prod
      (MeasurePreserving.id ν))
  have h₉ := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc p ((μ.prod y).prod t) ν)
  exact h₉.comp (h₈.comp (h₇.comp (h₆.comp (h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))))))

/-- The raw product measure on the geometric parameter domain, with
the normalized orientation density and the original 44th power. -/
def geometricMeasure (μ : Measure Mat3) (odd : Bool) (U : Set Shape41) (density : Shape41 → ℝ) :
    Measure (Base × ℝ) :=
  (((baseMeasure μ odd).prod volume).restrict (geometry U)).withDensity
    (fun p => ENNReal.ofReal (density p.1.2.2.1 * p.2^44))

/-- The single centred change of variables lifts with the exact
unchanged total and scalar measures. -/
theorem geometricMeasure_map {U : Set Shape41} (hU : IsOpen U) {density : Shape41 → ℝ}
    (hd : Measurable density) (μ : Measure Mat3) [SFinite μ] (odd : Bool)
    {G : Set CentredLegs}
    (hcentre : Measure.map centredPrefix
        ((((μ.prod (volume : Measure Shape41)).prod (volume : Measure ℝ)).restrict (centreDomain U)).withDensity
          (fun p => ENNReal.ofReal (density p.1.2 * p.2^44))) = volume.restrict G) :
    Measure.map (PhysicalPolygonCentre.withScalar ∘ scaleMomenta) (geometricMeasure μ odd U density) =
      ((volume : Measure Space3).prod ((volume : Measure CentredLegs).restrict G)).prod (scalarMeasure odd) := by
  let ν := scalarMeasure odd
  let : SFinite ν := by
    cases odd
    · exact inferInstanceAs (SFinite (Measure.dirac (0 : Space3)))
    · exact inferInstanceAs (SFinite (volume : Measure Space3))
  let B : Measure CentredParameter := (μ.prod (volume : Measure Shape41)).prod volume
  let C := centreDomain U
  let P : Measure Space3 := volume
  let D : Set LiftedParameter := (univ ×ˢ C) ×ˢ univ
  let w (p : CentredParameter) := ENNReal.ofReal (density p.1.2 * p.2^44)
  let W (p : LiftedParameter) := w p.1.2
  have hw : Measurable w := ENNReal.measurable_ofReal.comp
    ((hd.comp measurable_fst.snd).mul (measurable_snd.pow_const 44))
  have hW : Measurable W := hw.comp measurable_fst.snd
  have hD : MeasurableSet D := (MeasurableSet.univ.prod (centreDomain_measurable hU)).prod MeasurableSet.univ
  have hres : ((P.prod B).prod ν).restrict D = (P.prod (B.restrict C)).prod ν := by
    unfold D
    rw [← Measure.prod_restrict, Measure.restrict_univ, ← Measure.prod_restrict, Measure.restrict_univ]
  have hreorder : Measure.map reorder (geometricMeasure μ odd U density) =
      (P.prod ((B.restrict C).withDensity w)).prod ν := by
    have h := map_restricted_withDensity_pullback (reorder_preserving μ odd) hD hW
    have hpre : reorder ⁻¹' D = geometry U := by
      ext p
      change (((p.1.2.1, centredParameter p), p.1.2.2.2) ∈ (univ ×ˢ C) ×ˢ univ) ↔
        centredParameter p ∈ C
      simp only [mem_prod, mem_univ, true_and, and_true]
    rw [hpre] at h
    change Measure.map reorder (geometricMeasure μ odd U density) = _ at h
    rw [h, hres, prod_withDensity_right hw]
    have hw' : Measurable (fun z : Space3 × CentredParameter => w z.2) := hw.comp measurable_snd
    exact (prod_withDensity_left (μ := P.prod (B.restrict C)) (ν := ν) hw').symm
  let f (z : LiftedParameter) : LiftedLegs := ((z.1.1, centredPrefix z.1.2), z.2)
  have hcentre' : MeasurePreserving centredPrefix ((B.restrict C).withDensity w) (volume.restrict G) :=
    ⟨centredPrefix_measurable, hcentre⟩
  have hf : MeasurePreserving f ((P.prod ((B.restrict C).withDensity w)).prod ν)
      ((P.prod (volume.restrict G)).prod ν) :=
    ((MeasurePreserving.id P).prod hcentre').prod (MeasurePreserving.id ν)
  have he : (PhysicalPolygonCentre.withScalar : CarrierMomenta → LiftedLegs) ∘ scaleMomenta = f ∘ reorder := by
    funext p
    exact withScalar_scaleMomenta p
  rw [he, ← Measure.map_map hf.measurable (reorder_preserving μ odd).measurable, hreorder, hf.map_eq]

/-- Restrict the centred change of variables to the exact physical
row image, then identify it with the full radial energy law. -/
theorem coordinates_map {s : QG.ScalarModel.BH.IdleLaw.Setting} (hw : Windows s) {U : Set Shape41}
    (hU : IsOpen U) (hp : U ⊆ PhysicalPolygonMirror.positivePatch)
    {oddAt : Shape41 → Bool} (ho : Measurable oddAt) {density : Shape41 → ℝ} (hd : Measurable density)
    (μ : Measure Mat3) [SFinite μ] (odd : Bool)
    (hG : MeasurableSet (centredPrefix '' centreDomain U))
    (hcentre : Measure.map centredPrefix
        ((((μ.prod (volume : Measure Shape41)).prod (volume : Measure ℝ)).restrict (centreDomain U)).withDensity
          (fun p => ENNReal.ofReal (density p.1.2 * p.2^44))) =
        volume.restrict (centredPrefix '' centreDomain U)) :
    Measure.map (coordinates PhysicalPolygonMirror.shape (chartScale s U oddAt))
      (((rows μ odd).restrict (domain s U oddAt odd)).withDensity
        (fun a => ENNReal.ofReal (jacobian PhysicalPolygonMirror.shape (chartScale s U oddAt) density a))) =
    (momenta odd).restrict (coordinates PhysicalPolygonMirror.shape (chartScale s U oddAt) '' domain s U oddAt odd) := by
  let f := coordinates PhysicalPolygonMirror.shape (chartScale s U oddAt)
  let I := f '' domain s U oddAt odd
  let G := centredPrefix '' centreDomain U
  let E : Set LiftedLegs := (univ ×ˢ G) ×ˢ univ
  let D := PhysicalPolygonCentre.withScalar ⁻¹' E
  let ν := scalarMeasure odd
  let : SFinite ν := by
    cases odd
    · exact inferInstanceAs (SFinite (Measure.dirac (0 : Space3)))
    · exact inferInstanceAs (SFinite (volume : Measure Space3))
  have hE : MeasurableSet E := (MeasurableSet.univ.prod hG).prod MeasurableSet.univ
  have hI : MeasurableSet I := PhysicalPolygonRows.image_measurable hw hU hp ho odd
  have hDprec : I ⊆ D := by
    rintro _ ⟨a, ha, rfl⟩
    let q := (PhysicalPolygonRowMeasure.base a, chartScale s U oddAt a)
    have hm := PhysicalPolygonRows.margins hw hp ha
    have hq : centredParameter q ∈ centreDomain U :=
      ⟨ha.1, ha.2.2.2.1, by
        change 0 < chartScale s U oddAt a
        rw [PhysicalPolygonRows.chartScale_eq ha]
        exact (PhysicalPolygonScale.scale_spec hm).1⟩
    change PhysicalPolygonCentre.withScalar (scaleMomenta q) ∈ E
    rw [withScalar_scaleMomenta q]
    exact ⟨⟨mem_univ _, ⟨centredParameter q, hq, rfl⟩⟩, mem_univ _⟩
  have hgeo := geometricMeasure_map hU hd μ odd hcentre
  have hgeo' : Measure.map scaleMomenta (geometricMeasure μ odd U density) = (momenta odd).restrict D := by
    apply MeasurableEquiv.map_measurableEquiv_injective PhysicalPolygonCentre.withScalar
    rw [Measure.map_map PhysicalPolygonCentre.withScalar.measurable
      PhysicalPolygonMeasureTransport.scaleMomenta_measurable, hgeo,
      ((PhysicalPolygonCentre.withScalar_preserving odd).restrict_preimage hE).map_eq]
    change ((volume : Measure Space3).prod (volume.restrict G)).prod ν =
      ((((volume : Measure Space3).prod (volume : Measure CentredLegs)).prod ν).restrict E)
    unfold E
    rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_univ]
  have hs : (geometricMeasure μ odd U density).restrict (scaleMomenta ⁻¹' I) =
      ((((baseMeasure μ odd).prod volume).restrict (scaleDomain s U oddAt odd)).withDensity
        (fun p => ENNReal.ofReal (density p.1.2.2.1 * p.2^44))) := by
    unfold geometricMeasure
    have hm := PhysicalPolygonMeasureTransport.scaleMomenta_measurable hI
    rw [restrict_withDensity hm, Measure.restrict_restrict hm,
      inter_comm, ← PhysicalPolygonParameter.scaleDomain_eq hw hp oddAt odd]
  rw [← PhysicalPolygonMeasureTransport.map_scaleMomenta_eq_map_coordinates hw hU hp ho hd μ odd,
    ← hs, ← Measure.restrict_map PhysicalPolygonMeasureTransport.scaleMomenta_measurable hI,
    hgeo', Measure.restrict_restrict_of_subset hDprec]

end QG.Scalar.Microscopic.PhysicalPolygonProductMeasure
