import QG.Scalar.Scattering.Transport.FieldPolygonRadial
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbedding

/-! Measure class of the physical polygon chart at fixed spectator count.
The optional even scalar uses its actual zero-momentum atom. -/

noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

set_option synthInstance.maxSize 4096
namespace QG.Scalar.Scattering
open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Canonical.PolygonView
open QG.Scalar.Microscopic.PhysicalPolygonEmbedding QG.Scalar.Microscopic.PhysicalPolygonRead
open private splitCoordinates insert_splitCoordinates
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonReconstruction
open private laboratoryWeight_aemeasurable split_chart_insert
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbedding

variable {n : ℕ} {s : ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}
    (A : Canonical.PolygonView.Chart s μ shape)

def fieldPolygonMeasure (μ : Measure Mat3) (odd : Bool) (n : ℕ) :
    Measure (FieldPolygonBase n) :=
  μ.prod (volume.prod (volume.prod ((scalarMeasure odd).prod volume)))

instance fieldPolygonMeasure_sigmaFinite [SigmaFinite μ] (odd : Bool) (n : ℕ) :
    SigmaFinite (fieldPolygonMeasure μ odd n) := by
  cases odd <;> simp only [fieldPolygonMeasure, scalarMeasure, Bool.false_eq_true, ite_true,
    ite_false] <;> infer_instance

def fieldPolygonPack (z : FieldPolygonBase n × ℝ) : Row × Shell n :=
  (fieldPolygonRow z.1 z.2,z.1.2.2.2.2)

theorem fieldPolygonDomain_measurable (odd : Bool) (n : ℕ) :
    MeasurableSet (fieldPolygonDomain (n := n) A odd) :=
  (A.measurableDomain odd).preimage (show Measurable
    (fun z : FieldPolygonBase n × ℝ => fieldPolygonRow z.1 z.2) by
      unfold fieldPolygonRow
      fun_prop)

theorem fieldPolygonMap_measurable (c : Constants) (odd : Bool) (n : ℕ) :
    Measurable (fieldPolygonMap (n := n) A c odd) := by
  have ha : Measurable A.momenta := (A.measurable odd).2.2
  have hp : Measurable (fieldPolygonPack (n := n)) := by
    unfold fieldPolygonPack fieldPolygonRow
    fun_prop
  exact (ordered_sampling c odd n univ).measurable.comp
    ((ha.comp hp.fst).prodMk hp.snd)

variable [SigmaFinite μ]

theorem fieldPolygonPack_preserving (odd : Bool) (n : ℕ) :
    MeasurePreserving (fieldPolygonPack (n := n))
      (((fieldPolygonMeasure μ odd n).prod volume).restrict (fieldPolygonDomain A odd))
      (rowProduct A odd n) := by
  let ξ := scalarMeasure odd
  let : SigmaFinite ξ := by
    cases odd
    · exact inferInstanceAs (SigmaFinite (Measure.dirac (0 : Space3)))
    · exact inferInstanceAs (SigmaFinite (volume : Measure Space3))
  let : SFinite (rows μ odd) := by
    unfold rows
    have : SFinite (scalarMeasure odd) := inferInstanceAs (SFinite ξ)
    infer_instance
  let P := (volume : Measure Space3)
  let Y := (volume : Measure Shape41)
  let E := (volume : Measure ℝ)
  let K := (volume : Measure (Shell n))
  let Z := Y.prod (ξ.prod K)
  have h₁ := measurePreserving_prodAssoc μ (P.prod Z) E
  have h₂ := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc P Z E)
  have h₃ := (MeasurePreserving.id μ).prod ((MeasurePreserving.id P).prod
    (Measure.measurePreserving_swap (μ := Z) (ν := E)))
  have h₄ := (measurePreserving_prodAssoc Y ξ K).symm MeasurableEquiv.prodAssoc
  have h₅ := ((measurePreserving_prodAssoc E (Y.prod ξ) K).symm MeasurableEquiv.prodAssoc).comp
    ((MeasurePreserving.id E).prod h₄)
  have h₆ := ((measurePreserving_prodAssoc P (E.prod (Y.prod ξ)) K).symm
    MeasurableEquiv.prodAssoc).comp ((MeasurePreserving.id P).prod h₅)
  have h₇ := ((measurePreserving_prodAssoc μ (P.prod (E.prod (Y.prod ξ))) K).symm
    MeasurableEquiv.prodAssoc).comp ((MeasurePreserving.id μ).prod h₆)
  have h : MeasurePreserving (fieldPolygonPack (n := n))
      ((fieldPolygonMeasure μ odd n).prod volume) ((rows μ odd).prod K) :=
    h₇.comp (h₃.comp (h₂.comp h₁))
  have hD := h.restrict_preimage ((A.measurableDomain odd).prod MeasurableSet.univ)
  rw [← Measure.restrict_prod_eq_prod_univ] at hD
  have hd : (fieldPolygonPack (n := n)) ⁻¹' (A.domain odd ×ˢ univ) = fieldPolygonDomain A odd := by
    ext z
    simp [fieldPolygonPack,fieldPolygonDomain]
  rwa [hd] at hD

/-- The inserted Cartesian coordinates cover exactly the ordered
image in measure class. No normalization can depend on the date. -/
theorem fieldPolygonMap_class (c : Constants) (odd : Bool) (n : ℕ)
    (hJ : AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd))) :
    let ν := (((fieldPolygonMeasure μ odd n).prod volume).restrict
      (fieldPolygonDomain A odd)).map (fieldPolygonMap A c odd)
    let target := volume.restrict (orderedImage A c odd n)
    ν ≪ target ∧ target ≪ ν := by
  intro ν target
  let R := rowProduct A odd n
  let w (z : Row × Shell n) := laboratoryWeight A c odd z.1
  let G (z : Row × Shell n) := insertMomenta c odd (A.momenta z.1) z.2
  have hG : Measurable G := (ordered_sampling c odd n univ).measurable.comp
    (((show Measurable A.momenta from (A.measurable odd).2.2).comp measurable_fst).prodMk
      measurable_snd)
  have hν : ν = R.map G := by
    have h := fieldPolygonPack_preserving A odd n
    change Measure.map (G ∘ fieldPolygonPack) _ = _
    rw [← Measure.map_map hG h.measurable, h.map_eq]
  have hTarget : target = (R.withDensity w).map G := by
    have hp := orderedRow_preserving A c odd n hJ
    have hp_map : Measure.map (orderedRow A c odd n) target = R.withDensity w := hp.map_eq
    rw [← hp_map, Measure.map_map hG hp.measurable]
    have hi : G ∘ orderedRow A c odd n =ᵐ[target] id := by
      filter_upwards [ae_restrict_mem (orderedImage_measurable A c odd n)] with q hq
      have hr := A.rightInverse odd hq
      change insertMomenta c odd (A.momenta (A.read odd (splitCoordinates c odd n q).1))
        (splitCoordinates c odd n q).2 = q
      change A.momenta (A.read odd (splitCoordinates c odd n q).1) =
        (splitCoordinates c odd n q).1 at hr
      rw [hr, insert_splitCoordinates]
    rw [Measure.map_congr hi, Measure.map_id]
  have hw : ∀ᵐ z ∂ R, w z ≠ 0 := by
    have hm : ∀ᵐ a ∂(rows μ odd).restrict (A.domain odd), a ∈ A.domain odd :=
      ae_restrict_mem (A.measurableDomain odd)
    have ha : ∀ᵐ z ∂ R, z.1 ∈ A.domain odd := Measure.quasiMeasurePreserving_fst.ae hm
    filter_upwards [ha] with z hz
    have hpos : 0 < (w z).toReal := by
      rw [show w z = laboratoryWeight A c odd z.1 from rfl, laboratoryWeight_toReal A c odd hz]
      exact div_pos (jacobian_pos A hz)
        (pow_pos (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)) _)
    exact fun he => by simp [he] at hpos
  rw [hν,hTarget]
  exact ⟨(withDensity_absolutelyContinuous'
    (laboratoryWeight_aemeasurable A c odd n hJ) hw).map hG,
    (withDensity_absolutelyContinuous R w).map hG⟩

omit [SigmaFinite μ] in
theorem fieldPolygonMap_mem (c : Constants) (odd : Bool) {z : FieldPolygonBase n × ℝ}
    (hz : z ∈ fieldPolygonDomain A odd) :
    fieldPolygonMap A c odd z ∈ orderedImage A c odd n := by
  change (splitCoordinates c odd n (insertMomenta c odd (A.momenta (fieldPolygonRow z.1 z.2))
    z.1.2.2.2.2)).1 ∈ A.momenta '' A.domain odd
  rw [split_chart_insert A c odd n hz]
  exact ⟨_, hz,rfl⟩

end QG.Scalar.Scattering
