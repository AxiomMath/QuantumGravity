import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleRestInclusion
import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleRestComparison

/-! Physical rotations, reversal and scalar parity of the two triple cut inclusions. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson QG.Scalar.Binding
open RowSign (weight)

open private parityScalar hasBodyParity from QG.Scalar.Scattering.AnnularFrames.CellAnnularBodyParity
open private tripleBoseAE_eq from QG.Scalar.Scattering.AnnularFrames.CellAnnularBodyBoseNormalization
open private tripleSpinRotate_smul from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleScreenLp
open private occupationRestMeasure_neg from QG.Scalar.Scattering.AnnularFrames.CellAnnularOccupationRestMate
open private spinScreened_conj_neg from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleSpinChart
open private tripleMatrixRotation_inv from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleSpin
open private extendTripleCut_mem from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleRestInclusion

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev BodyPoint (b : Bool) := VacancySO3 × sortedTriplePieceLengths b
private abbrev Labels := Equiv.Perm (Fin 3)
local instance : MeasurableSpace Labels := ⊤
private abbrev BodyLabels (b : Bool) := BodyPoint b × Labels
private abbrev bodyLabelsMeasure (b : Bool) := (tripleCoefficientMeasure b).prod tripleLabelMeasure

local instance (b : Bool) : IsFiniteMeasure (tripleCoefficientMeasure b) := by
  unfold tripleCoefficientMeasure
  infer_instance

private def physicalTriplePoint (b : Bool) : BodyLabels b ≃ᵐ tripleLabelledPiece b :=
  ((sortedTriplePieceChart b).symm.prodCongr (MeasurableEquiv.refl _)).trans (sortedTripleLabelChart b)

private theorem physicalTriplePoint_preserving (b : Bool) :
    MeasurePreserving (physicalTriplePoint b) (bodyLabelsMeasure b) (triplePhysicalMeasure b) :=
  (sortedTripleLabelChart_measurePreserving b).comp
    (((sortedTriplePieceChart_measurePreserving b).symm (sortedTriplePieceChart b)).prod (MeasurePreserving.id _))

private def restTriplePoint (b : Bool) (z : BodyLabels b) : Shell 3 := (physicalTriplePoint b z).val

private theorem restTriplePoint_preserving (b : Bool) :
    MeasurePreserving (restTriplePoint b) (bodyLabelsMeasure b)
      ((occupationRestMeasure 1).restrict (tripleLabelledPiece b)) := by
  let e := MeasurableEmbedding.subtype_coe (measurableSet_tripleLabelledPiece b)
  exact (⟨e.measurable, (e.map_comap (occupationRestMeasure 1)).trans (by rw [Subtype.range_coe])⟩ :
    MeasurePreserving (Subtype.val : tripleLabelledPiece b → Shell 3) _ _).comp
      (physicalTriplePoint_preserving b)

private theorem restTriplePoint_ae_iff (b : Bool) {P : Shell 3 → Prop} :
    (∀ᵐ q ∂(occupationRestMeasure 1).restrict (tripleLabelledPiece b), P q) ↔
      ∀ᵐ z ∂bodyLabelsMeasure b, P (restTriplePoint b z) := by
  rw [ae_restrict_iff_subtype (measurableSet_tripleLabelledPiece b)]
  change (∀ᵐ q ∂triplePhysicalMeasure b, P q.val) ↔ _
  rw [← (physicalTriplePoint_preserving b).map_eq]
  exact (physicalTriplePoint b).measurableEmbedding.ae_map_iff

private theorem ae_restTriplePoint (b : Bool) {P : Shell 3 → Prop}
    (h : ∀ᵐ q ∂occupationRestMeasure 1, P q) :
    ∀ᵐ z ∂bodyLabelsMeasure b, P (restTriplePoint b z) :=
  (restTriplePoint_ae_iff b).mp (ae_restrict_of_ae h)

private theorem ae_bodyLabels (b : Bool) {P : BodyPoint b → Prop}
    (h : ∀ᵐ z ∂tripleCoefficientMeasure b, P z) :
    ∀ᵐ z ∂bodyLabelsMeasure b, P z.1 := by
  exact Measure.quasiMeasurePreserving_fst.ae h

private def bodyTripleInclusion (b : Bool) : TripleBodyScreenLp b →ₗᵢ[ℂ] UnitRestOccupation 1 :=
  (tripleCutInclusion b).comp (tripleBodyPhysicalEquiv b).toLinearIsometry

private abbrev boseFactor : ℂ := (Real.sqrt 6 : ℂ)⁻¹

private theorem ae_bodyTripleInclusion (b : Bool) (f : TripleBodyScreenLp b) :
    ∀ᵐ z ∂bodyLabelsMeasure b, (bodyTripleInclusion b f).val (restTriplePoint b z) =
      boseFactor • tripleSpinRelabel z.2 (tripleSpinRotate z.1.1 (f.val z.1)) := by
  let e := sortedTriplePieceChart b
  let he := ((sortedTriplePieceChart_measurePreserving b).symm e).prod (MeasurePreserving.id tripleLabelMeasure)
  have hb := he.quasiMeasurePreserving.ae (ae_triplePhysicalBodyEquiv b (tripleBoseBodyEquiv b f))
  have hnorm := ae_tripleBoseBodyNormalization b f
  rw [tripleBoseAE_eq] at hnorm
  have hn := ae_bodyLabels b hnorm
  filter_upwards [ae_restTriplePoint b (ae_tripleCutInclusion b (tripleBodyPhysicalEquiv b f)),
    hb, hn] with z hext hb hn
  change (bodyTripleInclusion b f).val _ = _ at hext
  rw [hext, show restTriplePoint b z = (physicalTriplePoint b z).val from rfl, extendTripleCut_mem]
  change _ = tripleSpinRelabel z.2 (tripleSpinRotate (e (e.symm z.1)).1
    ((tripleBoseBodyEquiv b f).val (e (e.symm z.1)))) at hb
  rw [e.apply_symm_apply] at hb
  change (tripleBodyPhysicalEquiv b f).val (physicalTriplePoint b z) = _ at hb
  rw [hb, show (tripleBoseBodyEquiv b f).val z.1 = boseFactor • f.val z.1 from hn,
    tripleSpinRotate_smul, map_smul]

private theorem ae_bodyTripleInclusion_zero (b : Bool) (f : TripleBodyScreenLp b) :
    ∀ᵐ q ∂occupationRestMeasure 1, q ∉ tripleLabelledPiece b → (bodyTripleInclusion b f).val q = 0 :=
  ae_tripleCutInclusion_zero b _

private theorem bodyLeft_preserving (b : Bool) (g : VacancySO3) :
    MeasurePreserving (fun z : BodyLabels b => ((g * z.1.1, z.1.2), z.2))
      (bodyLabelsMeasure b) (bodyLabelsMeasure b) := by
  let h := (measurePreserving_mul_left vacancySO3Haar g).prod
    (MeasurePreserving.id (sortedTriplePieceLengthMeasure b))
  exact h.prod (MeasurePreserving.id tripleLabelMeasure)

private theorem bodyRight_preserving (b : Bool) :
    MeasurePreserving (fun z : BodyLabels b => ((z.1.1 * vacancyFrameHalfTurn, z.1.2), z.2))
      (bodyLabelsMeasure b) (bodyLabelsMeasure b) :=
  ((regularHaar_right vacancyFrameHalfTurn).prod
    (MeasurePreserving.id (sortedTriplePieceLengthMeasure b))).prod
      (MeasurePreserving.id tripleLabelMeasure)

private theorem restTriplePoint_rotate (b : Bool) (g : VacancySO3) (z : BodyLabels b) :
    restTriplePoint b ((g * z.1.1,z.1.2),z.2) = (tripleMatrixRotation g).val ∘ restTriplePoint b z := by
  change ((sortedTriplePieceChart b).symm (g*z.1.1,z.1.2)).val ∘ z.2 =
    (tripleMatrixRotation g).val ∘ (((sortedTriplePieceChart b).symm z.1).val ∘ z.2)
  exact congrArg (fun p : Shell 3 => p ∘ z.2) (tripleChartMomentum_rotate b g z.1.1 z.1.2)

private theorem restTriplePoint_reverse (b : Bool) (z : BodyLabels b) :
    restTriplePoint b ((z.1.1 * vacancyFrameHalfTurn,z.1.2),z.2) = -restTriplePoint b z := by
  change ((sortedTriplePieceChart b).symm (z.1.1 * vacancyFrameHalfTurn,z.1.2)).val ∘ z.2 =
    -(((sortedTriplePieceChart b).symm z.1).val ∘ z.2)
  rw [sortedTriplePieceChart_symm_reverse]
  rfl

private theorem mem_labelled_rotate (b : Bool) (g : VacancySO3) (q : Shell 3) :
    (tripleMatrixRotation g).val ∘ q ∈ tripleLabelledPiece b ↔ q ∈ tripleLabelledPiece b := by
  have h (g : VacancySO3) : ∀ {q : Shell 3}, q ∈ tripleLabelledPiece b →
      (tripleMatrixRotation g).val ∘ q ∈ tripleLabelledPiece b := by
    intro q hq
    obtain ⟨σ, p, hp, rfl⟩ := mem_iUnion.mp hq
    exact mem_iUnion.mpr ⟨σ, (tripleMatrixRotation g).val ∘ p,
      (sortedTriplePiece_rotate b (tripleMatrixRotation g) p).mpr hp, rfl⟩
  refine ⟨fun hq => ?_, h g⟩
  have hb := h g⁻¹ hq
  rw [tripleMatrixRotation_inv] at hb
  have he : (tripleMatrixRotation g).val.symm ∘ ((tripleMatrixRotation g).val ∘ q) = q :=
    funext fun i => (tripleMatrixRotation g).val.symm_apply_apply (q i)
  rwa [he] at hb

private theorem mem_labelled_reverse (b : Bool) (q : Shell 3) :
    -q ∈ tripleLabelledPiece b ↔ q ∈ tripleLabelledPiece b := by
  have h : ∀ {q : Shell 3}, q ∈ tripleLabelledPiece b → -q ∈ tripleLabelledPiece b := by
    intro q hq
    obtain ⟨σ, p, hp, rfl⟩ := mem_iUnion.mp hq
    exact mem_iUnion.mpr ⟨σ, -p, (sortedTriplePiece_reverse b p).mpr hp, rfl⟩
  refine ⟨fun hq => ?_, h⟩
  simpa only [neg_neg] using h hq

private theorem full_ae_from_labelled (b : Bool) {P : Shell 3 → Prop}
    (h : ∀ᵐ z ∂bodyLabelsMeasure b, P (restTriplePoint b z))
    (hzero : ∀ᵐ q ∂occupationRestMeasure 1, q ∉ tripleLabelledPiece b → P q) :
    ∀ᵐ q ∂occupationRestMeasure 1, P q := by
  have hP := (ae_restrict_iff' (measurableSet_tripleLabelledPiece b)).mp ((restTriplePoint_ae_iff b).mpr h)
  filter_upwards [hP, hzero] with q hp hz
  exact if hq : q ∈ tripleLabelledPiece b then hp hq else hz hq

private theorem bodyTripleInclusion_rotation (b : Bool) (g : VacancySO3) (f : TripleBodyScreenLp b) :
    bodyTripleInclusion b (tripleBodyRotation b g f) = restOccupationRotation 1 g (bodyTripleInclusion b f) := by
  let S := (tripleMatrixRotation g⁻¹).val
  let G := bodyTripleInclusion b f
  have h := occupationRestMeasure_orthogonal S 1
  apply Subtype.ext
  apply Lp.ext
  apply full_ae_from_labelled b
  · filter_upwards [ae_bodyTripleInclusion b (tripleBodyRotation b g f),
      (bodyLeft_preserving b g⁻¹).quasiMeasurePreserving.ae (ae_bodyTripleInclusion b f),
      ae_bodyLabels b (ae_tripleBodyRotation b g f),
      ae_restTriplePoint b (ae_restOccupationRotation 1 g G),
      (bodyLeft_preserving b g⁻¹).quasiMeasurePreserving.ae (ae_bodyLabels b f.prop)]
      with z hl hr hf hrot hs
    let d := (g⁻¹ * z.1.1, z.1.2)
    have hp : S ∘ restTriplePoint b z = restTriplePoint b (d,z.2) :=
      (restTriplePoint_rotate b g⁻¹ z).symm
    change (tripleBodyRotation b g f).val z.1 = f.val d at hf
    change G.val (restTriplePoint b (d,z.2)) = _ at hr
    rw [hl, hf, hrot, hp, hr]
    change boseFactor • tripleSpinRelabel z.2 (tripleSpinRotate z.1.1 (f.val d)) =
      tripleSpinRotate g (boseFactor • tripleSpinRelabel z.2 (tripleSpinRotate d.1 (f.val d)))
    rw [tripleSpinRotate_smul, tripleSpinRotate_relabel, tripleSpinRotate_mul _ _
      (tripleBodyMomentum_nonzero b z.1.2) hs]
    simp only [d, ← mul_assoc, mul_inv_cancel, one_mul]
  · filter_upwards [ae_bodyTripleInclusion_zero b (tripleBodyRotation b g f),
      h.quasiMeasurePreserving.ae (ae_bodyTripleInclusion_zero b f), ae_restOccupationRotation 1 g G]
      with q hl hr hrot hq
    have hz : G.val (S ∘ q) = 0 := hr (fun hmem => hq ((mem_labelled_rotate b g⁻¹ q).mp hmem))
    rw [hl hq, hrot, hz]
    apply WithLp.ofLp_injective 2
    funext i
    simp [BindingSourceRotation.spinMix]

private theorem bodyTripleInclusion_mate (b : Bool) (f : TripleBodyScreenLp b) :
    bodyTripleInclusion b (tripleBodyMate b f) = restOccupationMate 1 (bodyTripleInclusion b f) := by
  let G := bodyTripleInclusion b f
  let k := vacancyFrameHalfTurn
  let C (v : FixedTotalSpin 1) : FixedTotalSpin 1 := WithLp.toLp 2 fun i => conj (v.ofLp i)
  have hreal : conj boseFactor = boseFactor := by simp
  apply Subtype.ext
  apply Lp.ext
  apply full_ae_from_labelled b
  · filter_upwards [ae_bodyTripleInclusion b (tripleBodyMate b f),
      (bodyRight_preserving b).quasiMeasurePreserving.ae (ae_bodyTripleInclusion b f),
      ae_bodyLabels b (ae_tripleBodyMate b f),
      ae_restTriplePoint b (ae_restOccupationMate 1 G),
      (bodyRight_preserving b).quasiMeasurePreserving.ae (ae_bodyLabels b f.prop)]
      with z hl hr hf hm hs
    let d := (z.1.1 * k,z.1.2)
    have hp : -restTriplePoint b z = restTriplePoint b (d,z.2) := (restTriplePoint_reverse b z).symm
    change G.val (restTriplePoint b (d,z.2)) = _ at hr
    rw [hl, hf, hm, hp, hr]
    change boseFactor • tripleSpinRelabel z.2
      (tripleSpinRotate z.1.1 (tripleSpinRotate k (C (f.val d)))) =
      C (boseFactor • tripleSpinRelabel z.2 (tripleSpinRotate d.1 (f.val d)))
    have hs' : SpinScreened (-tripleBodyMomentum b z.1.2) (C (f.val d)).ofLp := spinScreened_conj_neg hs
    rw [tripleSpinRotate_mul _ _ (fun i => neg_ne_zero.mpr (tripleBodyMomentum_nonzero b z.1.2 i)) hs']
    apply WithLp.ofLp_injective 2
    funext i
    change boseFactor * (tripleSpinRelabel z.2 (tripleSpinRotate d.1 (C (f.val d)))).ofLp i =
      conj (boseFactor * (tripleSpinRelabel z.2 (tripleSpinRotate d.1 (f.val d))).ofLp i)
    rw [map_mul, hreal, tripleSpinRelabel_apply, tripleSpinRelabel_apply, tripleSpinRotate_conj]
  · filter_upwards [ae_bodyTripleInclusion_zero b (tripleBodyMate b f),
      (occupationRestMeasure_neg 1).quasiMeasurePreserving.ae (ae_bodyTripleInclusion_zero b f),
      ae_restOccupationMate 1 G] with q hl hr hm hq
    have hz : G.val (-q) = 0 := hr (fun hmem => hq ((mem_labelled_reverse b q).mp hmem))
    rw [hl hq, hm, hz]
    apply WithLp.ofLp_injective 2
    funext i
    simp

private theorem bodyTripleInclusion_parity (b odd : Bool) (f : tripleBodyParity b odd) :
    occupationScalarSign 1 (bodyTripleInclusion b f.val) =
      parityScalar odd • bodyTripleInclusion b f.val := by
  let G := bodyTripleInclusion b f.val
  have hf : hasBodyParity b odd f.val := f.prop
  apply Subtype.ext
  apply Lp.ext
  apply full_ae_from_labelled b
  · filter_upwards [ae_bodyTripleInclusion b f.val, ae_bodyLabels b hf,
      ae_restTriplePoint b (ae_occupationScalarSign 1 G),
      ae_restTriplePoint b (Lp.coeFn_smul (parityScalar odd) G.val)]
      with z hG hf hs hm
    have h : (WithLp.toLp 2 (fun i => weight i * (f.val.val z.1).ofLp i) : FixedTotalSpin 1) =
        parityScalar odd • f.val.val z.1 :=
      WithLp.ofLp_injective 2 (funext hf)
    change (occupationScalarSign 1 G).val (restTriplePoint b z) =
      (parityScalar odd • G.val) (restTriplePoint b z)
    rw [hm, Pi.smul_apply]
    apply WithLp.ofLp_injective 2
    funext i
    rw [hs i, hG]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, tripleSpinRelabel_apply]
    rw [mul_left_comm (weight i) boseFactor, ← tripleSpinRelabel_weight z.2.symm i,
      tripleSpinRotate_parity, h, tripleSpinRotate_smul]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · filter_upwards [ae_bodyTripleInclusion_zero b f.val, ae_occupationScalarSign 1 G,
      Lp.coeFn_smul (parityScalar odd) G.val] with q hG hs hm hq
    change (occupationScalarSign 1 G).val q = (parityScalar odd • G.val) q
    rw [hm, Pi.smul_apply]
    apply WithLp.ofLp_injective 2
    funext i
    rw [hs i, hG hq, smul_zero]
    simp

end QG.Scalar.Scattering.AnnularFrame
