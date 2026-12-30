import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbedding

/-! Product-measure tests for the restricted physical polygon rows. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set

namespace QG.Scalar.Scattering

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.PolygonView
open QG.Scalar.Microscopic.PhysicalPolygonEmbedding (rowProduct)

set_option autoImplicit false

variable {s : QG.ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}

private theorem fieldPolygon_scalar_sfinite (odd : Bool) : SFinite (scalarMeasure odd) := by
  cases odd <;> unfold scalarMeasure <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    infer_instance

private theorem fieldPolygon_rows_slices {odd : Bool} {p : Row → Prop}
    (hp : ∀ᵐ a ∂rows μ odd, p a) :
    ∀ᵐ g ∂μ, ∀ᵐ P : Space3 ∂volume, ∀ᵐ ζ : ℝ ∂volume, ∀ᵐ y : Shape41 ∂volume,
      ∀ᵐ ξ ∂scalarMeasure odd, p (g,P,ζ,y,ξ) := by
  let := fieldPolygon_scalar_sfinite odd
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with g hg
  filter_upwards [Measure.ae_ae_of_ae_prod hg] with P hP
  filter_upwards [Measure.ae_ae_of_ae_prod hP] with ζ hζ
  exact Measure.ae_ae_of_ae_prod hζ

private theorem fieldPolygon_rows_of_slices {odd : Bool} {p : Row → Prop}
    (hm : MeasurableSet {a | p a})
    (hp :
      ∀ᵐ g ∂μ, ∀ᵐ P : Space3 ∂volume, ∀ᵐ ζ : ℝ ∂volume, ∀ᵐ y : Shape41 ∂volume,
        ∀ᵐ ξ ∂scalarMeasure odd, p (g,P,ζ,y,ξ)) :
    ∀ᵐ a ∂rows μ odd, p a := by
  let := fieldPolygon_scalar_sfinite odd
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  filter_upwards [hp] with g hg
  have hmg := measurable_prodMk_left hm (x := g)
  apply (Measure.ae_prod_iff_ae_ae hmg).mpr
  filter_upwards [hg] with P hP
  have hmP := measurable_prodMk_left hmg (x := P)
  apply (Measure.ae_prod_iff_ae_ae hmP).mpr
  filter_upwards [hP] with ζ hζ
  exact (Measure.ae_prod_iff_ae_ae (measurable_prodMk_left hmP (x := ζ))).mpr hζ

/-- Iterated equality on the chart domain implies equality on the joint row
measure when both sides have measurable representatives on that measure. -/
theorem fieldPolygon_eq_slices (A : Chart s μ shape) [SigmaFinite μ] (odd : Bool) (n : ℕ)
    {w v : Row × Shell n → ℂ}
    (hw : AEMeasurable w (rowProduct A odd n)) (hv : AEMeasurable v (rowProduct A odd n))
    (h : ∀ᵐ g ∂μ, ∀ᵐ P : Space3 ∂volume, ∀ᵐ ζ : ℝ ∂volume, ∀ᵐ y : Shape41 ∂volume,
      ∀ᵐ ξ ∂scalarMeasure odd, (g,P,ζ,y,ξ) ∈ A.domain odd →
        ∀ᵐ k : Shell n ∂volume, w ((g,P,ζ,y,ξ),k) = v ((g,P,ζ,y,ξ),k)) :
    w =ᵐ[rowProduct A odd n] v := by
  let w' := hw.mk w
  let v' := hv.mk v
  let ν := (volume : Measure (Shell n))
  have hW : w =ᵐ[rowProduct A odd n] w' := hw.ae_eq_mk
  have hV : v =ᵐ[rowProduct A odd n] v' := hv.ae_eq_mk
  have hVersions : ∀ᵐ a ∂(rows μ odd).restrict (A.domain odd),
      ∀ᵐ k ∂ν, w (a,k) = w' (a,k) ∧ v (a,k) = v' (a,k) := by
    filter_upwards [Measure.ae_ae_eq_curry_of_prod hW, Measure.ae_ae_eq_curry_of_prod hV]
      with a ha hb
    exact ha.and hb
  have hVersions' := fieldPolygon_rows_slices ((ae_restrict_iff' (A.measurableDomain odd)).mp hVersions)
  have hEq : MeasurableSet {z | w' z = v' z} := measurableSet_eq_fun hw.measurable_mk hv.measurable_mk
  have hNull : MeasurableSet {a : Row | ∀ᵐ k ∂ν, w' (a,k) = v' (a,k)} := by
    change MeasurableSet {a : Row | ν (Prod.mk a ⁻¹' {z | w' z = v' z}ᶜ) = 0}
    exact measurableSet_eq_fun (measurable_measure_prodMk_left hEq.compl) measurable_const
  have hDom : MeasurableSet {a : Row | a ∈ A.domain odd → ∀ᵐ k ∂ν, w' (a,k) = v' (a,k)} := by
    have hSet : {a : Row | a ∈ A.domain odd → ∀ᵐ k ∂ν, w' (a,k) = v' (a,k)} =
        (A.domain odd)ᶜ ∪ {a : Row | ∀ᵐ k ∂ν, w' (a,k) = v' (a,k)} := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, imp_iff_not_or]
    rw [hSet]
    exact (A.measurableDomain odd).compl.union hNull
  have hRows : ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd → ∀ᵐ k ∂ν, w' (a,k) = v' (a,k) := by
    apply fieldPolygon_rows_of_slices hDom
    filter_upwards [h, hVersions'] with g hg h'g
    filter_upwards [hg, h'g] with P hP h'P
    filter_upwards [hP, h'P] with ζ hζ h'ζ
    filter_upwards [hζ, h'ζ] with y hy h'y
    filter_upwards [hy, h'y] with ξ hξ h'ξ
    intro ha
    filter_upwards [hξ ha, h'ξ ha] with k hk h'k
    exact h'k.1.symm.trans (hk.trans h'k.2)
  have hEq' : w' =ᵐ[rowProduct A odd n] v' :=
    (Measure.ae_prod_iff_ae_ae hEq).mpr ((ae_restrict_iff' (A.measurableDomain odd)).mpr hRows)
  exact hW.trans (hEq'.trans hV.symm)

/-- The energy and shape coordinates of the restricted polygon rows
have a joint law dominated by the product of their Cartesian volumes. -/
theorem fieldPolygon_shape_qmp (A : Chart s μ shape) [SigmaFinite μ] (odd : Bool) (n : ℕ) :
    Measure.QuasiMeasurePreserving (fun z : Row × Shell n => (z.1.energy,z.1.shape))
      (rowProduct A odd n) ((volume : Measure ℝ).prod (volume : Measure Shape41)) := by
  let ν := scalarMeasure odd
  let : SFinite ν := fieldPolygon_scalar_sfinite odd
  let E := (volume : Measure ℝ)
  let Y := (volume : Measure Shape41)
  let P := (volume : Measure Space3)
  have hRow : QuasiMeasurePreserving (Prod.fst : Row × Shell n → Row)
      (rowProduct A odd n) (rows μ odd) :=
    Measure.quasiMeasurePreserving_fst.mono_right (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hEnergyBase : QuasiMeasurePreserving
      (Prod.snd : Space3 × ℝ × Shape41 × Space3 → ℝ × Shape41 × Space3)
      (P.prod (E.prod (Y.prod ν))) (E.prod (Y.prod ν)) :=
    Measure.quasiMeasurePreserving_snd
  have hEnergyShape := MeasureTheory.QuasiMeasurePreserving.prodMap
    (MeasurePreserving.id E).quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (μ := Y) (ν := ν))
  exact hEnergyShape.comp (hEnergyBase.comp (Measure.quasiMeasurePreserving_snd.comp hRow))

/-- Projecting onto frame, carrier momentum and spectator shell preserves
absolute continuity with respect to their unweighted product law. -/
theorem fieldPolygon_residual_qmp (A : Chart s μ shape) [SigmaFinite μ] (odd : Bool) (n : ℕ) :
    Measure.QuasiMeasurePreserving (fun z : Row × Shell n => ((z.1.frame,z.1.momentum),z.2))
      (rowProduct A odd n)
      ((μ.prod (volume : Measure Space3)).prod (volume : Measure (Shell n))) := by
  let ν := scalarMeasure odd
  let : SFinite ν := fieldPolygon_scalar_sfinite odd
  let P := (volume : Measure Space3)
  let E := (volume : Measure ℝ)
  let Y := (volume : Measure Shape41)
  let : SFinite (rows μ odd) := by unfold rows; infer_instance
  have h := MeasureTheory.QuasiMeasurePreserving.prodMap
    (MeasurePreserving.id μ).quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (μ := P) (ν := E.prod (Y.prod ν)))
  have hRow : QuasiMeasurePreserving (fun a : Row => (a.frame,a.momentum))
      ((rows μ odd).restrict (A.domain odd)) (μ.prod P) :=
    h.mono_left (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  exact MeasureTheory.QuasiMeasurePreserving.prodMap hRow
    (MeasurePreserving.id (volume : Measure (Shell n))).quasiMeasurePreserving

end QG.Scalar.Scattering
