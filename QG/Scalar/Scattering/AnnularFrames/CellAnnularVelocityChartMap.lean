import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleMassSections
import QG.Scalar.Scattering.AnnularFrames.CellAnnularFullTripleVelocity
import QG.Scalar.Scattering.AnnularFrames.CellAnnularLabVelocitySupport

/-! The physical velocity chart as a bounded map with the exact initial norm and range. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical.CellFrame Canonical.LogMass

open private separable_fixedTotalOccupationSum from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupation

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private local instance : TopologicalSpace.SeparableSpace UnitRestCoefficient :=
  separable_fixedTotalOccupationSum (1,0) unitOccupationTotal_future

variable {c : Constants} (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ} (hFloor : 0 < massFloor)

/-- The original physical mass projection into its fixed subspace. -/
def massCutInput (x : Realized c) (massFloor : ℝ) : x.H.E →L[ℂ] massCutFock x massFloor :=
  (massCut x massFloor).codRestrict _ (massCut_idempotent x massFloor)

@[simp] theorem massCutInput_val (v : x.H.E) : (massCutInput x massFloor v).val = massCut x massFloor v := rfl

private def belowMass (ϑ : Cutoff) (massFloor : ℝ) : Set VelocityMassBase :=
  {t | ¬ massFloor ≤ massAt ϑ t.1 / c.mass}

private theorem measurableSet_belowMass : MeasurableSet (belowMass (c := c) ϑ massFloor) := by
  have h : Measurable (fun t : VelocityMassBase => massAt ϑ t.1 / c.mass) := by
    unfold massAt
    fun_prop
  exact (measurableSet_le measurable_const h).compl

private def tripleVelocityLift : TripleMassSections ≃ₗᵢ[ℂ]
    Lp (Lp UnitRestCoefficient 2 velocityMeasure) 2 velocityMassBaseMeasure := by
  let T := fullTripleVelocityUnitary
  let μ := velocityMassBaseMeasure
  refine { annularMapLp μ T.toLinearIsometry with
    invFun := annularMapLp μ T.symm.toLinearIsometry
    left_inv := ?_
    right_inv := ?_ }
  · intro f
    apply Lp.ext
    filter_upwards [ae_annularMapLp μ T.symm.toLinearIsometry (annularMapLp μ T.toLinearIsometry f),
      ae_annularMapLp μ T.toLinearIsometry f] with t h₁ h₂
    exact h₁.trans ((congrArg T.symm h₂).trans (T.symm_apply_apply _))
  · intro f
    apply Lp.ext
    filter_upwards [ae_annularMapLp μ T.toLinearIsometry (annularMapLp μ T.symm.toLinearIsometry f),
      ae_annularMapLp μ T.symm.toLinearIsometry f] with t h₁ h₂
    exact h₁.trans ((congrArg T h₂).trans (T.apply_symm_apply _))

private theorem ae_tripleVelocityLift (f : TripleMassSections) :
    ⇑(tripleVelocityLift f) =ᵐ[velocityMassBaseMeasure] fun t => fullTripleVelocityUnitary (f t) :=
  ae_annularMapLp velocityMassBaseMeasure fullTripleVelocityUnitary.toLinearIsometry f

private def tripleLabUnitary : TripleMassSections ≃ₗᵢ[ℂ] Lp MassVelocityRestSections 2 velocityMeasure :=
  tripleVelocityLift.trans labVelocityFubini

theorem tripleLabUnitary_support (f : TripleMassSections) :
    (∀ᵐ t ∂velocityMassBaseMeasure, ¬ massFloor ≤ massAt ϑ t.1 / c.mass → f t = 0) ↔
      ∀ᵐ u ∂velocityMeasure, tripleLabUnitary f u ∈ massSupportedRestSections x ϑ hFloor := by
  have hS := labVelocityFubini_support (belowMass (c := c) ϑ massFloor)
    (measurableSet_belowMass (c := c) (massFloor := massFloor) ϑ) (tripleVelocityLift f)
  have hR : (∀ᵐ t ∂velocityMassBaseMeasure, ¬ massFloor ≤ massAt ϑ t.1 / c.mass → f t = 0) ↔
      ∀ᵐ t ∂velocityMassBaseMeasure, t ∈ belowMass (c := c) ϑ massFloor → tripleVelocityLift f t = 0 := by
    apply eventually_congr
    filter_upwards [ae_tripleVelocityLift f] with t ht
    rw [ht]
    rw [← fullTripleVelocityUnitary.map_zero, fullTripleVelocityUnitary.injective.eq_iff]
    rfl
  rw [hR, hS]
  exact eventually_congr (Eventually.of_forall fun u =>
    (mem_massSupportedRestSections x ϑ hFloor (tripleLabUnitary f u)).symm)

/-- A physical mass-cut Fock vector reconstructed from supported rest sections. -/
def decodeVelocitySection : MassVelocityRestSections →L[ℂ] massCutFock x massFloor := by
  let M := massSupportedRestSections x ϑ hFloor
  letI : CompleteSpace M := (isClosed_massSupportedRestSections x ϑ hFloor).completeSpace_coe
  exact (massCutRestUnitary x ϑ hFloor).symm.toLinearIsometry.toContinuousLinearMap.comp
    (M.orthogonalProjectionOnto)

private theorem decodeVelocitySection_eq (g : MassVelocityRestSections)
    (hg : g ∈ massSupportedRestSections x ϑ hFloor) :
    massCutRestSections x ϑ hFloor (decodeVelocitySection x ϑ hFloor g) = g := by
  let M := massSupportedRestSections x ϑ hFloor
  let : CompleteSpace M := (isClosed_massSupportedRestSections x ϑ hFloor).completeSpace_coe
  let E := massCutRestUnitary x ϑ hFloor
  let G : M := ⟨g, hg⟩
  have h : M.orthogonalProjectionOnto g = G := M.orthogonalProjectionOnto_mem_subspace_eq_self G
  change (E (E.symm (M.orthogonalProjectionOnto g))).val = g
  rw [h, E.apply_symm_apply G]

private def labRestSections (v : x.H.E) : Lp MassVelocityRestSections 2 velocityMeasure :=
  tripleLabUnitary (tripleMassSections x ϑ hFloor (massCutInput x massFloor v))

private theorem ae_labRestSections_mass (v : x.H.E) :
    ∀ᵐ u ∂velocityMeasure, labRestSections x ϑ hFloor v u ∈ massSupportedRestSections x ϑ hFloor :=
  (tripleLabUnitary_support x ϑ hFloor _).mp
    ((tripleMassSections_range x ϑ hFloor _).mp ⟨massCutInput x massFloor v, rfl⟩)

private def physicalVelocityDecode : MassVelocityRestSections →L[ℂ] x.H.E :=
  (massCutFock x massFloor).subtypeL.comp (decodeVelocitySection x ϑ hFloor)

/-- Laboratory velocity chart, with the physical mass-cut coefficient at each external velocity. -/
def physicalVelocityChartMap : x.H.E →L[ℂ] Lp x.H.E 2 velocityMeasure :=
  ((physicalVelocityDecode x ϑ hFloor).compLpL 2 velocityMeasure).comp
    (tripleLabUnitary.toLinearIsometry.toContinuousLinearMap.comp
      ((tripleMassSections x ϑ hFloor).comp (massCutInput x massFloor)))

theorem ae_physicalVelocityChartMap (v : x.H.E) :
    ∀ᵐ u ∂velocityMeasure, physicalVelocityChartMap x ϑ hFloor v u =
      (decodeVelocitySection x ϑ hFloor (labRestSections x ϑ hFloor v u)).val :=
  (physicalVelocityDecode x ϑ hFloor).coeFn_compLpL (labRestSections x ϑ hFloor v)

theorem ae_physicalVelocityChartMap_encode (v : x.H.E) :
    ∀ᵐ u ∂velocityMeasure,
      massCutRestSections x ϑ hFloor (massCutInput x massFloor (physicalVelocityChartMap x ϑ hFloor v u)) =
        labRestSections x ϑ hFloor v u := by
  filter_upwards [ae_physicalVelocityChartMap x ϑ hFloor v, ae_labRestSections_mass x ϑ hFloor v]
    with u hu hm
  rw [hu]
  have hi (w : massCutFock x massFloor) : massCutInput x massFloor w.val = w := Subtype.ext w.prop
  rw [hi, decodeVelocitySection_eq x ϑ hFloor _ hm]

theorem physicalVelocityChartMap_norm (v : x.H.E) :
    ‖physicalVelocityChartMap x ϑ hFloor v‖ = ‖numberAt x 3 (massCut x massFloor v)‖ := by
  suffices he : ‖physicalVelocityChartMap x ϑ hFloor v‖ = ‖labRestSections x ϑ hFloor v‖ by
    rw [he, labRestSections, tripleLabUnitary.norm_map, tripleMassSections_norm, massCutInput_val]
  rw [Lp.norm_def, Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [ae_physicalVelocityChartMap x ϑ hFloor v, ae_labRestSections_mass x ϑ hFloor v]
    with u hu hm
  have hd := congrArg norm (decodeVelocitySection_eq x ϑ hFloor _ hm)
  rw [(massCutRestSections x ϑ hFloor).norm_map] at hd
  exact (congrArg norm hu).trans hd

theorem physicalVelocityChartMap_range (f : Lp x.H.E 2 velocityMeasure) :
    (∀ᵐ u ∂velocityMeasure, massCut x massFloor (f u) = f u) ↔
      ∃ v, physicalVelocityChartMap x ϑ hFloor v = f := by
  constructor
  · intro hf
    let q := ((massCutInput x massFloor).compLpL 2 velocityMeasure) f
    let g := annularMapLp velocityMeasure (massCutRestSections x ϑ hFloor) q
    let a := tripleLabUnitary.symm g
    have hg : ∀ᵐ u ∂velocityMeasure, g u ∈ massSupportedRestSections x ϑ hFloor := by
      filter_upwards [ae_annularMapLp velocityMeasure (massCutRestSections x ϑ hFloor) q] with u hu
      rw [hu]
      exact ⟨q u, rfl⟩
    have ha : ∀ᵐ u ∂velocityMeasure, tripleLabUnitary a u ∈ massSupportedRestSections x ϑ hFloor := by
      rwa [tripleLabUnitary.apply_symm_apply]
    obtain ⟨v, hv⟩ := (tripleMassSections_range x ϑ hFloor a).mpr ((tripleLabUnitary_support x ϑ hFloor a).mpr ha)
    refine ⟨v.val, ?_⟩
    have hl : labRestSections x ϑ hFloor v.val = g := by
      have hi : massCutInput x massFloor v.val = v := Subtype.ext v.prop
      rw [labRestSections, hi, hv, tripleLabUnitary.apply_symm_apply]
    apply Lp.ext
    filter_upwards [ae_physicalVelocityChartMap x ϑ hFloor v.val,
      ae_annularMapLp velocityMeasure (massCutRestSections x ϑ hFloor) q,
      (massCutInput x massFloor).coeFn_compLpL f, hg, hf] with u hu hgu hq hm hfu
    rw [hu, hl]
    have hd : decodeVelocitySection x ϑ hFloor (g u) = q u := by
      apply (massCutRestSections x ϑ hFloor).injective
      exact (decodeVelocitySection_eq x ϑ hFloor _ hm).trans hgu
    rw [hd, hq, massCutInput_val, hfu]
  · rintro ⟨v, rfl⟩
    filter_upwards [ae_physicalVelocityChartMap x ϑ hFloor v] with u hu
    rw [hu]
    exact (decodeVelocitySection x ϑ hFloor (labRestSections x ϑ hFloor v u)).prop

end QG.Scalar.Scattering.AnnularFrame
