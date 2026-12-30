import QG.Scalar.Scattering.AnnularFrames.CellAnnularCommonOccupations
import QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityCutAction

/-! Currying of the screened Bose occupation spaces over the common base. -/

noncomputable section

open Filter Function MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.CellFrame Canonical.LogMass
open QG.Scalar.Records.RotorFubini (productFubini ae_productFubini_coe)

open private measurableSet_spinScreened from QG.Scalar.Scattering.Radial.OccupationRadialValid

abbrev VelocityMassBase := ℝ × Space3

def velocityMassBaseMeasure : Measure VelocityMassBase :=
  (volume : Measure ℝ).prod velocityMeasure

local instance : SFinite velocityMeasure := by
  unfold velocityMeasure
  infer_instance

abbrev UnitRestOccupation (n : ℕ) := ↥(fixedTotalOccupation n (1, 0) unitOccupationTotal_future)

instance completeSpace_unitRestOccupation (n : ℕ) : CompleteSpace (UnitRestOccupation n) :=
  (isClosed_fixedTotalOccupation n (1, 0) unitOccupationTotal_future).completeSpace_coe

variable {n : ℕ} {ϑ : Cutoff}

private def occupationReassoc (n : ℕ) :
    CommonVelocitySpinAmbient n ≃ₗᵢ[ℂ]
      Lp (FixedTotalSpin n) 2 (velocityMassBaseMeasure.prod (occupationRestMeasure n)) := by
  let e : (VelocityMassBase × Shell (2+n)) ≃ᵐ OccupationVelocitySpace n := MeasurableEquiv.prodAssoc
  let he := measurePreserving_prodAssoc (volume : Measure ℝ) velocityMeasure (occupationRestMeasure n)
  let hs := he.symm e
  apply LinearIsometryEquiv.ofLinearIsometry (Lp.compMeasurePreservingₗᵢ ℂ e he)
    (Lp.compMeasurePreservingₗ ℂ e.symm hs)
  · apply LinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving e.symm hs f) he,
      he.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hs)] with z hz hsz
    exact hz.trans (hsz.trans (congrArg f (e.symm_apply_apply z)))
  · apply LinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving e he f) hs,
      hs.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f he)] with z hz hsz
    exact hz.trans (hsz.trans (congrArg f (e.apply_symm_apply z)))

private theorem ae_occupationReassoc (f : CommonVelocitySpinAmbient n) :
    ⇑(occupationReassoc n f) =ᵐ[velocityMassBaseMeasure.prod (occupationRestMeasure n)]
      fun z => f (z.1.1, z.1.2, z.2) :=
  Lp.coeFn_compMeasurePreserving f
    (measurePreserving_prodAssoc (volume : Measure ℝ) velocityMeasure (occupationRestMeasure n))

private theorem commonVelocity_ae_iff {p : OccupationVelocitySpace n → Prop}
    (hp : MeasurableSet {z | p z}) :
    (∀ᵐ z ∂occupationCommonVelocityProduct n, p z) ↔
      ∀ᵐ t ∂velocityMassBaseMeasure, ∀ᵐ q ∂occupationRestMeasure n, p (t.1,t.2,q) := by
  let e : (VelocityMassBase × Shell (2+n)) ≃ᵐ OccupationVelocitySpace n := MeasurableEquiv.prodAssoc
  let he := measurePreserving_prodAssoc (volume : Measure ℝ) velocityMeasure (occupationRestMeasure n)
  let hs := he.symm e
  constructor
  · intro h
    exact Measure.ae_ae_of_ae_prod (he.quasiMeasurePreserving.ae h)
  · intro h
    have h' : ∀ᵐ x ∂velocityMassBaseMeasure.prod (occupationRestMeasure n), p (e x) :=
      (Measure.ae_prod_iff_ae_ae (he.measurable hp)).mpr h
    change ∀ᵐ z ∂(volume : Measure ℝ).prod (velocityMeasure.prod (occupationRestMeasure n)), p z
    simpa only [e.apply_symm_apply] using hs.quasiMeasurePreserving.ae h'

private def occupationAmbientSections (n : ℕ) :
    CommonVelocitySpinAmbient n ≃ₗᵢ[ℂ] Lp (FixedTotalOccupationAmbient n (1,0)) 2 velocityMassBaseMeasure := by
  letI : IsSeparable (occupationRestMeasure n) := isSeparable_of_sigmaFinite _
  exact (occupationReassoc n).trans (productFubini velocityMassBaseMeasure (occupationRestMeasure n))

private theorem ae_occupationAmbientSections (f : CommonVelocitySpinAmbient n) :
    ∀ᵐ t ∂velocityMassBaseMeasure, ⇑(occupationAmbientSections n f t) =ᵐ[occupationRestMeasure n]
      fun q => f (t.1,t.2,q) := by
  let : IsSeparable (occupationRestMeasure n) := isSeparable_of_sigmaFinite _
  filter_upwards [ae_productFubini_coe (occupationReassoc n f),
    Measure.ae_ae_of_ae_prod (ae_occupationReassoc f)] with t ht hf
  exact ht.trans hf

private theorem occupationAmbientSections_valid (f : CommonVelocitySpinAmbient n) :
    f ∈ commonVelocityRestSpin ϑ n ↔ ∀ᵐ t ∂velocityMassBaseMeasure,
      occupationAmbientSections n f t ∈ fixedTotalOccupation n (1,0) unitOccupationTotal_future := by
  let g := occupationAmbientSections n f
  let ν := occupationRestMeasure n
  let P := fixedTotalOccupation n (1,0) unitOccupationTotal_future
  have hs : MeasurableSet {z : OccupationVelocitySpace n | SpinScreened z.2.2 (f z).ofLp} :=
    measurableSet_spinScreened measurable_snd.snd fun i =>
      (PiLp.continuous_apply 2 (fun _ : Spins (2+n) => ℂ) i).measurable.comp
        (Lp.stronglyMeasurable f).measurable
  have hperm (σ : Equiv.Perm (Fin (2+n))) :
      MeasurableSet {z : OccupationVelocitySpace n | ∀ i : Spins (2+n),
        (f (velocityPacketPerm σ z)).ofLp (i ∘ σ) = (f z).ofLp i} := by
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    let h (j : Spins (2+n)) := (PiLp.continuous_apply 2 (fun _ : Spins (2+n) => ℂ) j).measurable.comp
      (Lp.stronglyMeasurable f).measurable
    exact measurableSet_eq_fun ((h _).comp (velocityPacketPerm_common_measurePreserving σ).measurable)
      (h i)
  have hrep := ae_occupationAmbientSections f
  have hsym (σ : Equiv.Perm (Fin (2+n))) :
      ∀ᵐ t ∂velocityMassBaseMeasure, ∀ᵐ q ∂ν,
        g t (q ∘ σ) = f (t.1,t.2,q ∘ σ) :=
    hrep.mono fun _ ht =>
      (occupationFibreMeasure_perm_preserving n unitOccupationTotal_future σ).quasiMeasurePreserving.ae ht
  rw [mem_commonVelocityRestSpin, commonVelocity_ae_iff hs]
  simp_rw [commonVelocity_ae_iff (hperm _)]
  constructor
  · rintro ⟨hS, hB⟩
    filter_upwards [hS, ae_all_iff.mpr hB, hrep, ae_all_iff.mpr hsym] with t ht hb hr hp
    change g t ∈ P
    constructor
    · filter_upwards [ht, hr] with q hq he
      rwa [he]
    · intro σ
      filter_upwards [hb σ, hr, hp σ] with q hq he hpe i
      rw [he, hpe]
      exact hq i
  · intro h
    constructor
    · filter_upwards [h, hrep] with t ht hr
      filter_upwards [ht.1, hr] with q hq he
      rwa [← he]
    · intro σ
      filter_upwards [h, hrep, hsym σ] with t ht hr hp
      filter_upwards [ht.2 σ, hr, hp] with q hq he hpe i
      change (f (t.1,t.2,q ∘ σ)).ofLp (i ∘ σ) = (f (t.1,t.2,q)).ofLp i
      rw [← he, ← hpe]
      exact hq i

private def restSectionInclusion (n : ℕ) :
    UnitRestOccupation n →ₗᵢ[ℂ] FixedTotalOccupationAmbient n (1,0) :=
  (fixedTotalOccupation n (1,0) unitOccupationTotal_future).subtypeₗᵢ

private def restSectionProjection (n : ℕ) :
    FixedTotalOccupationAmbient n (1,0) →L[ℂ] UnitRestOccupation n :=
  (fixedTotalOccupation n (1,0) unitOccupationTotal_future).orthogonalProjectionOnto

private theorem ae_restSectionProjection_eq (f : Lp (FixedTotalOccupationAmbient n (1,0)) 2 velocityMassBaseMeasure)
    (h : ∀ᵐ t ∂velocityMassBaseMeasure, f t ∈ fixedTotalOccupation n (1,0) unitOccupationTotal_future) :
    ∀ᵐ t ∂velocityMassBaseMeasure,
      ((restSectionProjection n).compLpL 2 velocityMassBaseMeasure f t).val = f t := by
  filter_upwards [h, (restSectionProjection n).coeFn_compLpL f] with t ht he
  rw [he]
  exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨f t, ht⟩)

private def occupationSectionsIsometry (ϑ : Cutoff) (n : ℕ) :
    commonVelocityRestSpin ϑ n →ₗᵢ[ℂ] Lp (UnitRestOccupation n) 2 velocityMassBaseMeasure := by
  let e := occupationAmbientSections n
  let L := ((restSectionProjection n).compLpL 2 velocityMassBaseMeasure).toLinearMap.comp
    (e.toLinearEquiv.toLinearMap.comp (commonVelocityRestSpin ϑ n).subtype)
  refine ⟨L, fun f => ?_⟩
  have h : annularMapLp velocityMassBaseMeasure (restSectionInclusion n) (L f) = e f.val := by
    apply Lp.ext
    filter_upwards [ae_annularMapLp velocityMassBaseMeasure (restSectionInclusion n) (L f),
      ae_restSectionProjection_eq (e f.val) ((occupationAmbientSections_valid f.val).mp f.prop)] with t ht he
    exact ht.trans he
  rw [← (annularMapLp velocityMassBaseMeasure (restSectionInclusion n)).norm_map, h, e.norm_map]
  rfl

/-- The onto curried screened Bose carrier at this occupation. -/
def occupationCommonSections (ϑ : Cutoff) (n : ℕ) :
    commonVelocityRestSpin ϑ n ≃ₗᵢ[ℂ] Lp (UnitRestOccupation n) 2 velocityMassBaseMeasure := by
  apply LinearIsometryEquiv.ofSurjective (occupationSectionsIsometry ϑ n)
  intro g
  let j := annularMapLp velocityMassBaseMeasure (restSectionInclusion n)
  let f := (occupationAmbientSections n).symm (j g)
  have h : occupationAmbientSections n f = j g := (occupationAmbientSections n).apply_symm_apply _
  have hf : f ∈ commonVelocityRestSpin ϑ n := by
    apply (occupationAmbientSections_valid f).mpr
    rw [h]
    filter_upwards [ae_annularMapLp velocityMassBaseMeasure (restSectionInclusion n) g] with t ht
    rw [ht]
    exact (g t).prop
  refine ⟨⟨f,hf⟩, ?_⟩
  change (restSectionProjection n).compLpL 2 velocityMassBaseMeasure
    (occupationAmbientSections n f) = g
  rw [h]
  apply Lp.ext
  filter_upwards [(restSectionProjection n).coeFn_compLpL (j g),
    ae_annularMapLp velocityMassBaseMeasure (restSectionInclusion n) g] with t ht he
  rw [ht, he]
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (g t)

theorem ae_occupationCommonSections (f : commonVelocityRestSpin ϑ n) :
    ∀ᵐ t ∂velocityMassBaseMeasure,
      ⇑(occupationCommonSections ϑ n f t).val =ᵐ[occupationRestMeasure n]
        fun q => f.val (t.1,t.2,q) := by
  filter_upwards [ae_restSectionProjection_eq (occupationAmbientSections n f.val)
    ((occupationAmbientSections_valid f.val).mp f.prop), ae_occupationAmbientSections f.val] with t ht hf
  rw [show (occupationCommonSections ϑ n f t).val = occupationAmbientSections n f.val t from ht]
  exact hf

theorem occupationCommonSections_massSupport {c : Constants}
    (f : commonVelocityRestSpin ϑ n) (massFloor : ℝ) :
    (∀ᵐ t ∂velocityMassBaseMeasure,
      ¬ massFloor ≤ massAt ϑ t.1 / c.mass → occupationCommonSections ϑ n f t = 0) ↔
    (∀ᵐ z ∂occupationCommonVelocityProduct n,
      ¬ massFloor ≤ massAt ϑ z.1 / c.mass → f.val z = 0) := by
  have hm : Measurable (fun z : OccupationVelocitySpace n => massAt ϑ z.1 / c.mass) := by
    unfold massAt
    fun_prop
  have he : MeasurableSet {z : OccupationVelocitySpace n |
      ¬ massFloor ≤ massAt ϑ z.1 / c.mass → f.val z = 0} := by
    simp only [imp_iff_not_or, not_not, Set.ofPred_or]
    exact (measurableSet_le measurable_const hm).union
      (measurableSet_eq_fun (Lp.stronglyMeasurable f.val).measurable measurable_const)
  rw [commonVelocity_ae_iff he]
  constructor
  · intro h
    filter_upwards [h, ae_occupationCommonSections f] with t ht hrep
    by_cases hm : massFloor ≤ massAt ϑ t.1 / c.mass
    · exact Eventually.of_forall fun _ h => (h hm).elim
    · rw [ht hm] at hrep
      filter_upwards [hrep, Lp.coeFn_zero (FixedTotalSpin n) 2 (occupationRestMeasure n)]
        with q hq hz _
      exact hq.symm.trans hz
  · intro h
    filter_upwards [h, ae_occupationCommonSections f] with t ht hrep hm
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [ht, hrep, Lp.coeFn_zero (FixedTotalSpin n) 2 (occupationRestMeasure n)]
      with q hq he hz
    exact he.trans ((hq hm).trans hz.symm)

end QG.Scalar.Scattering.AnnularFrame
