import QG.Scalar.Scattering.Collision.Mixed.MixedPacketRepresentative
import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleMassSections
import QG.Scalar.Scattering.AnnularFrames.CellAnnularProfile
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationCore
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! The fibre generator graph recovered from localized mass-cut tests. -/

noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical.CellFrame Canonical.LogMass

open private occupationFubini_massCutRestSections
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleMassSections
open private velocityMeasure_le_volume from QG.Scalar.Scattering.AnnularFrames.CellAnnularProfile
open private fockCartesian ae_fockCartesian cartesianVelocityLp fockVelocityLabAmbient_valid
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularFockCarrier
open private packWave from QG.Boson.Completion
open private separable_fixedTotalOccupationSum from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupation
open private fixedTotalLifted_eq_zero_of_outgoing from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationPairing
open private measurable_massVelocityTotal from QG.Scalar.Scattering.Collision.Mixed.MixedPacketDisintegration

local instance velocityMeasureSigmaFinite : SigmaFinite velocityMeasure :=
  sigmaFinite_of_le volume velocityMeasure_le_volume

local instance velocityMassBaseSigmaFinite : SigmaFinite velocityMassBaseMeasure := by
  unfold velocityMassBaseMeasure
  infer_instance

private theorem fockVelocityRest_eq_zero_iff {c : Constants} (x : Realized c) (ϑ : Cutoff)
    (n : ℕ) (v : x.H.E) :
    fockVelocityRest x ϑ n v = 0 ↔ x.F.wave (2+n) v =ᵐ[volume] 0 := by
  let lab : VelocityLabSpin ϑ n :=
    ⟨fockVelocityLabAmbient x ϑ n v, fockVelocityLabAmbient_valid x ϑ n v⟩
  change velocityScreenedSpin ϑ n lab = 0 ↔ _
  rw [← (velocityScreenedSpin ϑ n).map_zero, (velocityScreenedSpin ϑ n).injective.eq_iff,
    ← Subtype.val_inj]
  change cartesianVelocityLp c ϑ n (fockCartesian x n v) = 0 ↔ _
  rw [← (cartesianVelocityLp c ϑ n).map_zero, (cartesianVelocityLp c ϑ n).injective.eq_iff,
    Lp.eq_zero_iff_ae_eq_zero]
  constructor
  · intro h
    filter_upwards [h, ae_fockCartesian x n v] with k hk hr
    change fockCartesian x n v k = 0 at hk
    rw [hk] at hr
    exact (congrArg (WithLp.ofLp) hr).symm
  · intro h
    filter_upwards [h, ae_fockCartesian x n v] with k hk hr
    exact hr.trans (congrArg (WithLp.toLp 2) hk)

/-- Particle count on the mass cut is exactly occupation support of the common sections. -/
theorem finiteCount_iff_ae_massCutRestSections {c : Constants} (x : Realized c) (ϑ : Cutoff)
    {massFloor : ℝ} (hFloor : 0 < massFloor) (v : massCutFock x massFloor) (K : ℕ) :
    finiteCount x (K+2) v.val ↔
      ∀ᵐ t ∂velocityMassBaseMeasure, ∀ n > K, massCutRestSections x ϑ hFloor v t n = 0 := by
  refine (finiteCount_iff (K+2) v.val).trans ?_
  have hn (n : ℕ) : (∀ᵐ t ∂velocityMassBaseMeasure, massCutRestSections x ϑ hFloor v t n = 0) ↔
      x.F.wave (2+n) v.val =ᵐ[volume] 0 := by
    let g : Lp (UnitRestOccupation n) 2 velocityMassBaseMeasure :=
      occupationFubini velocityMassBaseMeasure (massCutRestSections x ϑ hFloor v) n
    have he : (⇑g) =ᵐ[velocityMassBaseMeasure] fun t => massCutRestSections x ϑ hFloor v t n :=
      ae_occupationFubini velocityMassBaseMeasure (massCutRestSections x ϑ hFloor v) n
    have hg : (∀ᵐ t ∂velocityMassBaseMeasure, massCutRestSections x ϑ hFloor v t n = 0) ↔ g = 0 :=
      ⟨fun h => Lp.eq_zero_iff_ae_eq_zero.mpr (he.trans h),
        fun h => he.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp h)⟩
    rw [hg,
      show g = occupationCommonSections ϑ n (massCutCommonCoordinates x ϑ hFloor v n) from
        occupationFubini_massCutRestSections x ϑ hFloor v n,
      massCutCommonCoordinates_apply, ← (occupationCommonSections ϑ n).map_zero,
      (occupationCommonSections ϑ n).injective.eq_iff, ← (velocityRestCommonUnitary ϑ n).map_zero,
      (velocityRestCommonUnitary ϑ n).injective.eq_iff, fockVelocityRest_eq_zero_iff]
  constructor
  · intro h
    apply ae_all_iff.mpr
    intro n
    by_cases hkn : K < n
    · exact ((hn n).mpr (h (2+n) (by omega))).mono fun _ hzero _ => hzero
    · exact ae_of_all _ fun _ h' => (hkn h').elim
  · intro h m hm
    obtain ⟨n, rfl⟩ : ∃ n, m = 2+n := ⟨m-2, by omega⟩
    exact (hn n).mp (h.mono fun _ hz => hz n (by omega))

private theorem exists_localizedRestSection {c : Constants} (x : Realized c) (ϑ : Cutoff)
    {massFloor : ℝ} (hFloor : 0 < massFloor) {N : ℕ} (w : UnitRestCoefficient)
    (hw : ∀ n > N, w n = 0) {E : ℝ} {A : Set VelocityMassBase} (hA : MeasurableSet A)
    (hμA : velocityMassBaseMeasure A ≠ ∞)
    (hMass : ∀ t ∈ A, massFloor ≤ massAt ϑ t.1 / c.mass)
    (hEnergy : ∀ t ∈ A, (massVelocityTotal ϑ t).1 ≤ E) :
    ∃ v : massCutFock x massFloor, finiteCount x (N+2) v.val ∧ boundedEnergy x E v.val ∧
      (⇑(massCutRestSections x ϑ hFloor v)) =ᵐ[velocityMassBaseMeasure] A.indicator (fun _ => w) := by
  let g : MassVelocityRestSections := indicatorConstLp 2 hA hμA w
  have hg : (⇑g) =ᵐ[velocityMassBaseMeasure] A.indicator (fun _ => w) := indicatorConstLp_coeFn
  obtain ⟨v, hv⟩ := (massCutRestSections_range x ϑ hFloor g).mpr (by
    filter_upwards [hg] with t ht hm
    rw [ht, indicator_of_notMem (fun htA => hm (hMass t htA))])
  have hvRep : (⇑(massCutRestSections x ϑ hFloor v)) =ᵐ[velocityMassBaseMeasure]
      A.indicator (fun _ => w) := hv ▸ hg
  refine ⟨v, (finiteCount_iff_ae_massCutRestSections x ϑ hFloor v N).mpr ?_, ?_, hvRep⟩
  · filter_upwards [hvRep] with t ht n hn
    by_cases h : t ∈ A
    · rw [ht, indicator_of_mem h, hw n hn]
    · rw [ht, indicator_of_notMem h]
      rfl
  · let B : Set Four := Prod.fst ⁻¹' Iic E
    have hB : MeasurableSet B := measurable_fst measurableSet_Iic
    have he : massCutFockCharge x B hB v = v := by
      apply (massCutRestSections x ϑ hFloor).injective
      apply Lp.ext
      filter_upwards [ae_massCutRestSections_charge x ϑ hFloor B hB v, hvRep] with t ht hr
      rw [ht]
      by_cases h : t ∈ A
      · exact ite_eq_left (hEnergy t h)
      · rw [hr, indicator_of_notMem h]
        split_ifs <;> rfl
    unfold boundedEnergy
    rw [x.F.totalEnergy _ measurableSet_Iic]
    exact congrArg Subtype.val he

private theorem fixedTotalLiftElement_zero_test (M : BlockLaw) {P : Four} {hP : P ∈ futureCone}
    (N : ℕ) (u : FixedTotalOccupationSum P hP) :
    fixedTotalLiftElement M P N (fixedTotalOccupationSumWave u)
      (fixedTotalOccupationSumWave (0 : FixedTotalOccupationSum P hP)) = 0 := by
  have hz (n : ℕ) : fixedTotalOccupationSumWave (0 : FixedTotalOccupationSum P hP) n
      =ᵐ[occupationFibreMeasure n P] 0 := by
    change fixedTotalOccupationWave (0 : fixedTotalOccupation n P hP) =ᵐ[occupationFibreMeasure n P] 0
    filter_upwards [fixedTotalOccupationWave_ae (0 : fixedTotalOccupation n P hP),
      Lp.coeFn_zero (FixedTotalSpin n) 2 (occupationFibreMeasure n P)] with q hq hzero
    exact hq.trans (congrArg (WithLp.ofLp) hzero)
  have he (a b n : ℕ) : fixedTotalLifted M P a b n (fixedTotalOccupationSumWave u)
      (fixedTotalOccupationSumWave (0 : FixedTotalOccupationSum P hP)) = 0 :=
    fixedTotalLifted_eq_zero_of_outgoing M a b n P _ _ (hz (b+n))
  simp [fixedTotalLiftElement, he]

/-- Test the weak generator form on finite-count vectors of bounded total energy. -/
def MassCutRestWeakPairing {c : Constants} (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ}
    (hFloor : 0 < massFloor) (M : BlockLaw) (K : ℕ) (u y : massCutFock x massFloor) : Prop :=
  ∀ N ≥ K, ∀ v : massCutFock x massFloor, finiteCount x (N+2) v.val →
    (∃ E : ℝ, boundedEnergy x E v.val) →
      ⟪v.val, y.val⟫_ℂ =
        (∫ t, massCutRestSectionIntegrand x ϑ hFloor M N u v t ∂velocityMassBaseMeasure) ∧
      Integrable (massCutRestSectionIntegrand x ϑ hFloor M N u v) velocityMassBaseMeasure

private def constantRestTestPairing {c : Constants} (x : Realized c) (ϑ : Cutoff)
    {massFloor : ℝ} (hFloor : 0 < massFloor) (M : BlockLaw) (N : ℕ)
    (u : massCutFock x massFloor) (w : UnitRestCoefficient) (t : VelocityMassBase) : ℂ :=
  let P := massVelocityTotal ϑ t
  let T := fixedTotalOccupationSumUnitary P (massVelocityTotal_future ϑ t)
  fixedTotalLiftElement M P N (fixedTotalOccupationSumWave (T (massCutRestSections x ϑ hFloor u t)))
    (fixedTotalOccupationSumWave (T w))

private theorem localizedRestTest_integrals {c : Constants} (x : Realized c) (ϑ : Cutoff)
    {massFloor : ℝ} (hFloor : 0 < massFloor) (M : BlockLaw) {K N : ℕ} (hN : K ≤ N)
    (u y : massCutFock x massFloor) (hWeak : MassCutRestWeakPairing x ϑ hFloor M K u y)
    (w : UnitRestCoefficient) (hw : ∀ n > N, w n = 0)
    {E : ℝ} {A : Set VelocityMassBase} (hA : MeasurableSet A) (hμA : velocityMassBaseMeasure A ≠ ∞)
    (hMass : ∀ t ∈ A, massFloor ≤ massAt ϑ t.1 / c.mass)
    (hEnergy : ∀ t ∈ A, (massVelocityTotal ϑ t).1 ≤ E) :
    let F := constantRestTestPairing x ϑ hFloor M N u w
    let G := fun t => ⟪w, massCutRestSections x ϑ hFloor y t⟫_ℂ
    IntegrableOn F A velocityMassBaseMeasure ∧ IntegrableOn G A velocityMassBaseMeasure ∧
      (∫ t in A, F t ∂velocityMassBaseMeasure) = ∫ t in A, G t ∂velocityMassBaseMeasure := by
  let R := massCutRestSections x ϑ hFloor
  let F := constantRestTestPairing x ϑ hFloor M N u w
  let G := fun t => ⟪w, R y t⟫_ℂ
  obtain ⟨v, hvN, hvE, hv⟩ := exists_localizedRestSection x ϑ hFloor w hw hA hμA hMass hEnergy
  obtain ⟨hPair, hInt⟩ := hWeak N hN v hvN ⟨E, hvE⟩
  have hF : massCutRestSectionIntegrand x ϑ hFloor M N u v =ᵐ[velocityMassBaseMeasure]
      A.indicator F := by
    filter_upwards [hv] with t ht
    by_cases h : t ∈ A
    · rw [indicator_of_mem h] at ht ⊢
      unfold massCutRestSectionIntegrand F constantRestTestPairing
      rw [ht]
    · rw [indicator_of_notMem h] at ht ⊢
      dsimp only [massCutRestSectionIntegrand]
      rw [ht, map_zero, fixedTotalLiftElement_zero_test]
  have hG : (fun t => ⟪R v t, R y t⟫_ℂ) =ᵐ[velocityMassBaseMeasure] A.indicator G := by
    filter_upwards [hv] with t ht
    change R v t = _ at ht
    rw [ht]
    by_cases h : t ∈ A
    · rw [indicator_of_mem h, indicator_of_mem h]
    · rw [indicator_of_notMem h, indicator_of_notMem h, inner_zero_left]
  have hInner : ⟪v.val, y.val⟫_ℂ = ∫ t, ⟪R v t, R y t⟫_ℂ ∂velocityMassBaseMeasure := by
    change ⟪v, y⟫_ℂ = _
    rw [← R.inner_map_map v y, L2.inner_def]
  refine ⟨(integrable_indicator_iff hA).mp (hInt.congr hF),
    (integrable_indicator_iff hA).mp ((L2.integrable_inner (𝕜 := ℂ) (R v) (R y)).congr hG), ?_⟩
  rw [← integral_indicator hA, ← integral_indicator hA, ← integral_congr_ae hF,
    ← integral_congr_ae hG, ← hInner, hPair]

private theorem ae_constantRestTestPairing {c : Constants} (x : Realized c) (ϑ : Cutoff)
    {massFloor : ℝ} (hFloor : 0 < massFloor) (M : BlockLaw) {K N : ℕ} (hN : K ≤ N)
    (u y : massCutFock x massFloor) (hWeak : MassCutRestWeakPairing x ϑ hFloor M K u y)
    (w : UnitRestCoefficient) (hw : ∀ n > N, w n = 0) :
    ∀ᵐ t ∂velocityMassBaseMeasure, massFloor ≤ massAt ϑ t.1 / c.mass →
      constantRestTestPairing x ϑ hFloor M N u w t = ⟪w, massCutRestSections x ϑ hFloor y t⟫_ℂ := by
  let μ := velocityMassBaseMeasure
  let F := constantRestTestPairing x ϑ hFloor M N u w
  let G := fun t => ⟪w, massCutRestSections x ϑ hFloor y t⟫_ℂ
  let massSet : Set VelocityMassBase := {t | massFloor ≤ massAt ϑ t.1 / c.mass}
  let energySet (k : ℕ) : Set VelocityMassBase := {t | (massVelocityTotal ϑ t).1 ≤ k}
  let A (j k : ℕ) := (spanningSets μ j ∩ massSet) ∩ energySet k
  have hm : MeasurableSet massSet := by
    refine measurableSet_le measurable_const ?_
    unfold massAt
    fun_prop
  have hE (k) : MeasurableSet (energySet k) :=
    measurableSet_le (measurable_massVelocityTotal ϑ).fst measurable_const
  have hA (j k) : MeasurableSet (A j k) :=
    ((measurableSet_spanningSets μ j).inter hm).inter (hE k)
  have hμA (j k) : μ (A j k) < ∞ :=
    (measure_mono fun _ ht => ht.1.1).trans_lt (measure_spanningSets_lt_top μ j)
  have hLocal (j k) : F =ᵐ[μ.restrict (A j k)] G := by
    obtain ⟨hF, hG, _⟩ := localizedRestTest_integrals x ϑ hFloor M hN u y hWeak w hw
      (E := k) (hA j k) (hμA j k).ne (fun _ ht => ht.1.2) (fun _ ht => ht.2)
    apply Integrable.ae_eq_of_forall_setIntegral_eq F G hF hG
    intro B hB _
    rw [Measure.restrict_restrict hB]
    have hμB : μ (B ∩ A j k) < ∞ := (measure_mono inter_subset_right).trans_lt (hμA j k)
    exact (localizedRestTest_integrals x ϑ hFloor M hN u y hWeak w hw (E := k)
      (hB.inter (hA j k)) hμB.ne (fun _ ht => ht.2.1.2) (fun _ ht => ht.2.2)).2.2
  have hAE (j k) : ∀ᵐ t ∂μ, t ∈ A j k → F t = G t := (ae_restrict_iff' (hA j k)).mp (hLocal j k)
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (hAE j)] with t ht hMass
  have ht' : t ∈ ⋃ j, spanningSets μ j := by rw [iUnion_spanningSets]; exact mem_univ _
  obtain ⟨j, hj⟩ := mem_iUnion.mp ht'
  obtain ⟨k, hk⟩ := exists_nat_ge (massVelocityTotal ϑ t).1
  exact ht j k ⟨⟨hj, hMass⟩, hk⟩

private abbrev MassVelocityFibreCore (ϑ : Cutoff) (t : VelocityMassBase) :=
  fixedTotalFiniteOccupations (massVelocityTotal ϑ t) (massVelocityTotal_future ϑ t)

private abbrev MassVelocityFibreHilbert (ϑ : Cutoff) (t : VelocityMassBase) :=
  fixedTotalOccupationSumHilbert (massVelocityTotal ϑ t) (massVelocityTotal_future ϑ t)

/-- A weak generator pairing against all finite-count, energy-bounded mass-cut
vectors gives the exact fixed-total generator graph almost everywhere. -/
theorem ae_massCutRestSections_graph {c : Constants} (x : Realized c) (ϑ : Cutoff)
    {massFloor : ℝ} (hFloor : 0 < massFloor) (M : BlockLaw) {K : ℕ}
    (u y : massCutFock x massFloor) (hu : finiteCount x (K+2) u.val)
    (S : ∀ t, Spectrum (MassVelocityFibreHilbert ϑ t))
    (hD : ∀ t, MassVelocityFibreCore ϑ t ≤ (S t).operator.domain)
    (hEntry : ∀ t (u' v' : MassVelocityFibreCore ϑ t),
      ⟪(v'.val : (MassVelocityFibreHilbert ϑ t).E), (S t).operator ⟨u'.val, hD t u'.property⟩⟫_ℂ =
        fixedTotalOccupationCoreElement M u' v')
    (hWeak : MassCutRestWeakPairing x ϑ hFloor M K u y) :
    ∀ᵐ t ∂velocityMassBaseMeasure,
      let T := fixedTotalOccupationSumUnitary (massVelocityTotal ϑ t) (massVelocityTotal_future ϑ t)
      Graph (S t).operator (T (massCutRestSections x ϑ hFloor u t))
        (T (massCutRestSections x ϑ hFloor y t)) := by
  let R := massCutRestSections x ϑ hFloor
  let C := fixedTotalFiniteOccupations (1,0) unitOccupationTotal_future
  let restSeparable : TopologicalSpace.SeparableSpace UnitRestCoefficient :=
    separable_fixedTotalOccupationSum (1,0) unitOccupationTotal_future
  let w (i : ℕ) : C := TopologicalSpace.denseSeq C i
  have hDense : DenseRange (fun i => (w i).val) :=
    (dense_fixedTotalFiniteOccupations (1,0) unitOccupationTotal_future).denseRange_val.comp
      (TopologicalSpace.denseRange_denseSeq C) continuous_subtype_val
  let N (i : ℕ) := max K (w i).property.choose
  have hw (i n : ℕ) (hn : N i < n) : (w i).val n = 0 :=
    (w i).property.choose_spec n ((le_max_right _ _).trans_lt hn)
  have hTest (i : ℕ) := ae_constantRestTestPairing x ϑ hFloor M (le_max_left K (w i).property.choose)
    u y hWeak (w i).val (hw i)
  have hMass (v : massCutFock x massFloor) := (massCutRestSections_range x ϑ hFloor (R v)).mp ⟨v, rfl⟩
  filter_upwards [(finiteCount_iff_ae_massCutRestSections x ϑ hFloor u K).mp hu,
    ae_all_iff.mpr hTest, hMass u, hMass y] with t ht hTests huMass hyMass
  let P := massVelocityTotal ϑ t
  let hP : P ∈ futureCone := massVelocityTotal_future ϑ t
  let T := fixedTotalOccupationSumUnitary P hP
  have hU (n : ℕ) (hn : K < n) : T (R u t) n = 0 := by
    rw [fixedTotalOccupationSumUnitary_apply, ht n hn]
    exact (fixedTotalOccupationUnitary n P hP).map_zero
  let uC : MassVelocityFibreCore ϑ t := ⟨T (R u t), ⟨K, hU⟩⟩
  change Graph (S t).operator (T (R u t)) (T (R y t))
  refine ⟨hD t uC.property, ?_⟩
  by_cases hMass : massFloor ≤ massAt ϑ t.1 / c.mass
  · have hPhysical : DenseRange (fun i => T (w i).val) :=
      T.surjective.denseRange.comp hDense T.continuous
    apply hPhysical.eq_of_inner_right (𝕜 := ℂ)
    intro i
    have hW (n : ℕ) (hn : N i < n) : T (w i).val n = 0 := by
      rw [fixedTotalOccupationSumUnitary_apply, hw i n hn]
      exact (fixedTotalOccupationUnitary n P hP).map_zero
    let wC : MassVelocityFibreCore ϑ t := ⟨T (w i).val, ⟨N i, hW⟩⟩
    change ⟪wC.val, (S t).operator ⟨uC.val, hD t uC.property⟩⟫_ℂ =
      ⟪T (w i).val, T (R y t)⟫_ℂ
    rw [hEntry t uC wC, fixedTotalOccupationCoreElement_eq M uC wC
      (fun n hn => hU n ((le_max_left K (w i).property.choose).trans_lt hn)) hW,
      T.inner_map_map]
    exact hTests i hMass
  · have hzero : (⟨T (R u t), hD t uC.property⟩ : (S t).operator.domain) = 0 := by
      apply Subtype.ext
      change T (R u t) = 0
      rw [huMass hMass, map_zero]
    rw [hzero, (S t).operator.map_zero, hyMass hMass, map_zero]

end QG.Scalar.Scattering.AnnularFrame
