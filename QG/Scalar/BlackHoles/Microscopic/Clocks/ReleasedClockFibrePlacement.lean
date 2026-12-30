import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockFibreCode

/-! Pack the native sections in the actual late key–age measure and install their measured
range in the original physical field. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open QG.Canonical.ReleasedColumn (ReleaseIndex completedMomentum)
open QG.Canonical.IncidentCalibration.TerminalDecoder (sectionMeasure)

namespace QG.Scalar.Microscopic.ReleasedClockResolution

open ClockAnalysisDilation (ClockLabel Keys Coordinates PhysicalCoordinates coefficientMeasure)
open PhysicalClockMateCuts (Coefficients)
open private ageBranch ageBranch_measurable ofReal_norm_sq_L2 from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockAnalysisDilation
open private keyCells_disjoint from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockPhysicalLaw
open private memLp_two_iff ennreal_rpow_two from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceFubini
open private lateIso from QG.Scalar.BlackHoles.Microscopic.Clocks.LateProjection

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {j : ℕ} {hj : B.clock.s.floor ≤ j}

local instance packedFieldMeasurableSpace : MeasurableSpace x.H.E := borel _
local instance packedFieldBorelSpace : BorelSpace x.H.E := ⟨rfl⟩

/-- The union of all keys in the chart, at all ages. -/
def matchedKeys (B : QG.Canonical.BH.System w f J F) (j : ℕ) : Set ClockLabel :=
  ⋃ k : Keys B j, keyCell B j k

theorem matchedKeys_measurable (B : QG.Canonical.BH.System w f J F) (j : ℕ) :
    MeasurableSet (matchedKeys B j) :=
  MeasurableSet.iUnion fun k => keyCell_measurable k

/-- All of the native released range is carried by the actual keys, tested
in the original vector-weighted measure. -/
def NativeKeySupport (a : QG.Canonical.BH.Inputs B) (hj : B.clock.s.floor ≤ j) : Prop :=
  ∀ g : LateRange a hj, nativeLaw g.val (matchedKeys B j)ᶜ = 0

/-- Equivalently, the original coefficient vanishes almost everywhere
where no actual key is present. -/
theorem nativeKeySupport_iff_ae :
    NativeKeySupport a hj ↔ ∀ g : LateRange a hj,
      ∀ᵐ p ∂sectionMeasure a (r j), nativeLabel p ∉ matchedKeys B j → g.val p = 0 := by
  apply forall_congr'
  intro g
  rw [nativeLaw_apply _ (matchedKeys_measurable B j).compl]
  have hm := nativeLabel_measurable (matchedKeys_measurable B j).compl
  rw [lintegral_eq_zero_iff' (((Lp.aestronglyMeasurable g.val).enorm.pow_const (2 : ℝ)).restrict)]
  change (∀ᵐ p ∂(sectionMeasure a (r j)).restrict (nativeLabel ⁻¹' (matchedKeys B j)ᶜ),
    ‖g.val p‖ₑ ^ (2 : ℝ) = 0) ↔ _
  rw [ae_restrict_iff' hm]
  apply eventually_congr
  filter_upwards [] with p
  change (nativeLabel p ∉ matchedKeys B j → ‖g.val p‖ₑ ^ (2 : ℝ) = 0) ↔ _
  simp

variable [SFinite (a.released.placement (r j)).labelMeasure]

private def packedRead (code : NativeCode a j) (g : LateRange a hj) (p : Coordinates B j) : x.H.E :=
  if p.1 then codedSection code p.2.1 g.val p.2.2 else 0

private theorem branchEmbedding (s : Bool × Keys B j) :
    MeasurableEmbedding (ageBranch B j s) :=
  (measurableEmbedding_prodMk_left s.2).prodMk_left s.1

private theorem packedRead_aestronglyMeasurable (code : NativeCode a j) (g : LateRange a hj) :
    AEStronglyMeasurable (packedRead code g) (coefficientMeasure B j) := by
  apply AEStronglyMeasurable.sum_measure
  rintro ⟨s,k⟩
  apply (branchEmbedding (s,k)).aestronglyMeasurable_map_iff.mpr
  cases s
  · exact aestronglyMeasurable_const
  · exact Lp.aestronglyMeasurable (codedSection code k g.val)

private theorem nativeSection_sq (g : LateRange a hj) (k : Keys B j) :
    (fun u => ‖nativeSection k g.val u‖ₑ ^ (2 : ℝ)) =ᵐ[lateAgeMeasure B j] nativeAgeDensity g k := by
  filter_upwards [nativeSection_ae k g.val] with u hu
  have he := hu.mono fun p hp => congrArg (fun z : x.H.E => ‖z‖ₑ ^ (2 : ℝ)) hp
  rw [ennreal_rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm_sq_L2, lintegral_congr_ae he]
  have hm : AEMeasurable (fun p : Front.Fine × Space3 => ‖g.val (p.1,u,p.2)‖ₑ ^ (2 : ℝ))
      (nativeFibreMeasure a k) :=
    ((Lp.aestronglyMeasurable (nativeSection k g.val u)).enorm.pow_const (2 : ℝ)).congr he
  exact lintegral_prod _ hm

private theorem packedRead_sq_branch (code : NativeCode a j) (g : LateRange a hj)
    (k : Keys B j) :
    (fun u => ‖packedRead code g (ageBranch B j (true,k) u)‖ₑ ^ (2 : ℝ)) =ᵐ[lateAgeMeasure B j]
      nativeAgeDensity g k := by
  filter_upwards [codedSection_ae code k g.val, nativeSection_sq g k] with u hu hnorm
  change ‖codedSection code k g.val u‖ₑ ^ (2 : ℝ) = _
  rwa [hu, (code k).enorm_map]

omit [SFinite (a.released.placement (r j)).labelMeasure] in
private theorem nativeLaw_matched (g : LateRange a hj) :
    nativeLaw g.val (matchedKeys B j) = ∑' k : Keys B j, nativeKeyAge g k univ := by
  rw [matchedKeys, measure_iUnion keyCells_disjoint (fun k => keyCell_measurable k)]
  apply tsum_congr
  intro k
  rw [nativeKeyAge, Measure.map_apply measurable_snd MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ]

private theorem packedRead_mass (code : NativeCode a j) (g : LateRange a hj) :
    (∫⁻ p, ‖packedRead code g p‖ₑ ^ (2 : ℝ) ∂coefficientMeasure B j) =
      nativeLaw g.val (matchedKeys B j) := by
  rw [coefficientMeasure, lintegral_sum_measure, ENNReal.tsum_prod', tsum_fintype, Fintype.sum_bool,
    nativeLaw_matched]
  have h (s : Bool) (k : Keys B j) :
      ∫⁻ p, ‖packedRead code g p‖ₑ ^ (2 : ℝ)
          ∂(lateAgeMeasure B j).map (ageBranch B j (s,k)) =
        ∫⁻ u, ‖packedRead code g (ageBranch B j (s,k) u)‖ₑ ^ (2 : ℝ) ∂lateAgeMeasure B j :=
    (branchEmbedding (s,k)).lintegral_map _
  simp_rw [h]
  have hfalse (k : Keys B j) :
      ∫⁻ u, ‖packedRead code g (ageBranch B j (false,k) u)‖ₑ ^ (2 : ℝ) ∂lateAgeMeasure B j = 0 := by
    simp [packedRead, ageBranch]
  simp only [hfalse, tsum_zero, add_zero]
  apply tsum_congr
  intro k
  rw [lintegral_congr_ae (packedRead_sq_branch code g k), nativeKeyAge_density,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

omit [SFinite (a.released.placement (r j)).labelMeasure] in
private theorem nativeLaw_total (g : LateRange a hj) :
    nativeLaw g.val univ = ENNReal.ofReal (‖g.val‖ ^ 2) := by
  rw [nativeLaw_apply _ MeasurableSet.univ, preimage_univ, Measure.restrict_univ, ← ofReal_norm_sq_L2]

private theorem packedRead_memLp (code : NativeCode a j) (g : LateRange a hj) :
    MemLp (packedRead code g) 2 (coefficientMeasure B j) := by
  apply (memLp_two_iff (packedRead_aestronglyMeasurable code g)).mpr
  simp_rw [← ennreal_rpow_two]
  rw [packedRead_mass]
  exact lt_of_le_of_lt (measure_mono (subset_univ _)) (nativeLaw_total g ▸ ENNReal.ofReal_lt_top)

private def packed (code : NativeCode a j) (g : LateRange a hj) : Coefficients B j :=
  (packedRead_memLp code g).toLp _

private theorem packed_ae (code : NativeCode a j) (g : LateRange a hj) :
    packed code g =ᵐ[coefficientMeasure B j] packedRead code g :=
  (packedRead_memLp code g).coeFn_toLp

/-- Assemble the code on the actual coefficient measure. The read is zero
on the opposite sign. Its norm measures exactly the native on-key mass. -/
def packedCoefficients (code : NativeCode a j) : LateRange a hj →ₗ[ℂ] Coefficients B j where
  toFun := packed code
  map_add' g h := by
    apply Lp.ext
    apply Measure.ae_sum_iff.mpr
    rintro ⟨s,k⟩
    apply (branchEmbedding (s,k)).ae_map_iff.mpr
    have hle : (lateAgeMeasure B j).map (ageBranch B j (s,k)) ≤ coefficientMeasure B j :=
      Measure.le_sum (fun p : Bool × Keys B j => (lateAgeMeasure B j).map (ageBranch B j p)) (s,k)
    have hread (q : LateRange a hj) :=
      ae_eq_comp (ageBranch_measurable B j (s,k)).aemeasurable
        ((packed_ae code q).filter_mono (ae_mono hle))
    have hadd := ae_eq_comp (ageBranch_measurable B j (s,k)).aemeasurable
      ((Lp.coeFn_add (packed code g) (packed code h)).filter_mono (ae_mono hle))
    filter_upwards [hread (g+h), hread g, hread h, hadd,
      Lp.coeFn_add (codedSection code k g.val) (codedSection code k h.val)] with
      u h₁ h₂ h₃ h₄ h₅
    change packed code (g+h) (ageBranch B j (s,k) u) =
      (packed code g + packed code h) (ageBranch B j (s,k) u)
    simp only [Function.comp_apply] at h₁ h₂ h₃ h₄
    rw [h₁, h₄, Pi.add_apply, h₂, h₃]
    cases s
    · simp [packedRead, ageBranch]
    · simpa [packedRead, ageBranch, map_add, Submodule.coe_add] using h₅
  map_smul' z g := by
    apply Lp.ext
    apply Measure.ae_sum_iff.mpr
    rintro ⟨s,k⟩
    apply (branchEmbedding (s,k)).ae_map_iff.mpr
    have hle : (lateAgeMeasure B j).map (ageBranch B j (s,k)) ≤ coefficientMeasure B j :=
      Measure.le_sum (fun p : Bool × Keys B j => (lateAgeMeasure B j).map (ageBranch B j p)) (s,k)
    have hread (q : LateRange a hj) :=
      ae_eq_comp (ageBranch_measurable B j (s,k)).aemeasurable
        ((packed_ae code q).filter_mono (ae_mono hle))
    have hsmul := ae_eq_comp (ageBranch_measurable B j (s,k)).aemeasurable
      ((Lp.coeFn_smul z (packed code g)).filter_mono (ae_mono hle))
    filter_upwards [hread (z • g), hread g, hsmul, Lp.coeFn_smul z (codedSection code k g.val)]
      with u h₁ h₂ h₃ h₄
    change packed code (z • g) (ageBranch B j (s,k) u) =
      (z • packed code g) (ageBranch B j (s,k) u)
    simp only [Function.comp_apply] at h₁ h₂ h₃
    rw [h₁, h₃, Pi.smul_apply, h₂]
    cases s
    · simp [packedRead, ageBranch]
    · simpa [packedRead, ageBranch, map_smul, Submodule.coe_smul] using h₄

theorem packedCoefficients_ae_branch (code : NativeCode a j) (g : LateRange a hj)
    (s : Bool) (k : Keys B j) :
    ∀ᵐ u ∂lateAgeMeasure B j, packedCoefficients code g (ageBranch B j (s,k) u) =
      if s then code k (nativeSection k g.val u) else 0 := by
  have hle : (lateAgeMeasure B j).map (ageBranch B j (s,k)) ≤ coefficientMeasure B j :=
    Measure.le_sum (fun p : Bool × Keys B j => (lateAgeMeasure B j).map (ageBranch B j p)) (s,k)
  have hr := ae_eq_comp (ageBranch_measurable B j (s,k)).aemeasurable
    ((packed_ae code g).filter_mono (ae_mono hle))
  filter_upwards [hr, codedSection_ae code k g.val] with u hu hc
  change packed code g (ageBranch B j (s,k) u) = _
  simp only [Function.comp_apply] at hu
  rw [hu]
  simp [packedRead, ageBranch, hc]

theorem packedCoefficients_sq (code : NativeCode a j) (g : LateRange a hj) :
    ENNReal.ofReal (‖packedCoefficients code g‖ ^ 2) = nativeLaw g.val (matchedKeys B j) := by
  rw [ofReal_norm_sq_L2, ← packedRead_mass code g]
  apply lintegral_congr_ae
  exact (packed_ae code g).mono fun p hp => by
    change ‖packed code g p‖ₑ ^ (2 : ℝ) = _
    rw [hp]

/-- The actual missing mass of the packed map is exactly off-key mass. -/
theorem packedCoefficients_norm_iff (code : NativeCode a j) (g : LateRange a hj) :
    ‖packedCoefficients code g‖ = ‖g‖ ↔ nativeLaw g.val (matchedKeys B j)ᶜ = 0 := by
  have hsum := measure_add_measure_compl (μ := nativeLaw g.val) (matchedKeys_measurable B j)
  rw [nativeLaw_total, ← packedCoefficients_sq code g] at hsum
  change ‖packedCoefficients code g‖ = ‖g.val‖ ↔ _ = 0
  constructor
  · intro he
    rw [he] at hsum
    have heq := congrArg (fun t : ℝ≥0∞ => t - ENNReal.ofReal (‖g.val‖ ^ 2)) hsum
    rwa [ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top, tsub_self] at heq
  · intro hz
    rw [hz, add_zero, ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)] at hsum
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsum

/-- An isometry on the entire released range, with the exact native support input. -/
def measuredEmbedding (code : NativeCode a j) (hKeys : NativeKeySupport a hj) :
    LateRange a hj →ₗᵢ[ℂ] Coefficients B j where
  toLinearMap := packedCoefficients code
  norm_map' g := (packedCoefficients_norm_iff code g).mpr (hKeys g)

/-- The literal physical field on the measured released subspace, using the adjoint of the
original read and the actual late block isometry. -/
def nativePhysicalEmbedding : LateRange a hj →ₗᵢ[ℂ] x.H.E where
  toLinearMap := (lateIso B.clock j).toLinearMap.comp
    ((lateRead a hj).adjoint.toLinearMap.comp (LateRange a hj).subtype)
  norm_map' g := by
    change ‖physicalReleased g‖ = ‖g.val‖
    rw [physicalReleased, LinearIsometry.norm_map, lateRead_adjoint_norm_on_range]

/-- The physical installation of the measured packed coefficient subspace. -/
def measuredPlace (code : NativeCode a j) (hKeys : NativeKeySupport a hj) :
    (measuredEmbedding code hKeys).toLinearMap.range →ₗᵢ[ℂ] x.H.E :=
  nativePhysicalEmbedding.comp (measuredEmbedding code hKeys).equivRange.symm.toLinearIsometry

theorem measuredPlace_apply (code : NativeCode a j) (hKeys : NativeKeySupport a hj)
    (g : LateRange a hj) :
    measuredPlace code hKeys ((measuredEmbedding code hKeys).equivRange g) = physicalReleased g := by
  change nativePhysicalEmbedding ((measuredEmbedding code hKeys).equivRange.symm
    ((measuredEmbedding code hKeys).equivRange g)) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem measuredPlace_positive (code : NativeCode a j) (hKeys : NativeKeySupport a hj)
    (b : (measuredEmbedding code hKeys).toLinearMap.range) :
    signedLateProjection B true j (measuredPlace code hKeys b) = measuredPlace code hKeys b := by
  obtain ⟨g,rfl⟩ := (measuredEmbedding code hKeys).equivRange.surjective b
  rw [measuredPlace_apply]
  exact physicalReleased_positive g

end QG.Scalar.Microscopic.ReleasedClockResolution
