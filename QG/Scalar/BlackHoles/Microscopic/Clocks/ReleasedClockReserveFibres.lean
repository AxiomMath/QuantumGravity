import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockExtensionActions

/-! Fibrewise sufficient data for the actual positive reserve fill. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open QG.Canonical.ReleasedColumn (completedMomentum)
open QG.Canonical.IncidentCalibration (aboveDelay)
open QG.Canonical.IncidentCalibration.TerminalDecoder (sectionMeasure)

namespace QG.Scalar.Microscopic.ReleasedClockResolution

open ClockAnalysisDilation (ClockLabel Keys coefficientMeasure label)
open PhysicalClockMateCuts (Coefficients)
open private recorded recorded_measurable mask maskValue maskValue_ae from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockAnalysisDilation
open private lpCongr from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle
open private cut from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}
  {j : ℕ} {hj : B.clock.s.floor ≤ j}

private theorem installedMask_inner {E : Set ClockLabel} (hE : MeasurableSet E)
    (b d : Coefficients B j) :
    ⟪installedMask B j hE b, d⟫_ℂ = ⟪b, installedMask B j hE d⟫_ℂ := by
  let h := recorded_measurable B j (measurable_snd hE)
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [maskValue_ae b h, maskValue_ae d h] with z hb hd
  change ⟪mask h b z, d z⟫_ℂ = ⟪b z, mask h d z⟫_ℂ
  rw [show mask h b z = _ from hb, show mask h d z = _ from hd]
  by_cases hz : z ∈ recorded B j ⁻¹' (Prod.snd ⁻¹' E) <;>
    simp [Set.indicator, hz]

/-- The full momentum range and line cutoff characterize the exact released input to the
fixed native code. -/
theorem lateRange_iff_completedCut (g : Native a j) :
    g ∈ LateRange a hj ↔
      completedMomentum (a.released.placement (r j)).labelMeasure j g ∧
      ∀ᵐ p ∂sectionMeasure a (r j), p.2.1 ∉ aboveDelay B.clock.s j → g p = 0 := by
  let C := a.released.completed j hj
  have hCut (v : (B.clock.H j).E) :
      C.coefficient (cut (B := B) j v) =ᵐ[sectionMeasure a (r j)] fun p =>
        if p.2.1 ∈ aboveDelay B.clock.s j then C.coefficient v p else 0 :=
    QG.Scalar.Binding.ReachedPositiveAnalysis.positive_cut a j hj v
  constructor
  · rintro ⟨v,rfl⟩
    change completedMomentum (a.released.placement (r j)).labelMeasure j
      (C.coefficient (cut (B := B) j v)) ∧ _
    refine ⟨?_, ?_⟩
    · have hm : C.coefficient (cut (B := B) j v) ∈ Set.range C.coefficient :=
        ⟨cut (B := B) j v,rfl⟩
      rwa [C.full] at hm
    · filter_upwards [hCut v] with p hp hd
      exact hp.trans (ite_eq_right hd)
  · rintro ⟨hMomentum,hAge⟩
    have hg : g ∈ Set.range C.coefficient := C.full.symm ▸ hMomentum
    obtain ⟨v,hv⟩ := hg
    refine ⟨v, Lp.ext ?_⟩
    change C.coefficient (cut (B := B) j v) =ᵐ[sectionMeasure a (r j)] g
    filter_upwards [hCut v,hAge] with p hp ha
    rw [hp,hv]
    split_ifs with h
    · rfl
    · exact (ha h).symm

variable [SFinite (a.released.placement (r j)).labelMeasure]

/-- Every joint key–age mask preserves the literal packed reserve, by
self-adjointness and invariance of the whole measured released range. -/
def packedReserveKeyAgeCut (code : NativeCode a j) (hKeys : NativeKeySupport a hj)
    {E : Set ClockLabel} (hE : MeasurableSet E) :
    packedPositiveReserve code hKeys →+ packedPositiveReserve code hKeys where
  toFun r := ⟨installedMask B j hE r.val, (positiveKeyAgeCut hE ⟨r.val,r.property.1⟩).property,
    (Submodule.mem_orthogonal _ _).mpr (by
      rintro _ ⟨g,rfl⟩
      rw [← installedMask_inner]
      change ⟪installedMask B j hE (packedCoefficients code g), r.val⟫_ℂ = 0
      rw [← packedCoefficients_mask]
      exact (Submodule.mem_orthogonal _ _).mp r.property.2 _ ⟨lateMask hE g,rfl⟩)⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' r s := Subtype.ext (map_add (installedMask B j hE) r.val s.val)

section LpLift

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {μ : Measure ℝ}

/-- A fixed unitary of multiplicity fibres acts pointwise on the same
age measure. Its inverse is the lift of the inverse fibre unitary. -/
def ageLpCongr (U : E ≃ₗᵢ[ℂ] G) : Lp E 2 μ ≃ₗᵢ[ℂ] Lp G 2 μ where
  toFun g := U.toLinearIsometry.toContinuousLinearMap.compLp g
  invFun g := U.symm.toLinearIsometry.toContinuousLinearMap.compLp g
  left_inv g := by
    apply Lp.ext
    filter_upwards [U.toLinearIsometry.toContinuousLinearMap.coeFn_compLp' g,
      U.symm.toLinearIsometry.toContinuousLinearMap.coeFn_compLp'
        (U.toLinearIsometry.toContinuousLinearMap.compLp g)] with t hf hb
    rw [hb, hf]
    exact U.symm_apply_apply _
  right_inv g := by
    apply Lp.ext
    filter_upwards [U.symm.toLinearIsometry.toContinuousLinearMap.coeFn_compLp' g,
      U.toLinearIsometry.toContinuousLinearMap.coeFn_compLp'
        (U.symm.toLinearIsometry.toContinuousLinearMap.compLp g)] with t hf hb
    rw [hb, hf]
    exact U.apply_symm_apply _
  map_add' g h := (U.toLinearIsometry.toContinuousLinearMap.compLpL 2 μ).map_add g h
  map_smul' k g := (U.toLinearIsometry.toContinuousLinearMap.compLpL 2 μ).map_smul k g
  norm_map' g := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    filter_upwards [U.toLinearIsometry.toContinuousLinearMap.coeFn_compLp' g] with t ht
    change ‖U.toLinearIsometry.toContinuousLinearMap.compLp g t‖ = ‖g t‖
    rw [ht]
    exact U.norm_map _

theorem ageLpCongr_ae (U : E ≃ₗᵢ[ℂ] G) (g : Lp E 2 μ) :
    ageLpCongr U g =ᵐ[μ] fun u => U (g u) :=
  U.toLinearIsometry.toContinuousLinearMap.coeFn_compLp' g

end LpLift

/-- The direct integral over the existing age measure, with a separate
Hilbert multiplicity in each recorded key. -/
abbrev ReserveKeyAgeBundle (B : QG.Canonical.BH.System w f J F) (j : ℕ)
    (K : Keys B j → Hilbert) :=
  lp (fun k => Lp (K k).E 2 (lateAgeMeasure B j)) 2

/-- Keywise fibre unitaries lift over the existing age measure and
then over the countable keys, with no change of age or key. -/
def reserveKeyAgeCongr {K L : Keys B j → Hilbert}
    (U : ∀ k, (K k).E ≃ₗᵢ[ℂ] (L k).E) :
    ReserveKeyAgeBundle B j K ≃ₗᵢ[ℂ] ReserveKeyAgeBundle B j L :=
  lpCongr (fun k => ageLpCongr (U k))

theorem reserveKeyAgeCongr_ae {K L : Keys B j → Hilbert}
    (U : ∀ k, (K k).E ≃ₗᵢ[ℂ] (L k).E) (g : ReserveKeyAgeBundle B j K) (k : Keys B j) :
    (reserveKeyAgeCongr U g) k =ᵐ[lateAgeMeasure B j] fun u => U k (g k u) :=
  ageLpCongr_ae (U k) (g k)

variable (code : NativeCode a j) (hKeys : NativeKeySupport a hj)

/-- Two charts with the literal positive-age measure and identical
recorded keys. This is where localization of the physical unused
multiplicity and a matching chart for the packed orthogonal complement
are needed. The key–age read of each chart is checked separately. -/
structure ReserveFibreModels where
  packed : Keys B j → Hilbert
  stored : Keys B j → Hilbert
  packedChart : packedPositiveReserve code hKeys ≃ₗᵢ[ℂ] ReserveKeyAgeBundle B j packed
  storeChart : cutoffUnusedStore a hj ≃ₗᵢ[ℂ] ReserveKeyAgeBundle B j stored

variable (M : ReserveFibreModels code hKeys)

/-- Given matching fibre dimensions and chosen fibre unitaries, the
store match is the direct integral of those very same unitaries. -/
def cutoffReserveMatch (U : ∀ k, (M.packed k).E ≃ₗᵢ[ℂ] (M.stored k).E) :
    packedPositiveReserve code hKeys ≃ₗᵢ[ℂ] cutoffUnusedStore a hj :=
  (M.packedChart.trans (reserveKeyAgeCongr U)).trans M.storeChart.symm

/-- The physical fill keeps the same code and uses the store identification on the matched
reserve. -/
def reserveFillOfFibreModels (U : ∀ k, (M.packed k).E ≃ₗᵢ[ℂ] (M.stored k).E) :
    PositiveReserveFill code hKeys :=
  (reserveFillThroughStore code hKeys).symm (cutoffReserveMatch code hKeys M U)

theorem cutoffReserveMatch_read_ae
    (U : ∀ k, (M.packed k).E ≃ₗᵢ[ℂ] (M.stored k).E)
    (r : packedPositiveReserve code hKeys) (k : Keys B j) :
    (M.storeChart (cutoffReserveMatch code hKeys M U r)) k =ᵐ[lateAgeMeasure B j] fun u => U k (M.packedChart r k u) := by
  change (M.storeChart (M.storeChart.symm (reserveKeyAgeCongr U (M.packedChart r)))) k =ᵐ[_] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact reserveKeyAgeCongr_ae U (M.packedChart r) k

/-- The same match intertwines supplied actions when their actual
chart reads are pointwise and the fibre unitaries intertwine those
actions almost everywhere. This also applies to joint indicators. -/
theorem cutoffReserveMatch_intertwines
    (U : ∀ k, (M.packed k).E ≃ₗᵢ[ℂ] (M.stored k).E)
    (A : packedPositiveReserve code hKeys → packedPositiveReserve code hKeys)
    (T : cutoffUnusedStore a hj → cutoffUnusedStore a hj)
    (Fpacked : ∀ k : Keys B j, ℝ → Op (M.packed k))
    (Fstored : ∀ k : Keys B j, ℝ → Op (M.stored k))
    (hPacked : ∀ r k, M.packedChart (A r) k =ᵐ[lateAgeMeasure B j]
      fun u => Fpacked k u (M.packedChart r k u))
    (hStore : ∀ s k, M.storeChart (T s) k =ᵐ[lateAgeMeasure B j]
      fun u => Fstored k u (M.storeChart s k u))
    (hFibre : ∀ k, ∀ᵐ u ∂lateAgeMeasure B j, ∀ z, U k (Fpacked k u z) = Fstored k u (U k z))
    (r : packedPositiveReserve code hKeys) :
    cutoffReserveMatch code hKeys M U (A r) = T (cutoffReserveMatch code hKeys M U r) := by
  apply M.storeChart.injective
  apply lp.ext
  funext k
  apply Lp.ext
  filter_upwards [cutoffReserveMatch_read_ae code hKeys M U (A r) k,
    cutoffReserveMatch_read_ae code hKeys M U r k, hPacked r k,
    hStore (cutoffReserveMatch code hKeys M U r) k, hFibre k] with u ha hr hp hs hf
  rw [ha,hp,hs,hr]
  exact hf _

end QG.Scalar.Microscopic.ReleasedClockResolution
