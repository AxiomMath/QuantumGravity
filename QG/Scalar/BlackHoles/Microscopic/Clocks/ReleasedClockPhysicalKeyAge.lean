import Mathlib.Analysis.InnerProductSpace.l2Space
import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockPhysicalReserveCuts
import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockStoreKeyAge

/-! The joint key–age projection on the actual positive release and unused store. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace ENNReal
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition

namespace QG.Scalar.Microscopic.ReleasedClockResolution

open ClockAnalysisDilation (ClockLabel Keys label)
open private KeyConjugations from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockStoreKeyAge

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}
  {j : ℕ} {hj : B.clock.s.floor ≤ j} {U : Set ClockLabel}
  (h : AddedTransverseKeySupport a hj) (C : KeyConjugations a hj) (hU : MeasurableSet U)

section StoreChart

variable {S K : Type*} {D : K → Type*} {μ : Measure ℝ}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [∀ k, NormedAddCommGroup (D k)] [∀ k, InnerProductSpace ℂ (D k)]
  (chart : S ≃ₗᵢ[ℂ] lp (fun k => Lp (D k) 2 μ) 2)
  (cut : S → S) (event : K → ℝ → Prop) [∀ k u, Decidable (event k u)]
  (hCut : ∀ v k, chart (cut v) k =ᵐ[μ] fun u => if event k u then chart v k u else 0)

include hCut in
private theorem keyAgeChartCut_inner (v w : S) :
    ⟪cut v, w⟫_ℂ = ⟪v, cut w⟫_ℂ := by
  calc
    _ = ⟪chart (cut v), chart w⟫_ℂ := (chart.inner_map_map _ _).symm
    _ = ⟪chart v, chart (cut w)⟫_ℂ := by
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      apply tsum_congr
      intro k
      rw [L2.inner_def, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hCut v k, hCut w k] with u hv hw
      change ⟪chart (cut v) k u, chart w k u⟫_ℂ = ⟪chart v k u, chart (cut w) k u⟫_ℂ
      rw [hv, hw]
      by_cases hu : event k u
      · rw [ite_eq_left hu, ite_eq_left hu]
      · rw [ite_eq_right hu, ite_eq_right hu, inner_zero_left, inner_zero_right]
    _ = _ := chart.inner_map_map _ _

include hCut in
private theorem keyAgeChartCut_twice (v : S) : cut (cut v) = cut v := by
  apply chart.injective
  apply lp.ext
  funext k
  apply Lp.ext
  filter_upwards [hCut (cut v) k, hCut v k] with u h₁ h₂
  change chart (cut (cut v)) k u = chart (cut v) k u
  by_cases hu : event k u
  · exact h₁.trans (ite_eq_left hu)
  · exact (h₁.trans (ite_eq_right hu)).trans (h₂.trans (ite_eq_right hu)).symm

end StoreChart

include C in
private theorem storeKeyAgeCut_inner (v w : cutoffUnusedStore a hj) :
    ⟪cutoffStoreKeyAgeCut h hU v, w⟫_ℂ = ⟪v, cutoffStoreKeyAgeCut h hU w⟫_ℂ := by
  let _ : ∀ k : Keys B j, NormedAddCommGroup (addedKeyFibre a hj k) := fun k => inferInstance
  let _ : ∀ k : Keys B j, InnerProductSpace ℂ (addedKeyFibre a hj k) := fun k => inferInstance
  exact keyAgeChartCut_inner (S := cutoffUnusedStore a hj) (K := Keys B j)
    (D := fun k => addedKeyFibre a hj k) (μ := lateAgeMeasure B j)
    (cutoffStoreKeyAgeCoordinates h C) (cutoffStoreKeyAgeCut h hU)
    (fun k u => label B j k u ∈ U) (cutoffStoreKeyAgeCut_ae h C hU) v w

include C in
private theorem storeKeyAgeCut_twice (v : cutoffUnusedStore a hj) :
    cutoffStoreKeyAgeCut h hU (cutoffStoreKeyAgeCut h hU v) = cutoffStoreKeyAgeCut h hU v := by
  let _ : ∀ k : Keys B j, NormedAddCommGroup (addedKeyFibre a hj k) := fun k => inferInstance
  let _ : ∀ k : Keys B j, InnerProductSpace ℂ (addedKeyFibre a hj k) := fun k => inferInstance
  exact keyAgeChartCut_twice (S := cutoffUnusedStore a hj) (K := Keys B j)
    (D := fun k => addedKeyFibre a hj k) (μ := lateAgeMeasure B j)
    (cutoffStoreKeyAgeCoordinates h C) (cutoffStoreKeyAgeCut h hU)
    (fun k u => label B j k u ∈ U) (cutoffStoreKeyAgeCut_ae h C hU) v

include C in
private theorem storeKeyAgeCut_norm (v : cutoffUnusedStore a hj) :
    ‖cutoffStoreKeyAgeCut h hU v‖ ≤ ‖v‖ := by
  let T := cutoffStoreKeyAgeCut h hU
  have ho : ⟪T v, v - T v⟫_ℂ = 0 := by
    rw [inner_sub_right]
    have he := storeKeyAgeCut_inner h C hU (T v) v
    change ⟪T (T v), v⟫_ℂ = ⟪T v, T v⟫_ℂ at he
    rw [show T (T v) = T v from storeKeyAgeCut_twice h C hU v] at he
    exact sub_eq_zero.mpr he
  have hSq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  rw [show T v + (v - T v) = v by abel] at hSq
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith only [hSq, sq_nonneg ‖v - T v‖])

/-- The original cutoff unused-store cut as a bounded operator. -/
def cutoffStoreKeyAgeOperator : cutoffUnusedStore a hj →L[ℂ] cutoffUnusedStore a hj :=
  LinearMap.mkContinuous
    { toFun := cutoffStoreKeyAgeCut h hU
      map_add' v w := by
        apply ext_inner_right ℂ
        intro z
        rw [storeKeyAgeCut_inner h C, inner_add_left, inner_add_left,
          storeKeyAgeCut_inner h C hU v z, storeKeyAgeCut_inner h C hU w z]
      map_smul' t v := by
        apply ext_inner_right ℂ
        intro z
        rw [storeKeyAgeCut_inner h C, inner_smul_left, RingHom.id_apply, inner_smul_left,
          storeKeyAgeCut_inner h C hU v z] }
    1 (fun v => by
      change ‖cutoffStoreKeyAgeCut h hU v‖ ≤ 1 * ‖v‖
      rw [one_mul]
      exact storeKeyAgeCut_norm h C hU v)

theorem cutoffStoreKeyAgeOperator_apply (v : cutoffUnusedStore a hj) :
    cutoffStoreKeyAgeOperator h C hU v = cutoffStoreKeyAgeCut h hU v := rfl

private def projectToReserve : x.H.E →L[ℂ] physicalPositiveReserve a hj :=
  (physicalReserveProject hj).codRestrict _ physicalReserveProject_mem

private theorem projectToReserve_fixed (r : physicalPositiveReserve a hj) :
    projectToReserve r.val = r :=
  Subtype.ext (physicalReserveProject_fixed r)

private theorem projectToReserve_inner (z : x.H.E) (r : physicalPositiveReserve a hj) :
    ⟪projectToReserve z, r⟫_ℂ = ⟪z, r.val⟫_ℂ := by
  change ⟪physicalReserveProject hj z, r.val⟫_ℂ = _
  rw [← (physicalReserveProject_project (hj := hj)).1.adjoint_eq,
    (physicalReserveProject hj).adjoint_inner_left, physicalReserveProject_fixed]

/-- The store cut on the physical reserve via its original store coordinate map. -/
def positiveReserveKeyAgeOperator : physicalPositiveReserve a hj →L[ℂ] physicalPositiveReserve a hj :=
  physicalReserveToStore.symm.toLinearIsometry.toContinuousLinearMap ∘L
    cutoffStoreKeyAgeOperator h C hU ∘L physicalReserveToStore.toLinearIsometry.toContinuousLinearMap

theorem positiveReserveKeyAgeOperator_store (r : physicalPositiveReserve a hj) :
    physicalReserveToStore (positiveReserveKeyAgeOperator h C hU r) =
      cutoffStoreKeyAgeCut h hU (physicalReserveToStore r) :=
  physicalReserveToStore.apply_symm_apply _

private theorem positiveReserveKeyAgeOperator_twice (r : physicalPositiveReserve a hj) :
    positiveReserveKeyAgeOperator h C hU (positiveReserveKeyAgeOperator h C hU r) =
      positiveReserveKeyAgeOperator h C hU r := by
  apply physicalReserveToStore.injective
  rw [positiveReserveKeyAgeOperator_store, positiveReserveKeyAgeOperator_store]
  exact storeKeyAgeCut_twice h C hU _

private theorem positiveReserveKeyAgeOperator_inner (r t : physicalPositiveReserve a hj) :
    ⟪positiveReserveKeyAgeOperator h C hU r, t⟫_ℂ = ⟪r, positiveReserveKeyAgeOperator h C hU t⟫_ℂ := by
  let V := physicalReserveToStore (a := a) (hj := hj)
  rw [← V.inner_map_map (positiveReserveKeyAgeOperator h C hU r) t,
    ← V.inner_map_map r (positiveReserveKeyAgeOperator h C hU t),
    positiveReserveKeyAgeOperator_store, positiveReserveKeyAgeOperator_store, storeKeyAgeCut_inner h C]

/-- The ambient reserve cut first takes the original orthogonal cutoff projection. -/
def physicalReserveKeyAgeCut : Op x.H :=
  (physicalPositiveReserve a hj).subtypeL ∘L positiveReserveKeyAgeOperator h C hU ∘L projectToReserve

theorem physicalReserveKeyAgeCut_reserve (r : physicalPositiveReserve a hj) :
    physicalReserveKeyAgeCut h C hU r.val = (positiveReserveKeyAgeOperator h C hU r).val := by
  change (positiveReserveKeyAgeOperator h C hU (projectToReserve r.val)).val = _
  rw [projectToReserve_fixed]

theorem physicalReserveKeyAgeCut_released (g : LateRange a hj) :
    physicalReserveKeyAgeCut h C hU (physicalReleased g) = 0 := by
  have hz : projectToReserve (physicalReleased g) = (0 : physicalPositiveReserve a hj) :=
    Subtype.ext (physicalReserveProject_released g)
  change (positiveReserveKeyAgeOperator h C hU (projectToReserve (physicalReleased g))).val = 0
  rw [hz, map_zero]
  rfl

theorem physicalReserveKeyAgeCut_project : Body.project (physicalReserveKeyAgeCut h C hU) := by
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro z
    apply ext_inner_right ℂ
    intro d
    rw [(physicalReserveKeyAgeCut h C hU).adjoint_inner_left]
    let R := positiveReserveKeyAgeOperator h C hU
    change ⟪z, (R (projectToReserve d)).val⟫_ℂ = ⟪(R (projectToReserve z)).val, d⟫_ℂ
    calc
      _ = ⟪projectToReserve z, R (projectToReserve d)⟫_ℂ := (projectToReserve_inner z _).symm
      _ = ⟪R (projectToReserve z), projectToReserve d⟫_ℂ :=
        (positiveReserveKeyAgeOperator_inner h C hU _ _).symm
      _ = ⟪(R (projectToReserve z)).val, d⟫_ℂ := by
        rw [← inner_conj_symm, projectToReserve_inner, inner_conj_symm]
  · apply ContinuousLinearMap.ext
    intro z
    let r := projectToReserve (a := a) (hj := hj) z
    change physicalReserveKeyAgeCut h C hU (positiveReserveKeyAgeOperator h C hU r).val = _
    rw [physicalReserveKeyAgeCut_reserve, positiveReserveKeyAgeOperator_twice]
    rfl

/-- The positive joint physical cut is the orthogonal sum on the completed
released range and the actual unused cutoff store. -/
def physicalPositiveKeyAgeCut : Op x.H :=
  physicalNativeKeyCut a hj hU + physicalReserveKeyAgeCut h C hU

theorem physicalPositiveKeyAgeCut_released (g : LateRange a hj) :
    physicalPositiveKeyAgeCut h C hU (physicalReleased g) = physicalReleased (lateMask hU g) := by
  rw [physicalPositiveKeyAgeCut, add_apply, physicalReserveKeyAgeCut_released, add_zero,
    physicalNativeKeyCut_apply, ambientNativeLateRead_released]

private theorem physicalNativeKeyCut_reserve (t : physicalPositiveReserve a hj) :
    physicalNativeKeyCut a hj hU t.val = 0 := by
  rw [physicalNativeKeyCut_apply, ambientNativeLateRead_reserve]
  have hZero : lateMask hU (0 : LateRange a hj) = 0 := Subtype.ext (map_zero (nativeMask a j hU))
  rw [hZero]
  exact nativePhysicalEmbedding.map_zero

theorem physicalPositiveKeyAgeCut_reserve (r : physicalPositiveReserve a hj) :
    physicalPositiveKeyAgeCut h C hU r.val = (positiveReserveKeyAgeOperator h C hU r).val := by
  rw [physicalPositiveKeyAgeCut, add_apply, physicalNativeKeyCut_reserve hU, zero_add,
    physicalReserveKeyAgeCut_reserve]

theorem physicalPositiveKeyAgeCut_store_ae (r : physicalPositiveReserve a hj) (k : Keys B j) :
    cutoffStoreKeyAgeCoordinates h C (physicalReserveToStore (positiveReserveKeyAgeOperator h C hU r))
      k =ᵐ[lateAgeMeasure B j] fun u => if label B j k u ∈ U then
        cutoffStoreKeyAgeCoordinates h C (physicalReserveToStore r) k u else 0 := by
  exact (congrArg (fun s : cutoffUnusedStore a hj =>
    (cutoffStoreKeyAgeCoordinates h C s k : ℝ → addedKeyFibre a hj k))
    (positiveReserveKeyAgeOperator_store h C hU r)).eventuallyEq.trans
    (cutoffStoreKeyAgeCut_ae h C hU (physicalReserveToStore r) k)

theorem physicalPositiveKeyAgeCut_project : Body.project (physicalPositiveKeyAgeCut h C hU) := by
  let N := physicalNativeKeyCut a hj hU
  let R := physicalReserveKeyAgeCut h C hU
  have hN := physicalNativeKeyCut_project (a := a) (hj := hj) hU
  have hR := physicalReserveKeyAgeCut_project h C hU
  have hNR : N * R = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    let r := positiveReserveKeyAgeOperator h C hU (projectToReserve z)
    change N r.val = 0
    exact physicalNativeKeyCut_reserve hU r
  have hRN : R * N = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    change R (N z) = 0
    rw [show N z = physicalReleased (lateMask hU (ambientNativeLateRead a hj z)) from
      physicalNativeKeyCut_apply hU z]
    exact physicalReserveKeyAgeCut_released h C hU _
  change Body.project (N + R)
  refine ⟨hN.1.add hR.1, ?_⟩
  rw [add_mul, mul_add, mul_add, hN.2, hR.2, hNR, hRN, add_zero, zero_add]

end QG.Scalar.Microscopic.ReleasedClockResolution
