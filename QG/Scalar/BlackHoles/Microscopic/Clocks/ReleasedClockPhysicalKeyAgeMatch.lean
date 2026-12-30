import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockPhysicalKeyAge
import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockPackedReserve

/-! The full positive extension intertwines the actual key–age projection. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition

namespace QG.Scalar.Microscopic.ReleasedClockResolution

open ClockAnalysisDilation (ClockLabel Keys label)
open private KeyConjugations from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockStoreKeyAge

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}
  {j : ℕ} {hj : B.clock.s.floor ≤ j} {U : Set ClockLabel}
  [SFinite (a.released.placement (r j)).labelMeasure]
  (code : NativeCode a j) (hKeys : NativeKeySupport a hj)
  (h : AddedTransverseKeySupport a hj) (C : KeyConjugations a hj)

/-- The reserve match uses the original unused-store key–age coordinates. -/
def physicalStoreReserveModels (packed : Keys B j → Hilbert)
    (packedChart : packedPositiveReserve code hKeys ≃ₗᵢ[ℂ] ReserveKeyAgeBundle B j packed) :
    ReserveFibreModels code hKeys where
  packed := packed
  stored := addedKeyHilbert a hj
  packedChart := packedChart
  storeChart := cutoffStoreKeyAgeCoordinates h C

variable {packed : Keys B j → Hilbert}
  (P : packedPositiveReserve code hKeys ≃ₗᵢ[ℂ] ReserveKeyAgeBundle B j packed)
  (V : ∀ k, (packed k).E ≃ₗᵢ[ℂ] addedKeyFibre a hj k)
  (hU : MeasurableSet U)

/-- A supplied packed read on the original keys and age measure intertwines
with the actual cutoff-store indicator along the supplied fibre unitaries. -/
theorem cutoffReserveMatch_physicalKeyAge
    (hPacked : ∀ (r : packedPositiveReserve code hKeys) (k : Keys B j),
      P (packedReserveKeyAgeCut code hKeys hU r) k =ᵐ[lateAgeMeasure B j]
      fun u => if label B j k u ∈ U then P r k u else 0)
    (r : packedPositiveReserve code hKeys) :
    cutoffReserveMatch code hKeys (physicalStoreReserveModels code hKeys h C packed P) V
      (packedReserveKeyAgeCut code hKeys hU r) =
    cutoffStoreKeyAgeCut h hU
      (cutoffReserveMatch code hKeys (physicalStoreReserveModels code hKeys h C packed P) V r) := by
  let M : ReserveFibreModels code hKeys := physicalStoreReserveModels code hKeys h C packed P
  let W : packedPositiveReserve code hKeys ≃ₗᵢ[ℂ] cutoffUnusedStore a hj :=
    cutoffReserveMatch code hKeys M V
  let D := cutoffStoreKeyAgeCoordinates h C
  let t := packedReserveKeyAgeCut code hKeys hU r
  change W t = cutoffStoreKeyAgeCut h hU (W r)
  have read (q : packedPositiveReserve code hKeys) (k : Keys B j) :
      D (W q) k =ᵐ[lateAgeMeasure B j] fun u => V k (P q k u) :=
    cutoffReserveMatch_read_ae code hKeys M V q k
  let _ : ∀ k : Keys B j, NormedAddCommGroup (Lp (addedKeyFibre a hj k) 2 (lateAgeMeasure B j)) :=
    fun k => inferInstance
  let _ : NormedAddCommGroup (StoreKeyAgeBundle a hj) :=
    lp.normedAddCommGroup (E := fun k : Keys B j => Lp (addedKeyFibre a hj k) 2 (lateAgeMeasure B j))
      (p := 2)
  have pointwise (k : Keys B j) :
      D (W t) k =ᵐ[lateAgeMeasure B j] D (cutoffStoreKeyAgeCut h hU (W r)) k := by
    filter_upwards [read t k, read r k, hPacked r k, cutoffStoreKeyAgeCut_ae h C hU (W r) k]
      with u ht hr hp hs
    change D (W t) k u = D (cutoffStoreKeyAgeCut h hU (W r)) k u
    by_cases hu : label B j k u ∈ U
    · have hp' : P t k u = P r k u := hp.trans (ite_eq_left hu)
      have hs' : D (cutoffStoreKeyAgeCut h hU (W r)) k u = D (W r) k u :=
        hs.trans (ite_eq_left hu)
      exact ht.trans ((congrArg (V k) hp').trans (hr.symm.trans hs'.symm))
    · have hp' : P t k u = 0 := hp.trans (ite_eq_right hu)
      have hs' : D (cutoffStoreKeyAgeCut h hU (W r)) k u = 0 := hs.trans (ite_eq_right hu)
      exact ht.trans ((congrArg (V k) hp').trans ((V k).map_zero.trans hs'.symm))
  apply D.toEquiv.injective
  exact lp.ext (f := D (W t)) (g := D (cutoffStoreKeyAgeCut h hU (W r)))
    (funext fun k => Lp.ext (f := D (W t) k) (g := D (cutoffStoreKeyAgeCut h hU (W r)) k)
      (pointwise k))

/-- The full positive extension intertwines the same event on the
packed coefficients with the ambient physical joint key–age projection. -/
theorem positiveExtension_physicalKeyAgeCut
    (hPacked : ∀ (r : packedPositiveReserve code hKeys) (k : Keys B j),
      P (packedReserveKeyAgeCut code hKeys hU r) k =ᵐ[lateAgeMeasure B j]
      fun u => if label B j k u ∈ U then P r k u else 0)
    (b : PackedPositive B j) :
    let M := physicalStoreReserveModels code hKeys h C packed P
    let W := reserveFillOfFibreModels code hKeys M V
    (positiveExtension code hKeys W (positiveKeyAgeCut hU b)).val =
      physicalPositiveKeyAgeCut h C hU (positiveExtension code hKeys W b).val := by
  intro M W
  refine positiveExtension_keyAgeCut code hKeys W hU (physicalPositiveKeyAgeCut h C hU)
    (physicalPositiveKeyAgeCut_released h C hU) ?_ b
  intro r
  let t := packedReserveKeyAgeCut code hKeys hU r
  let S := physicalReserveToStore (a := a) (hj := hj)
  let R : packedPositiveReserve code hKeys ≃ₗᵢ[ℂ] cutoffUnusedStore a hj :=
    cutoffReserveMatch code hKeys M V
  let A := positiveReserveKeyAgeOperator h C hU
  have hRead (q : packedPositiveReserve code hKeys) : S (W q) = R q :=
    S.apply_symm_apply (R q)
  have hAction : W t = A (W r) := by
    apply S.injective
    calc
      S (W t) = R t := hRead t
      _ = cutoffStoreKeyAgeCut h hU (R r) :=
        cutoffReserveMatch_physicalKeyAge code hKeys h C P V hU hPacked r
      _ = cutoffStoreKeyAgeCut h hU (S (W r)) :=
        congrArg (cutoffStoreKeyAgeCut h hU) (hRead r).symm
      _ = S (A (W r)) := (positiveReserveKeyAgeOperator_store h C hU (W r)).symm
  have hPackedCut : positiveKeyAgeCut hU ⟨r.val, r.property.1⟩ = ⟨t.val, t.property.1⟩ :=
    Subtype.ext rfl
  calc
    _ = (positiveExtension code hKeys W ⟨t.val, t.property.1⟩).val :=
      congrArg (fun q : PackedPositive B j => (positiveExtension code hKeys W q).val) hPackedCut
    _ = (W t).val :=
      congrArg (fun q : PhysicalPositive B j => q.val) (positiveExtension_reserve code hKeys W t)
    _ = (A (W r)).val := congrArg (fun q : physicalPositiveReserve a hj => q.val) hAction
    _ = _ := (physicalPositiveKeyAgeCut_reserve h C hU (W r)).symm

end QG.Scalar.Microscopic.ReleasedClockResolution
