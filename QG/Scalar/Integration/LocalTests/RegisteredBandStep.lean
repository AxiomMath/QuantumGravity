import QG.Scalar.Integration.LocalTests.RegisteredVisibleHidden

/-! Count increase for an operator acting on the hidden factor of a regional join. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel Boson Scattering QG.Scalar.Microscopic.BandFockProduct
open Canonical.BodyPlacement (Supported)
open Scattering.RadialRegistration (base)
open private number_project_finiteCount from QG.Scalar.Integration.LocalTests.RegisteredVisibleHidden

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {c : Constants} {V : Set Space3} {v w : (base c).H.E}

private theorem finiteCount_support {N : ℕ} (h : finiteCount (base c) N v) :
    Supported (base c) v (fun m _ _ => m ≤ N) := by
  intro m
  by_cases hm : m ≤ N
  · exact Eventually.of_forall fun _ _ _ => hm
  · filter_upwards [(finiteCount_iff (x := base c) N v).mp h m (lt_of_not_ge hm)]
      with k hk σ hn
    exact (hn (congrFun hk σ)).elim

private theorem join_finiteCount (hV : MeasurableSet V) (hv : InRegion (base c) Vᶜ v)
    (hw : InRegion (base c) V w) {a b : ℕ}
    (ha : finiteCount (base c) a v) (hb : finiteCount (base c) b w) :
    finiteCount (base c) (a+b) (join hV hv hw) := by
  apply (finiteCount_iff (x := base c) (a+b) _).mpr
  intro m hm
  filter_upwards [join_support hV hv hw (finiteCount_support ha) (finiteCount_support hb) m]
    with k hk
  funext σ
  by_contra hNonzero
  obtain ⟨p, q, e, hp, hq⟩ := hk σ hNonzero
  have hSize : p+q = m := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr e
  omega

/-- Raising the hidden count bound by one raises the total count bound by one
on the corresponding inputs of the completed field. -/
theorem band_step (hV : MeasurableSet V) (n : ℕ) (T : Op completedHilbert)
    (hT : ActsOnHidden c hV n T)
    (hStep : ∀ (k : ℕ), k ≤ n → ∀ w : (base c).H.E, InRegion (base c) V w →
      finiteCount (base c) k w → finiteCount (base c) (k+1) (T w)) :
    ∀ v : (base c).H.E, finiteCount (base c) n v → finiteCount (base c) (n+1) (T v) := by
  let P : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
  let Q : Op completedHilbert := (base c).F.number.P (Iic ((n+1 : ℕ) : ℝ))
  have hEq : Q.comp (T.comp P) = T.comp P := by
    apply ContinuousLinearMap.ext_on (join_dense (x := base c) hV)
    rintro _ ⟨v, w, hv, hw, rfl⟩
    let A := ShellObservable.number
    let hExact (k : Fin (n+1)) : MeasurableSet ({(k.val : ℝ)} : Set ℝ) :=
      measurableSet_singleton _
    let hThrough (k : Fin (n+1)) : MeasurableSet (Iic ((n-k.val : ℕ) : ℝ)) :=
      measurableSet_Iic
    let hLeft (k : Fin (n+1)) := inRegion_project hv A (hExact k)
    let hRight (k : Fin (n+1)) := inRegion_project hw A (hThrough k)
    let term (k : Fin (n+1)) : completedHilbert.E := join hV (hLeft k) (hRight k)
    have hEach (k : Fin (n+1)) : Q (T (term k)) = T (term k) := by
      have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
      have hLeftCount := number_project_finiteCount c (hExact k)
        (singleton_subset_iff.mpr (mem_Iic.mpr le_rfl)) v
      have hRightCount := number_project_finiteCount c (hThrough k) Subset.rfl w
      obtain ⟨hz, hJoin⟩ := hT k.val hk _ _ (hLeft k) (hRight k) hLeftCount hRightCount
      have hNext := hStep (n-k.val) (Nat.sub_le _ _) _ (hRight k) hRightCount
      have hCount := join_finiteCount hV (hLeft k) hz hLeftCount hNext
      have hBound : k.val + (n-k.val+1) = n+1 := by omega
      rw [hBound] at hCount
      change Q (T (join hV (hLeft k) (hRight k))) = T (join hV (hLeft k) (hRight k))
      rw [hJoin]
      exact hCount
    have hSum : P (join hV hv hw) = ∑ k, term k := join_count hV hv hw n
    change Q (T (P (join hV hv hw))) = T (P (join hV hv hw))
    rw [hSum, map_sum T, map_sum Q]
    exact Finset.sum_congr rfl fun k _ => hEach k
  intro v hv
  have hResult := DFunLike.congr_fun hEq v
  change Q (T (P v)) = T (P v) at hResult
  have hFix : P v = v := hv
  rw [hFix] at hResult
  exact hResult


end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
