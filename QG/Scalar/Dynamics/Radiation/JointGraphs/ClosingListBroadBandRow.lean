import QG.Scalar.Integration.LocalTests.RegisteredBandStep
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadBandProfile

/-! A consistent hidden row restricts to a bounded operator on each band count cut. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering QG.Scalar.Microscopic.BandFockProduct QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open private bandInclusion from QG.Scalar.Integration.LocalTests.RegisteredNearbyBand
open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private split left right from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.BandFockProduct
open private broad_band_inclusion_region from QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadLiftNorm
open private number_project_finiteCount from QG.Scalar.Integration.LocalTests.RegisteredVisibleHidden

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The total-count cut is contained in the band-count cut at the same threshold. -/
theorem broad_band_total_cut {V : Set Space3} (hV : MeasurableSet V) (n : ℕ) :
    newtonHitQ n * broadBandQ hV n = newtonHitQ n ∧
      broadBandQ hV n * newtonHitQ n = newtonHitQ n := by
  classical
  let N := ShellObservable.number
  let C := relativeEntry_countBandNumber V hV
  let S := Iic (n:ℝ)
  have hS : MeasurableSet S := measurableSet_Iic
  have hFirst : newtonHitQ n * broadBandQ hV n = newtonHitQ n := by
    ext v
    change (N.spectral completedSectors).P S ((C.spectral completedSectors).P S v) =
      (N.spectral completedSectors).P S v
    apply completedSectors.ext
    intro m
    filter_upwards [N.spectral_event completedSectors S hS m ((C.spectral completedSectors).P S v),
      C.spectral_event completedSectors S hS m v,
      N.spectral_event completedSectors S hS m v] with p hNC hC hN
    have hLe : C.value m p ≤ N.value m p := by
      change (∑ i : Fin m, if p i ∈ V then (1:ℝ) else 0) ≤ (m:ℝ)
      calc
        _ ≤ ∑ _ : Fin m, (1:ℝ) := Finset.sum_le_sum fun i _ => by split <;> norm_num
        _ = _ := by simp
    rw [hNC, hN, hC]
    by_cases hn : N.value m p ∈ S
    · have hc : C.value m p ∈ S := hLe.trans hn
      simp only [ite_eq_left hn, ite_eq_left hc]
    · simp only [ite_eq_right hn]
  exact ⟨hFirst, (shell_commute completedSectors C N hS hS).eq.trans hFirst⟩

/-- Restrict the row through `n` to its inside factor, then lift it with
arbitrary exterior spectators on each finite total-count input. -/
theorem broad_band_row {c : Constants} {V : Set Space3} (hV : MeasurableSet V)
    (A : ℕ → Op completedHilbert) (acts : ∀ m, ActsOnHidden c hV m (A m))
    (agree : ∀ m l v, finiteCount (base c) m v → finiteCount (base c) l v → A m v = A l v)
    (n : ℕ) : ∃ K : Op (bandSpace c V), ∀ m,
      bandLift c hV K * broadBandQ hV n * newtonHitQ m =
        A m * (broadBandQ hV n * newtonHitQ m) := by
  have hZero : InRegion (base c) Vᶜ (0 : completedHilbert.E) := by
    intro a
    filter_upwards [wave_zero completedSectors a] with k hk σ hn
    exact (hn (congrFun hk σ)).elim
  have hZeroCount : finiteCount (base c) 0 (0 : completedHilbert.E) := by
    change newtonHitQ 0 0 = 0
    exact map_zero _
  have hInside {w : completedHilbert.E} (hw : InRegion (base c) V w) :
      InRegion (base c) V (A n (newtonHitQ n w)) :=
    (acts n 0 (Nat.zero_le n) 0 _ hZero
      (inRegion_project hw ShellObservable.number measurableSet_Iic) hZeroCount
      (by rw [Nat.sub_zero]; exact newtonHitQ_count c n w)).choose
  let S := sharpOffBand (housingSectors (base c)) Vᶜ
  let U := bandInclusion c V
  let K : Op (bandSpace c V) := ((A n).comp ((newtonHitQ n).comp U)).codRestrict S fun w =>
    (right hV (hInside (broad_band_inclusion_region hV w))).property
  refine ⟨K, fun m => ?_⟩
  let B := broadBandQ hV n
  let J := split (x := base c) hV
  apply ContinuousLinearMap.ext_on (join_dense (x := base c) hV)
  rintro _ ⟨v, w, hv, hw, rfl⟩
  let leftCut (k : Fin (m+1)) :=
    inRegion_project hv ShellObservable.number (measurableSet_singleton (k.val : ℝ))
  let rightCut (k : Fin (m+1)) :=
    inRegion_project hw ShellObservable.number (S := Iic ((m-k.val : ℕ) : ℝ)) measurableSet_Iic
  let slice (k : Fin (m+1)) : completedHilbert.E := join hV (leftCut k) (rightCut k)
  have hSum : newtonHitQ m (join hV hv hw) = ∑ k, slice k := join_count hV hv hw m
  have hEach (k : Fin (m+1)) : bandLift c hV K (B (slice k)) = A m (B (slice k)) := by
    let wCut := newtonHitQ (m-k.val) w
    let hwCut : InRegion (base c) V wCut := rightCut k
    let hz := inRegion_project hwCut ShellObservable.number (measurableSet_Iic (a := (n:ℝ)))
    have hCut : B (slice k) = join hV (leftCut k) hz :=
      newton_hit_count_join hV (leftCut k) hwCut measurableSet_Iic
    have hRightCount : finiteCount (base c) (m-k.val) (newtonHitQ n wCut) := by
      have hComm := (shell_commute completedSectors ShellObservable.number ShellObservable.number
        (measurableSet_Iic (a := ((m-k.val : ℕ) : ℝ))) (measurableSet_Iic (a := (n:ℝ)))).eq
      change newtonHitQ (m-k.val) * newtonHitQ n = newtonHitQ n * newtonHitQ (m-k.val) at hComm
      change (newtonHitQ (m-k.val) * newtonHitQ n) wCut = newtonHitQ n wCut
      rw [hComm]
      exact congrArg (newtonHitQ n) (newtonHitQ_count c (m-k.val) w)
    have hLargeCount : finiteCount (base c) m (newtonHitQ n wCut) := by
      have hProd := DFunLike.congr_fun (newtonHitQ_mul (Nat.sub_le m k.val)).2 (newtonHitQ n wCut)
      change newtonHitQ m (newtonHitQ (m-k.val) (newtonHitQ n wCut)) = _ at hProd
      rwa [show newtonHitQ (m-k.val) (newtonHitQ n wCut) = _ from hRightCount] at hProd
    obtain ⟨hOut, hAction⟩ := acts m k.val (Nat.le_of_lt_succ k.isLt) _ _ (leftCut k) hz
      (number_project_finiteCount c (measurableSet_singleton _)
        (singleton_subset_iff.mpr (mem_Iic.mpr le_rfl)) v) hRightCount
    have hSame := agree n m (newtonHitQ n wCut) (newtonHitQ_count c n wCut) hLargeCount
    have hMapped : K (right hV hz) = right hV hOut := by
      apply Subtype.ext
      change A n (newtonHitQ n (newtonHitQ n wCut)) = A m (newtonHitQ n wCut)
      rw [show newtonHitQ n (newtonHitQ n wCut) = _ from newtonHitQ_count c n wCut]
      exact hSame
    rw [hCut, hAction]
    exact (J.second K (left hV (leftCut k)) (right hV hz)).trans
      (congrArg (J.pair (left hV (leftCut k))) hMapped)
  change bandLift c hV K (B (newtonHitQ m (join hV hv hw))) =
    A m (B (newtonHitQ m (join hV hv hw)))
  rw [hSum, map_sum B, map_sum (bandLift c hV K), map_sum (A m)]
  exact Finset.sum_congr rfl fun k _ => hEach k

end QG.Scalar.Dynamics.Radiation
