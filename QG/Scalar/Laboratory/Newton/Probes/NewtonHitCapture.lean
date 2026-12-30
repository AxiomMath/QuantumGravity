import QG.Scalar.Laboratory.Newton.Probes.NewtonHitOrdered
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitJoin
import QG.Scalar.Integration.LocalTests.RegisteredHitBand
import QG.Scalar.Integration.LocalTests.RegisteredVisibleCount

/-! Capture of the high selected occupation with arbitrary spectators. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Laboratory

open ScalarModel Witness Boson QG.Scalar.Microscopic.BandFockProduct
open QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open private split left right from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.BandFockProduct
open private hit_cut_commutes from QG.Scalar.Laboratory.Newton.Probes.NewtonHitOccupation

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- A selected occupation tail that acts only on the inside factor is fixed
by the corresponding lifted hit projection on each total count cut. -/
theorem newton_hit_capture_of_join (c : Constants) {V : Set Space3} (hV : MeasurableSet V)
    {d : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0) (m : ℕ) :
    let R := 1 - newton_hit_occupation_cut completedSectors e he ho 15
    (∀ {u w : completedHilbert.E} (hu : InRegion (base c) Vᶜ u)
      (hw : InRegion (base c) V w),
      ∃ hz : InRegion (base c) V (R w), R (join hV hu hw) = join hV hu hz) →
    hitProjection c hV m (fun i => newtonHitPosition (e i)) * R * newtonHitQ m =
      R * newtonHitQ m := by
  intro R hJoin
  let E := fun i => newtonHitPosition (e i)
  let P := hitProjection c hV m E
  let B := hitBand c V m E
  let : CompleteSpace B := (hitBand_closed c V m E).completeSpace_coe
  have hComm : R * newtonHitQ m = newtonHitQ m * R := by
    change (1 - newton_hit_occupation_cut completedSectors e he ho 15) * newtonHitQ m =
      newtonHitQ m * (1 - newton_hit_occupation_cut completedSectors e he ho 15)
    rw [sub_mul, mul_sub, one_mul, mul_one, (hit_cut_commutes e he ho 15 m).eq]
  have hFixed {u w : completedHilbert.E} (hu : InRegion (base c) Vᶜ u)
      (hw : InRegion (base c) V w) (hwCount : newtonHitQ m w = w) :
      P (R (join hV hu hw)) = R (join hV hu hw) := by
    obtain ⟨hz, hJoined⟩ := hJoin hu hw
    let z : (bandSpace c V).E := right hV hz
    have hzMem : z ∈ B := by
      change newtonHitQ m (R w) = R w ∧
        ∀ n ≤ m, hitCoordMap (base c) n (R w) ∈ hitOccupied E n
      refine ⟨(DFunLike.congr_fun hComm w).symm.trans (congrArg R hwCount), fun n _ => ?_⟩
      exact newton_hit_ordered_occupation c n e he ho w
    have hzFixed : B.starProjection z = z := B.starProjection_eq_self_iff.mpr hzMem
    rw [hJoined]
    let J := split (x := base c) hV
    change J.right.pull B.starProjection (J.pair (left hV hu) z) = J.pair (left hV hu) z
    exact (J.second B.starProjection (left hV hu) z).trans
      (congrArg (J.pair (left hV hu)) hzFixed)
  apply ContinuousLinearMap.ext_on (join_dense (x := base c) hV)
  rintro _ ⟨u, w, hu, hw, rfl⟩
  let Q := newtonHitQ m
  let huCut (k : Fin (m+1)) :=
    inRegion_project hu ShellObservable.number (measurableSet_singleton (k.val : ℝ))
  let hwCut (k : Fin (m+1)) :=
    inRegion_project hw ShellObservable.number (S := Iic ((m-k.val : ℕ) : ℝ)) measurableSet_Iic
  let piece (k : Fin (m+1)) : completedHilbert.E := join hV (huCut k) (hwCut k)
  have hSum : Q (join hV hu hw) = ∑ k, piece k := join_count hV hu hw m
  change P (R (Q (join hV hu hw))) = R (Q (join hV hu hw))
  rw [hSum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hwCount : newtonHitQ m (newtonHitQ (m-k.val) w) = newtonHitQ (m-k.val) w :=
    DFunLike.congr_fun (newtonHitQ_mul (Nat.sub_le m k.val)).2 w
  exact hFixed (huCut k) (hwCut k) hwCount

/-- The lifted hit projection fixes the high occupation of the selected
band-supported amplitudes on every total count cut. -/
theorem newton_hit_capture (c : Constants) {V : Set Space3} (hV : MeasurableSet V)
    {d : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hs : ∀ i, ∀ᵐ k ∂volume, k ∉ V → e i k = 0) (m : ℕ) :
    let R := 1 - newton_hit_occupation_cut completedSectors e he ho 15
    hitProjection c hV m (fun i => newtonHitPosition (e i)) * R * newtonHitQ m =
      R * newtonHitQ m :=
  newton_hit_capture_of_join c hV e he ho m
    (fun hu hw => newton_hit_occupation_tail_join (c := c) hV e he ho hs 15 hu hw)

end QG.Scalar.Laboratory
