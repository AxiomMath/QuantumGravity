import QG.Scalar.Laboratory.Newton.Probes.NewtonHitExterior
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitOccupation
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitJoin
import QG.Scalar.Integration.LocalTests.RegisteredVisibleHidden

/-! Hidden actions commute with exterior occupation tests on the total count cut. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Scattering QG.Scalar.Microscopic.BandFockProduct QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open private number_project_finiteCount from QG.Scalar.Integration.LocalTests.RegisteredVisibleHidden
open private hit_cut_commutes from QG.Scalar.Laboratory.Newton.Probes.NewtonHitOccupation

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- An exterior action commuting with the total count cuts commutes with the
hidden action on inputs of combined count at most `n`. -/
theorem newton_hit_hidden_commutator_of_join {c : Constants} {V : Set Space3}
    (hV : MeasurableSet V) {n : ℕ} {K R : Op completedHilbert}
    (hK : ActsOnHidden c hV n K) (hCount : ∀ k, Commute R (newtonHitQ k))
    (hJoin : ∀ {w v : completedHilbert.E} (hw : InRegion (base c) (Vᶜ)ᶜ w)
      (hv : InRegion (base c) Vᶜ v),
      ∃ hz : InRegion (base c) Vᶜ (R v), R (join hV.compl hw hv) = join hV.compl hw hz) :
    (K * R - R * K) * newtonHitQ n = 0 := by
  have hSlice {k : ℕ} (hk : k ≤ n) {v w : completedHilbert.E}
      (hv : InRegion (base c) Vᶜ v) (hw : InRegion (base c) V w)
      (hvc : finiteCount (base c) k v) (hwc : finiteCount (base c) (n-k) w) :
      K (R (join hV hv hw)) = R (K (join hV hv hw)) := by
    obtain ⟨hRv, hR⟩ := newton_hit_exterior_join (x := base c) hV R hJoin hv hw
    have hRvc : finiteCount (base c) k (R v) := by
      have h := DFunLike.congr_fun (hCount k).eq v
      change R (newtonHitQ k v) = newtonHitQ k (R v) at h
      change newtonHitQ k (R v) = R v
      rw [← h, show newtonHitQ k v = v from hvc]
    obtain ⟨hKw, hKv⟩ := hK k hk v w hv hw hvc hwc
    obtain ⟨_, hKR⟩ := hK k hk (R v) w hRv hw hRvc hwc
    obtain ⟨_, hRK⟩ := newton_hit_exterior_join (x := base c) hV R hJoin hv hKw
    have hJoined : K (join hV hRv hw) = (join hV hRv hKw : completedHilbert.E) := hKR
    exact (congrArg K hR).trans (hJoined.trans (hRK.symm.trans (congrArg R hKv.symm)))
  rw [sub_mul, sub_eq_zero]
  apply ContinuousLinearMap.ext_on (join_dense (x := base c) hV)
  rintro _ ⟨v, w, hv, hw, rfl⟩
  let left (k : Fin (n+1)) :=
    inRegion_project hv ShellObservable.number (measurableSet_singleton (k.val : ℝ))
  let right (k : Fin (n+1)) :=
    inRegion_project hw ShellObservable.number (S := Iic ((n-k.val : ℕ) : ℝ)) measurableSet_Iic
  let slice (k : Fin (n+1)) : completedHilbert.E := join hV (left k) (right k)
  have hSum : newtonHitQ n (join hV hv hw) = ∑ k, slice k := join_count hV hv hw n
  change K (R (newtonHitQ n (join hV hv hw))) = R (K (newtonHitQ n (join hV hv hw)))
  calc
    _ = ∑ k, K (R (slice k)) :=
      (congrArg (K * R : Op completedHilbert) hSum).trans (map_sum (K * R) slice Finset.univ)
    _ = ∑ k, R (K (slice k)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      exact hSlice (Nat.le_of_lt_succ k.isLt) (left k) (right k)
        (number_project_finiteCount c (measurableSet_singleton _)
          (singleton_subset_iff.mpr (mem_Iic.mpr le_rfl)) v)
        (number_project_finiteCount c measurableSet_Iic Subset.rfl w)
    _ = _ :=
      (map_sum (R * K) slice Finset.univ).symm.trans
        (congrArg (R * K : Op completedHilbert) hSum.symm)

/-- The selected high occupation test commutes on the total cut whenever
its action on the complementary join is available. -/
theorem newton_hit_occupation_tail_hidden_of_join {c : Constants} {V : Set Space3}
    (hV : MeasurableSet V) {d n : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (m : ℕ) {K : Op completedHilbert} (hK : ActsOnHidden c hV n K) :
    let R := 1 - newton_hit_occupation_cut completedSectors e he ho m
    (∀ {w v : completedHilbert.E} (hw : InRegion (base c) (Vᶜ)ᶜ w)
      (hv : InRegion (base c) Vᶜ v),
      ∃ hz : InRegion (base c) Vᶜ (R v), R (join hV.compl hw hv) = join hV.compl hw hz) →
    (K * R - R * K) * newtonHitQ n = 0 := by
  intro R hJoin
  apply newton_hit_hidden_commutator_of_join hV hK _ hJoin
  intro k
  exact (Commute.one_left (newtonHitQ k)).sub_left (hit_cut_commutes e he ho m k)

/-- The selected high occupation test commutes with the hidden action on
the total cut when every selected mode is supported outside the hidden band. -/
theorem newton_hit_occupation_tail_hidden {c : Constants} {V : Set Space3}
    (hV : MeasurableSet V) {d n : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hs : ∀ i, ∀ᵐ k ∂volume, k ∉ Vᶜ → e i k = 0)
    (m : ℕ) {K : Op completedHilbert} (hK : ActsOnHidden c hV n K) :
    let R := 1 - newton_hit_occupation_cut completedSectors e he ho m
    (K * R - R * K) * newtonHitQ n = 0 := by
  intro R
  exact newton_hit_occupation_tail_hidden_of_join hV e he ho m hK (by
    intro w v hw hv
    exact newton_hit_occupation_tail_join hV.compl e he ho hs m hw hv)

end QG.Scalar.Laboratory
