import QG.Scalar.Fields.Newton.Profiles.NewtonHiddenCore
import QG.Scalar.Integration.LocalTests.RegisteredBandPosition
import QG.Scalar.Integration.LocalTests.RegisteredNearbyBand
import QG.Scalar.Integration.LocalTests.RegisteredVisibleHidden
import QG.Scalar.Scattering.Collision.Generators.CoreDense

/-! Recovery of the hidden tensor action from exact-count matrix elements. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Microscopic.BandFockProduct
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)

open private bandInclusion from QG.Scalar.Integration.LocalTests.RegisteredNearbyBand
open private number_singleton_wave number_iic_wave from QG.Scalar.Integration.LocalTests.RegisteredVisibleCount
open private split_exp vac_region vacuum_left from QG.Scalar.Integration.LocalTests.RegisteredBandLift
open private split left right from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.BandFockProduct
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private abbrev hiddenNumber : Spectrum completedHilbert :=
  ShellObservable.number.spectral completedSectors

private theorem hiddenCount_singleton_fix (k : ℕ) (u : completedHilbert.E) :
    hiddenNumber.P {(k : ℝ)} (hiddenNumber.P {(k : ℝ)} u) = hiddenNumber.P {(k : ℝ)} u := by
  change (hiddenNumber.P {(k : ℝ)} * hiddenNumber.P {(k : ℝ)}) u = _
  rw [← hiddenNumber.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), inter_self]

private theorem hiddenCount_prefix_sum (k : ℕ) (u : completedHilbert.E) :
    hiddenNumber.P (Iic (k : ℝ)) u = ∑ j : Fin (k+1), hiddenNumber.P {(j.val : ℝ)} u := by
  apply completedSectors.ext
  intro m
  filter_upwards [number_iic_wave u m k, Fields.wave_sum completedSectors Finset.univ
    (fun j : Fin (k+1) => hiddenNumber.P {(j.val : ℝ)} u) m,
    ae_all_iff.mpr fun j : Fin (k+1) => number_singleton_wave u m j.val]
    with q hCut hSum hEach
  rw [hCut, hSum]
  simp only [Finset.sum_apply, hEach]
  by_cases hm : m ≤ k
  · let j : Fin (k+1) := ⟨m, Nat.lt_succ_of_le hm⟩
    rw [ite_eq_left hm, Finset.sum_eq_single j]
    · simp [j]
    · intro i _ hi
      exact ite_eq_right (fun h => hi (Fin.ext h.symm))
    · simp
  · rw [ite_eq_right hm]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : m ≠ j.val := fun h => hm (h.trans_le (Nat.le_of_lt_succ j.isLt))
    exact ite_eq_right hj

private theorem hiddenCount_vacuum {c : Constants} :
    hiddenNumber.P {((0 : ℕ) : ℝ)} ((base c).F.expVec 0) = (base c).F.expVec 0 := by
  apply completedSectors.ext
  intro m
  let w := (base c).F.expVec 0
  by_cases hm : m = 0
  · filter_upwards [number_singleton_wave w m 0] with q hq
    exact hq.trans (ite_eq_left hm)
  · filter_upwards [number_singleton_wave w m 0, vacuum_positive (base c).F hm] with q hq hz
    exact (hq.trans (ite_eq_right hm)).trans hz.symm

/-- Exact exterior-count pairing on the left determines the hidden action on
every joined input whose two count bounds fit within the given cutoff. -/
theorem NewtonHiddenExact.acts {c : Constants} {V : Set Space3}
    {hV : MeasurableSet V} {n : ℕ} {T : Op completedHilbert}
    (h : NewtonHiddenExact c hV n T) : ActsOnHidden c hV n T := by
  let J := bandInclusion c V
  let K : Op (bandSpace c V) := J.adjoint.comp (T.comp J)
  let L := bandLift c hV K
  have hPair {v z : (base c).H.E} (hv : InRegion (base c) V v) (hz : InRegion (base c) V z) :
      ⟪v, L z⟫_ℂ = ⟪v, T z⟫_ℂ := by
    let a := K (right hV hz)
    have ha : InRegion (base c) V (J a) :=
      InRegion.mono (base c) (inRegion_of_offBand (c := c) hV.compl a.property) (by simp)
    have hJoin : L (join hV (vac_region c Vᶜ) hz) =
        join hV (vac_region c Vᶜ) ha :=
      (split (x := base c) hV).second K (left hV (vac_region c Vᶜ)) (right hV hz)
    rw [vacuum_left hV hz, vacuum_left hV ha] at hJoin
    rw [hJoin]
    change ⟪right hV hv, J.adjoint (T z)⟫_ℂ = _
    exact J.adjoint_inner_right (right hV hv) (T z)
  have hExact {w z : (base c).H.E} (hw : InRegion (base c) Vᶜ w) (hz : InRegion (base c) V z)
      {l : ℕ} (hl : hiddenNumber.P {(l : ℝ)} w = w) (hlN : l ≤ n)
      (hzN : finiteCount (base c) (n-l) z) :
      T (join hV hw hz) = L (join hV hw hz) := by
    obtain ⟨ha, hApply⟩ := bandLift_join hV K hw hz
    apply eq_of_coherent (x := base c)
    intro f hf
    obtain ⟨hu, hv, hSplit⟩ := split_exp c hV hf
    rw [hSplit]
    let a : (base c).H.E := join hV hu hv
    let y : (base c).H.E := join hV hw hz
    let P (m : ℕ) := hiddenNumber.P (Iic (m : ℝ))
    have hCut (m : ℕ) : ⟪P m a, T y⟫_ℂ = ⟪P m a, L y⟫_ℂ := by
      let hu' (j : Fin (m+1)) :=
        inRegion_project hu ShellObservable.number (measurableSet_singleton (j.val : ℝ))
      let hv' (j : Fin (m+1)) := inRegion_project hv ShellObservable.number
        (S := Iic ((m-j.val : ℕ) : ℝ)) measurableSet_Iic
      let piece (j : Fin (m+1)) : completedHilbert.E := join hV (hu' j) (hv' j)
      have hSlice : P m a = ∑ j, piece j := join_count hV hu hv m
      rw [hSlice, sum_inner, sum_inner]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := hiddenCount_singleton_fix j.val ((base c).F.expVec (Vᶜ.indicator f))
      refine (h (hu' j) (hv' j) hw hz hj hl hlN hzN).trans ?_
      change _ = ⟪piece j, L (join hV hw hz)⟫_ℂ
      rw [show L (join hV hw hz) = join hV hw ha from hApply]
      exact ((join_inner hV (hu' j) (hv' j) hw ha).trans
        (congrArg (_ * ·) (hPair (hv' j) hz))).symm
    have hLim : Tendsto (fun m => P m a) atTop (𝓝 a) := spectrum_Iic_tendsto hiddenNumber a
    exact tendsto_nhds_unique ((hLim.inner (𝕜 := ℂ) tendsto_const_nhds).congr hCut)
      (hLim.inner tendsto_const_nhds)
  intro k hk v w hv hw hvCount hwCount
  have hwN : finiteCount (base c) n w := finiteCount_mono (Nat.sub_le _ _) hwCount
  have hInside : T w = L w := by
    have hh := hExact (vac_region c Vᶜ) hw hiddenCount_vacuum (Nat.zero_le n)
      (by simpa only [Nat.sub_zero] using hwN)
    simpa only [vacuum_left hV hw] using hh
  let vSlice (j : Fin (k+1)) := hiddenNumber.P {(j.val : ℝ)} v
  let hvSlice (j : Fin (k+1)) :=
    inRegion_project hv ShellObservable.number (measurableSet_singleton (j.val : ℝ))
  have hSum : ∑ j, vSlice j = v := (hiddenCount_prefix_sum k v).symm.trans hvCount
  let piece (j : Fin (k+1)) : completedHilbert.E := join hV (hvSlice j) hw
  have hJoinSum : join hV hv hw = ∑ j, piece j :=
    join_sum_left hV hv hw vSlice hvSlice hSum
  have hEq : T (join hV hv hw) = L (join hV hv hw) := by
    rw [hJoinSum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := Nat.le_of_lt_succ j.isLt
    exact hExact (hvSlice j) hw (hiddenCount_singleton_fix j.val v) (hj.trans hk)
      (finiteCount_mono (Nat.sub_le_sub_left hj n) hwCount)
  obtain ⟨hz, hJoin⟩ := bandLift_join hV K hv hw
  rw [hInside]
  exact ⟨hz, hEq.trans hJoin⟩

end QG.Scalar.Fields
