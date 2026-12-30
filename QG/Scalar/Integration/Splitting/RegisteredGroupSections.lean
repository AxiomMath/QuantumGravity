import QG.Scalar.Integration.Splitting.RegisteredGroupLegs
import QG.Scalar.Integration.Splitting.RegisteredGroupFibre
import QG.Scalar.Integration.Splitting.RegisteredGroupSpectators

/-! The spectator disintegration of a row preserving both labelled cuts. -/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Boson.Removal Fields
open ScalarConversion (spectatorFibres)
open QG.Scalar.Binding.BindingSourceFubini (indicatorL2 indicatorL2_ae)
open private spectatorFibres_ae from QG.Scalar.Integration.Splitting.RegisteredSpeciesSpectators

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

private theorem groupLegCut_sections (c : Constants) {d n : ℕ}
    {B : Set Space3} {S : Set (Modes n)} (hB : MeasurableSet B) (hS : MeasurableSet S)
    (u : Lp ℂ 2 (dm (d+n))) :
    ∀ᵐ z ∂dm n, spectatorFibres d n (hardModeCut (groupLegEvent_measurable c d hB hS) u) z =
      S.indicator (fun z => groupSpatialCut c d hB (spectatorFibres d n u z)) z := by
  let v := hardModeCut (groupLegEvent_measurable c d hB hS) u
  have hJoin := (join_preserving d n).comp (Measure.measurePreserving_swap (μ := dm n) (ν := dm d))
  have hMask := Measure.ae_ae_of_ae_prod
    (hJoin.quasiMeasurePreserving.ae (hardModeCut_ae (groupLegEvent_measurable c d hB hS) u))
  filter_upwards [spectatorFibres_ae v, spectatorFibres_ae u, hMask] with z hv hu hm
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz]
    apply Lp.ext
    filter_upwards [hv, hu, hm, hardModeCut_ae (groupSpatialEvent_measurable c d hB)
      (spectatorFibres d n u z)] with p hv' hu' hm' hc
    change v (Removal.join p z) = (groupLegEvent c d B S).indicator u (Removal.join p z) at hm'
    change groupSpatialCut c d hB (spectatorFibres d n u z) p =
      (groupSpatialEvent c d B).indicator (spectatorFibres d n u z) p at hc
    have he : Removal.join p z ∈ groupLegEvent c d B S ↔ p ∈ groupSpatialEvent c d B := by
      rw [groupLegEvent_join, and_iff_left hz]
      rfl
    rw [hv', hm', hc]
    by_cases hp : p ∈ groupSpatialEvent c d B
    · rw [indicator_of_mem hp, indicator_of_mem (he.mpr hp), hu']
    · rw [indicator_of_notMem hp, indicator_of_notMem (mt he.mp hp)]
  · rw [indicator_of_notMem hz]
    apply Lp.ext
    filter_upwards [hv, hm, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := dm d)] with p hv' hm' hzero
    change v (Removal.join p z) = (groupLegEvent c d B S).indicator u (Removal.join p z) at hm'
    have he : Removal.join p z ∉ groupLegEvent c d B S :=
      fun he => hz ((groupLegEvent_join c B S p z).mp he).2
    rw [hv', hm', indicator_of_notMem he, hzero, Pi.zero_apply]

private theorem groupSpatialCut_univ (c : Constants) (d : ℕ) (u : Lp ℂ 2 (dm d)) :
    groupSpatialCut c d (B := univ) MeasurableSet.univ u = u := by
  apply Lp.ext
  filter_upwards [hardModeCut_ae (groupSpatialEvent_measurable c d (B := univ) MeasurableSet.univ)
    u] with p hp
  exact hp.trans (indicator_of_mem (show p ∈ groupSpatialEvent c d univ from mem_univ _) _)

/-- Separate the spectator fibres while retaining each fixed spatial cut almost everywhere. -/
private theorem groupLeg_sections_ae (c : Constants) {a b n : ℕ}
    (T : Lp ℂ 2 (dm (a+n)) →L[ℂ] Lp ℂ 2 (dm (b+n))) (hT : GroupLegCuts c T) :
    ∃ A : Modes n → Lp ℂ 2 (dm a) →L[ℂ] Lp ℂ 2 (dm b),
      (∀ u, ∀ᵐ z ∂dm n, spectatorFibres b n (T u) z = A z (spectatorFibres a n u z)) ∧
      ∀ (B : Set Space3) (hB : MeasurableSet B), ∀ᵐ z ∂dm n, ∀ u,
        A z (groupSpatialCut c a hB u) = groupSpatialCut c b hB (A z u) := by
  let : IsSeparable (dm a) := isSeparable_of_sigmaFinite _
  let : IsSeparable (dm b) := isSeparable_of_sigmaFinite _
  let J := spectatorFibres a n
  let K := spectatorFibres b n
  let R := K.toLinearIsometry.toContinuousLinearMap.comp
    (T.comp J.symm.toLinearIsometry.toContinuousLinearMap)
  have hLocal (S : Set (Modes n)) (hS : MeasurableSet S) (f : Lp (Lp ℂ 2 (dm a)) 2 (dm n)) :
      R (indicatorL2 hS f) = indicatorL2 hS (R f) := by
    obtain ⟨u, rfl⟩ := J.surjective f
    let V (d : ℕ) := hardModeCut (groupLegEvent_measurable c d MeasurableSet.univ hS)
    have hCut (d : ℕ) (v : Lp ℂ 2 (dm (d+n))) :
        spectatorFibres d n (V d v) = indicatorL2 hS (spectatorFibres d n v) := by
      apply Lp.ext
      filter_upwards [groupLegCut_sections c MeasurableSet.univ hS v,
        indicatorL2_ae hS (spectatorFibres d n v)] with z h₁ h₂
      rw [h₁, h₂]
      simp only [groupSpatialCut_univ]
    have hRow (v : Lp ℂ 2 (dm (a+n))) : R (J v) = K (T v) := by
      change K (T (J.symm (J v))) = _
      rw [J.symm_apply_apply]
    change R (indicatorL2 hS (spectatorFibres a n u)) = indicatorL2 hS (R (J u))
    rw [hRow u, ← hCut a u, ← hCut b (T u)]
    change R (J (V a u)) = K (V b (T u))
    rw [hRow]
    exact congrArg K (hT univ S MeasurableSet.univ hS u)
  obtain ⟨A, _, hA⟩ := group_disintegrate R hLocal
  have hRead (u : Lp ℂ 2 (dm (a+n))) :
      ∀ᵐ z ∂dm n, K (T u) z = A z (J u z) := by
    have h := hA (J u)
    change ∀ᵐ z ∂dm n, K (T (J.symm (J u))) z = A z (J u z) at h
    rwa [J.symm_apply_apply] at h
  refine ⟨A, hRead, ?_⟩
  intro B hB
  let C : Set (Modes n) := univ
  let V (d : ℕ) :=
    hardModeCut (groupLegEvent_measurable c d hB (show MeasurableSet C from MeasurableSet.univ))
  have hCut (d : ℕ) (v : Lp ℂ 2 (dm (d+n))) :
      ∀ᵐ z ∂dm n, spectatorFibres d n (V d v) z = groupSpatialCut c d hB (spectatorFibres d n v z) := by
    simpa only [V, C, indicator_univ] using
      groupLegCut_sections c hB (MeasurableSet.univ : MeasurableSet (univ : Set (Modes n))) v
  have hComm (f : Lp (Lp ℂ 2 (dm a)) 2 (dm n)) : ∀ᵐ z ∂dm n,
      A z (groupSpatialCut c a hB (f z)) = groupSpatialCut c b hB (A z (f z)) := by
    obtain ⟨u, rfl⟩ := J.surjective f
    filter_upwards [hRead (V a u), hRead u, hCut a u, hCut b (T u)] with z hIn hOut h₁ h₂
    change J (V a u) z = groupSpatialCut c a hB (J u z) at h₁
    change K (V b (T u)) z = groupSpatialCut c b hB (K (T u) z) at h₂
    have he : T (V a u) = V b (T u) := hT B C hB MeasurableSet.univ u
    rw [he, h₁, h₂, hOut] at hIn
    exact hIn.symm
  let ν := dm n
  let E := Lp ℂ 2 (dm a)
  have hTest (j m : ℕ) : ∀ᵐ z ∂ν, z ∈ spanningSets ν j →
      A z (groupSpatialCut c a hB (denseSeq E m)) =
        groupSpatialCut c b hB (A z (denseSeq E m)) := by
    let hs := measurableSet_spanningSets ν j
    let hFin := (measure_spanningSets_lt_top ν j).ne
    let f := indicatorConstLp 2 hs hFin (denseSeq E m)
    filter_upwards [hComm f, indicatorConstLp_coeFn_mem (p := 2) (hs := hs) (hμs := hFin)
      (c := denseSeq E m)] with z hz hf hMem
    rwa [hf hMem] at hz
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (hTest j)] with z hz u
  refine (denseRange_denseSeq E).induction_on u
    (isClosed_eq ((A z).continuous.comp (groupSpatialCut c a hB).continuous)
      ((groupSpatialCut c b hB).continuous.comp (A z).continuous)) ?_
  intro m
  exact hz (spanningSetsIndex ν z) m (mem_spanningSetsIndex ν z)

end QG.Scalar.Integration.RegisteredSplitting
