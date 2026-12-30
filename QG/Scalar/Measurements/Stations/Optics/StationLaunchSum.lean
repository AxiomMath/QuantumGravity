import QG.Scalar.Measurements.Stations.Optics.StationLaunchSumJets
import QG.Scalar.Measurements.NullFaces.Flux.SourceZeroPair
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

/-! A literal finite real sum of compact station launches. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.Boson QG.Canonical.Null QG.Canonical.StationPlacement
open private wardBackground_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardMatchedReads
open private dilate_add_amp dilate_smul_amp dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b L t σ : ℝ} {z : Label} {D : Diamond e b z} {S : History → Tangent}

/-- The supplied source is the witness whose locus enters disjointness. -/
def StationLaunchWitness (U : CompactAxis D S L t σ) (J : Source) : Prop :=
  ∃ f, completeIn D J ∧ Amplitude f ∧ initialDual D J f ∧
    U.axis =ᵐ[volume] dilate L ((S [(z,t)]).direct f) ∧
    ∃ R V, Green c D.g D.field D.slab J R true ∧ Green c D.g D.field D.slab J V false ∧
      ∀ u ∈ Icc (t-σ) (t+σ), sliceJets (V-R) u (U.footprint u)

/-- The clearance used by the writer, on the literal union envelope. -/
def StationLaunchClearance (U : CompactAxis D S L t σ) : Prop :=
  ∃ ε > (0 : ℝ), ∀ u ∈ Icc (t-σ) (t+σ), u ∈ D.slab ∧
    ∀ y ∈ U.footprint u, Metric.ball (u,y) ε ⊆ D.domain

private theorem launch_direct_sum {ι : Type*} {f : ι → Amp} (hf : ∀ i, Amplitude (f i))
    (T : Tangent) (a : ι → ℝ) (s : Finset ι) :
    T.direct (∑ i ∈ s, a i • f i) =ᵐ[volume] ∑ i ∈ s, a i • T.direct (f i) := by
  obtain ⟨_,hT⟩ := T.continuous.1
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty,Finset.sum_empty]
      have h0 : T.direct 0 =ᵐ[volume] T.direct 0 + T.direct 0 := by
        simpa only [one_smul,zero_add] using (hT 0 zero_amplitude).2.2 0 zero_amplitude 1
      filter_upwards [h0] with p hp
      change T.direct 0 p = T.direct 0 p + T.direct 0 p at hp
      exact add_left_cancel (hp.symm.trans (add_zero _).symm)
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((hT (f i) (hf i)).2.2 _ (stationLaunch_amplitude_sum hf a s) (a i)).trans
        (EventuallyEq.rfl.add ih)

private theorem launch_dilate_sum {ι : Type*} (f : ι → Amp) (L : ℝ)
    (a : ι → ℝ) (s : Finset ι) :
    dilate L (∑ i ∈ s, a i • f i) = ∑ i ∈ s, a i • dilate L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty,Finset.sum_empty]
      funext p i
      simp [dilate]
  | insert i s hi ih =>
      have h : dilate L (a i • f i) = a i • dilate L (f i) := dilate_smul_amp L (a i : ℂ) (f i)
      rw [Finset.sum_insert hi, Finset.sum_insert hi, dilate_add_amp, h, ih]

private theorem launch_axis_rep {ι : Type*} [Fintype ι] {f g : ι → Amp}
    (hf : ∀ i, Amplitude (f i)) (T : Tangent) (hL : 0 < L) (a : ι → ℝ)
    (hRep : ∀ i, g i =ᵐ[volume] dilate L (T.direct (f i))) :
    (∑ i, a i • g i) =ᵐ[volume] dilate L (T.direct (∑ i, a i • f i)) := by
  have h := dilate_congr_amp hL (launch_direct_sum hf T a Finset.univ)
  rw [launch_dilate_sum] at h
  refine EventuallyEq.trans ?_ h.symm
  filter_upwards [ae_all_iff.mpr hRep] with p hp
  simp only [Finset.sum_apply, Pi.smul_apply, hp]

/-- From witnessed disjoint sources, keep the exact real amplitude sum,
both Green solutions, both slice jets and the full finite union footprint. -/
theorem stationLaunch_compact_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    (hL : 0 < L)
    (hWard : ∀ v : Label, ContinuousOn (launchWardDirection D v).1 (Prod.fst ⁻¹' D.slab) ∧
      ContinuousOn (launchWardDirection D v).2 (Prod.fst ⁻¹' D.slab))
    (U : ι → CompactAxis D S L t σ) (J : ι → Source) (a : ι → ℝ)
    (hWitness : ∀ i, StationLaunchWitness (U i) (J i))
    (hDis : Pairwise fun i j => Disjoint (locus (J i)) (locus (J j)))
    (hClear : ∀ i, StationLaunchClearance (U i)) :
    ∃ W : CompactAxis D S L t σ, W.axis = ∑ i, a i • (U i).axis ∧
      W.footprint = (fun u => ⋃ i, (U i).footprint u) ∧
      StationLaunchClearance W ∧ StationLaunchWitness W (∑ i, a i • J i) := by
  classical
  choose f hJ hf hDual hRep R V hR hV hJets using hWitness
  choose ε hε hSite using hClear
  obtain ⟨j,_,hMin⟩ := Finset.exists_min_image Finset.univ ε Finset.univ_nonempty
  let E : (Index → Index → ℝ) ≃L[ℝ] Tensor :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have hG : ContinuousOn D.g (Prod.fst ⁻¹' D.slab) :=
    E.continuous.comp_continuousOn (continuousOn_pi.mpr fun i => continuousOn_pi.mpr
      fun j => (wardBackground_smooth D i j).continuousOn)
  have hReg (u : ℝ) (hu : u ∈ Icc (t-σ) (t+σ)) : IsCompact (⋃ i, (U i).footprint u) :=
    isCompact_iUnion fun i => (U i).compact u hu
  have hClearance (u : ℝ) (hu : u ∈ Icc (t-σ) (t+σ)) :
      u ∈ D.slab ∧ ∀ y ∈ ⋃ i, (U i).footprint u, Metric.ball (u,y) (ε j) ⊆ D.domain := by
    refine ⟨(hSite j u hu).1,fun y hy => ?_⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
    exact (Metric.ball_subset_ball (hMin i (Finset.mem_univ i))).trans ((hSite i u hu).2 y hi)
  let a0 := ∑ i, a i • (U i).axis
  have hSrc : ∃ f, completeIn D (∑ i, a i • J i) ∧ Amplitude f ∧
      initialDual D (∑ i, a i • J i) f ∧ a0 =ᵐ[volume] dilate L ((S [(z,t)]).direct f) ∧
      ∃ R V, Green c D.g D.field D.slab (∑ i, a i • J i) R true ∧
        Green c D.g D.field D.slab (∑ i, a i • J i) V false ∧
        ∀ u ∈ Icc (t-σ) (t+σ), sliceJets (V-R) u (⋃ i, (U i).footprint u) := by
    refine ⟨∑ i, a i • f i,stationLaunch_complete_sum a hJ,
      stationLaunch_amplitude_sum hf a Finset.univ,stationLaunch_initialDual_sum hG hWard hJ hf hDual a,
      launch_axis_rep hf _ hL a hRep,∑ i, a i • R i,∑ i, a i • V i,?_,?_,?_⟩
    · exact stationLaunch_green_sum D.regular.1 (wardBackground_smooth D) (station_scalar_smooth D)
        (fun p hp => (station_metric_det D p hp).ne) a hDis hR
    · exact stationLaunch_green_sum D.regular.1 (wardBackground_smooth D) (station_scalar_smooth D)
        (fun p hp => (station_metric_det D p hp).ne) a hDis hV
    · intro u hu
      rw [← Finset.sum_sub_distrib]
      simp_rw [← smul_sub]
      exact stationLaunch_sliceJets_sum (u := fun i => V i - R i) D.regular.1 (hClearance u hu).1
        (fun i => ⟨((hV i).1 1).1.sub ((hR i).1 1).1,((hV i).1 1).2.sub ((hR i).1 1).2⟩)
        a (fun i => (U i).footprint u) (fun i => ((U i).compact u hu).isClosed) (fun i => hJets i u hu)
  let W : CompactAxis D S L t σ := ⟨a0,fun u => ⋃ i, (U i).footprint u,hReg,⟨_,hSrc⟩⟩
  exact ⟨W,rfl,rfl,⟨ε j,hε j,hClearance⟩,hSrc⟩

end QG.Scalar.Measurements.Stations
