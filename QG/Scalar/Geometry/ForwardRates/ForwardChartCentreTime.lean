import QG.Scalar.Geometry.ForwardRates.ForwardScalarWordTime
import QG.Scalar.Geometry.ForwardRates.ForwardChartTensorTime

/-! The centre inherits its order-three time slopes from its own buffered launch. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

private theorem RadialForwardWeakSlope.congr_of_eventuallyEq
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f g : ℝ → H} {v : H} {t : ℝ} (h : RadialForwardWeakSlope f v t)
    (he : g =ᶠ[𝓝 t] f) : RadialForwardWeakSlope g v t := by
  refine ⟨fun W => (h.tested W).congr_of_eventuallyEq (he.mono fun s hs => congrArg W hs), ?_⟩
  obtain ⟨C,hC,hBound⟩ := h.bounded
  refine ⟨C,hC,?_⟩
  filter_upwards [hBound,nhdsWithin_le_nhds he] with s hs heq
  simpa only [slope_def_module,heq,he.self_of_nhds] using hs

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The exact centre launch has the selected centre's order-three coordinates
and auxiliary fields throughout the buffer. The same chart reads its rows at
zero free increment at every date in the compact set. -/
theorem radial_forward_centre_orderFour_chart_slab
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) {t : ℝ} (ht : t ∈ K)
    {R C : ℝ} {F : K → Phase → RadialEnergySlot 3 → RadialLinearL2}
    (hGerm : ∃ η > (0 : ℝ), ∀ (s : K) (Y : Amp), SmoothEnergy Y → xNorm 6 (Y - A.y s) < η →
      let p := coordinates 4 (Y - A.y s)
      p ∈ ball (0 : Phase) R ∧ PhaseFourNativeADMRows (F s p) Y (A.solve s Y) ∧
      PhaseFourNativeTensorBound C Y (A.solve s Y)) :
    let f (s : ℝ) := A.flow t s (A.y t)
    ∃ I : Set ℝ, IsOpen I ∧ K ⊆ I ∧ ∃ d : ℝ, slab I A.y d f A.solve ∧
      (∀ s ∈ I, coordinates 3 (f s) = coordinates 3 (A.y s) ∧ A.solve s (f s) = A.a s) ∧
      ∀ s : K, (0 : Phase) ∈ ball 0 R ∧
        PhaseFourNativeADMRows (F s 0) (f s) (A.solve s (f s)) ∧
        PhaseFourNativeTensorBound C (f s) (A.solve s (f s)) := by
  let f (s : ℝ) := A.flow t s (A.y t)
  obtain ⟨I,hI,_,hKI,_,_,_,d,hd,ε,hε,_,_,hSolve,hCongr,hMove⟩ := A.moves K hK
  have hAdmissible : admissible (A.y t) ε (A.y t) :=
    ⟨(A.lift t).2.1, by simpa only [sub_self,xNorm_zero] using hε⟩
  have hSlab : slab I A.y d f A.solve := ((hMove t ht).2.2.2.1 _ hAdmissible).2
  have hEq (s : ℝ) (hs : s ∈ I) : f s =ᵐ[volume] A.y s := (hMove t ht).1 s hs
  obtain ⟨η,hη,hRead⟩ := hGerm
  refine ⟨I,hI,hKI,d,hSlab,fun s hs => ⟨?_,?_⟩,fun s => ?_⟩
  · exact SmallBranch.coordinates_congr ((hSlab.2 s hs).1.1 3) ((A.lift s).2.1 3) (hEq s hs)
  · rw [← hSolve s hs]
    exact hCongr s hs _ _ (hSlab.2 s hs).1
      ⟨(A.lift s).2.1,by simpa only [sub_self,xNorm_zero] using hd⟩ (hEq s hs)
  · have hs := hKI s.2
    have hf := (hSlab.2 s hs).1.1
    have ha := (A.lift s).2.1
    have hz : f s - A.y s =ᵐ[volume] 0 := by
      filter_upwards [hEq s hs] with x hx
      simp only [Pi.sub_apply,hx,sub_self,Pi.zero_apply]
    have hNear : xNorm 6 (f s - A.y s) < η := by
      rw [QG.Scalar.Geometry.xNorm_eq_of_ae 6 hz,xNorm_zero]
      exact hη
    have hp : coordinates 4 (f s - A.y s) = 0 :=
      (SmallBranch.coordinates_congr (x_sub (hf 4) (ha 4)) (x_zero 4) hz).trans (coordinates_zero 4)
    simpa only [hp] using hRead s (f s) hf hNear

/-- All ordered momentum and configuration-gradient rows of the centre
have the weak time slopes of the same completed chart at zero increment. -/
theorem radial_forward_centre_chart_word_slope
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) {t : ℝ} (ht : K ∈ 𝓝 t)
    {R C : ℝ} {F : K → Phase → RadialEnergySlot 3 → RadialLinearL2}
    (hF : UniformFrechetBounds 2 (ball 0 R) F)
    (hGerm : ∃ η > (0 : ℝ), ∀ (s : K) (Y : Amp), SmoothEnergy Y → xNorm 6 (Y - A.y s) < η →
      let p := coordinates 4 (Y - A.y s)
      p ∈ ball (0 : Phase) R ∧ PhaseFourNativeADMRows (F s p) Y (A.solve s Y) ∧
      PhaseFourNativeTensorBound C Y (A.solve s Y))
    (i : RadialEnergySlot 3) :
    RadialForwardWeakSlope (fun s => radialRawProfileCLM i (coordinates 3 (A.y s)))
      (F ⟨t,mem_of_mem_nhds ht⟩ 0 i) t := by
  have htK := mem_of_mem_nhds ht
  obtain ⟨I,hI,hKI,d,hSlab,hCentre,hRead⟩ := radial_forward_centre_orderFour_chart_slab A hK htK hGerm
  refine RadialForwardWeakSlope.congr_of_eventuallyEq
    (f := fun s => radialRawProfileCLM i (coordinates 3 (A.flow t s (A.y t)))) ?_ ?_
  · rcases i with ⟨⟨l,c⟩,q⟩
    rcases c with ⟨i,j⟩ | u
    · have hBound : ∀ᶠ s in 𝓝 t,
          PhaseFourNativeTensorBound C (A.flow t s (A.y t)) (A.solve s (A.flow t s (A.y t))) := by
        filter_upwards [ht] with s hs
        exact (hRead ⟨s,hs⟩).2.2
      exact radial_forward_slab_tensor_word_slope_of_chart hI (hKI htK) hSlab hBound
        (hRead ⟨t,htK⟩).2.1 l i j q
    · cases u
      have hReadGerm : ∀ᶠ s in 𝓝 t, ∃ i p, p ∈ ball 0 R ∧
          PhaseFourNativeADMRows (F i p) (A.flow t s (A.y t)) (A.solve s (A.flow t s (A.y t))) := by
        filter_upwards [ht] with s hs
        exact ⟨⟨s,hs⟩,0,(hRead ⟨s,hs⟩).1,(hRead ⟨s,hs⟩).2.1⟩
      exact radial_forward_slab_scalar_word_slope_of_chart hI (hKI htK) hSlab hF hReadGerm
        (hRead ⟨t,htK⟩).2.1 l q
  · filter_upwards [hI.mem_nhds (hKI htK)] with s hs
    rw [(hCentre s hs).1]

end QG.Scalar.Geometry.Dirichlet
