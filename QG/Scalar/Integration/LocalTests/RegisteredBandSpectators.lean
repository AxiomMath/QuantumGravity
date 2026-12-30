import QG.Scalar.Integration.LocalTests.RegisteredBandPosition

/-! Regroup a physical band and arbitrary spectators. The right
operator may change the count within the tested band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel Boson Recognition Scattering QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)
open private split_exp vac_region vac_scalar vacuum_right from QG.Scalar.Integration.LocalTests.RegisteredBandLift
open private amplitude_offBand from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection
open private masked_read from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.BandFockProduct

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {c : Constants} {U V : Set Space3}

private theorem join_region (hU : MeasurableSet U) {v w : (base c).H.E}
    (hv : InRegion (base c) Uᶜ v) (hw : InRegion (base c) U w)
    (h : InRegion (base c) V v) (h' : U ⊆ V) :
    InRegion (base c) V (join hU hv hw) := by
  intro n
  filter_upwards [join_support hU hv hw h hw n] with k hk σ hσ i
  obtain ⟨_, _, e, h₁, h₂⟩ := hk σ hσ
  obtain ⟨a, rfl⟩ := e.surjective i
  rcases a with a | a
  · exact h₁ a
  · exact h' (h₂ a)

private theorem mask_outside {f : Amp} (hd : U ⊆ Vᶜ) :
    U.indicator (Vᶜ.indicator f) = U.indicator f := by
  funext p
  by_cases hp : p ∈ U
  · rw [indicator_of_mem hp, indicator_of_mem (hd hp), indicator_of_mem hp]
  · rw [indicator_of_notMem hp, indicator_of_notMem hp]

/-- A coherent input splits over the tested band, the spectators
and all remaining legs. Only the first part meets K. -/
private theorem bandLift_exp (hU : MeasurableSet U) (K : Op (bandSpace c U))
    (hV : MeasurableSet V) (hd : U ⊆ Vᶜ) {f : Amp} (hf : Amplitude f) :
    ∃ (ho : InRegion (base c) Vᶜ (bandLift c hU K ((base c).F.expVec (Vᶜ.indicator f))))
      (hi : InRegion (base c) V ((base c).F.expVec (V.indicator f))),
      bandLift c hU K ((base c).F.expVec f) = join hV ho hi := by
  have hd' : V ⊆ Uᶜ := fun _ hv hu => hd hu hv
  have hm : Uᶜ.indicator (Vᶜ.indicator f) = Vᶜ.indicator (Uᶜ.indicator f) := by
    funext p
    by_cases hu : p ∈ U <;> by_cases hv : p ∈ V <;> simp [hu,hv]
  obtain ⟨ho,hi,he⟩ := split_exp c hU hf
  have hOff := split_exp c hU (amplitude_offBand hV hf)
  rw [hm, mask_outside hd] at hOff
  obtain ⟨ho',hi',he'⟩ := hOff
  have hSpect := split_exp c hV (amplitude_offBand hU hf)
  rw [mask_outside hd'] at hSpect
  obtain ⟨ha,hb,hs⟩ := hSpect
  obtain ⟨hu,hT⟩ := bandLift_join hU K ho hi
  obtain ⟨hu',hT'⟩ := bandLift_join hU K ho' hi'
  rw [he,he',hT,hT']
  refine ⟨join_region hU ho' hu' ha hd,hb,?_⟩
  apply eq_of_coherent (x := base c)
  intro g hg
  rw [join_coherent hU ho hu hg,join_coherent hV _ hb hg,join_coherent hU ho' hu' hg,
    hs,join_coherent hV ha hb hg,mul_right_comm]

private theorem lift_pair (hU : MeasurableSet U) (K : Op (bandSpace c U))
    (v w : (base c).H.E) :
    ⟪v,bandLift c hU K w⟫_ℂ = ⟪bandLift c hU K.adjoint v,w⟫_ℂ := by
  rw [← bandLift_adjoint]
  exact ((bandLift c hU K).adjoint_inner_left w v).symm

/-- Even if V cuts the complement of U only in part, the compression
does not generate a leg in V. -/
theorem bandLift_avoids (hU : MeasurableSet U) (K : Op (bandSpace c U))
    (hV : MeasurableSet V) (hd : U ⊆ Vᶜ) {v : (base c).H.E}
    (hv : InRegion (base c) Vᶜ v) : InRegion (base c) Vᶜ (bandLift c hU K v) := by
  apply inRegion_of_masked_read hV
  intro f hf
  obtain ⟨ho,hi,he⟩ := bandLift_exp hU K.adjoint hV hd hf
  have hin : Amplitude (V.indicator f) := by
    simpa only [compl_compl] using amplitude_offBand hV.compl hf
  rw [lift_pair hU K, lift_pair hU K, he]
  conv_rhs => rw [← vacuum_right hV hv]
  refine Eq.trans ?_ (join_inner hV ho hi hv (vac_region c V)).symm
  change _ = _ * ⟪completedSectors.expVec (V.indicator f), completedSectors.expVec 0⟫_ℂ
  rw [vac_scalar hin, mul_one]
  rfl

/-- The disjoint factor is an exact spectator on all inputs. -/
theorem bandLift_disjoint (hU : MeasurableSet U) (K : Op (bandSpace c U))
    (hV : MeasurableSet V) (hd : U ⊆ Vᶜ) {v w : (base c).H.E}
    (hv : InRegion (base c) Vᶜ v) (hw : InRegion (base c) V w) :
    bandLift c hU K (join hV hv hw) = join hV (bandLift_avoids hU K hV hd hv) hw := by
  apply eq_of_coherent (x := base c)
  intro f hf
  obtain ⟨ho,hi,he⟩ := bandLift_exp hU K.adjoint hV hd hf
  have hm := masked_read (x := base c) hV.compl
    (show InRegion (base c) (Vᶜ)ᶜ w by rwa [compl_compl]) hf
  rw [compl_compl] at hm
  have hout := masked_read hV (bandLift_avoids hU K hV hd hv) hf
  rw [join_coherent hV (bandLift_avoids hU K hV hd hv) hw hf, ← hout,
    lift_pair hU K, lift_pair hU K, he, ← hm]
  exact join_inner hV ho hi hv hw

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
