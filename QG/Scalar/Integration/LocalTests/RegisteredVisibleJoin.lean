import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.BandFockProduct
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOldBandFock
import QG.Oscillator.Dynamics

/-! Free covariance and totality of the visible momentum split. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel Boson Recognition Scattering QG.Scalar.Microscopic.BandFockProduct
open private energyPhase_exp from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOldBandFock
open private left right onCoherent masked_left masked_right from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.BandFockProduct
open private maskedCoherent housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private amplitude_offBand from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {V : Set Space3}

/-- Free motion preserves support of every occupied momentum in a region. -/
theorem inRegion_free {v : x.H.E} (hv : InRegion x V v) (t : ℝ) :
    InRegion x V (x.F.free t v) := by
  intro n
  filter_upwards [hv n, fock_energy_bounded_wave x.F (forwardBB c.hbar t) n v]
    with k hSupport hWave σ h
  change x.F.wave n (x.F.free t v) k = _ at hWave
  rw [hWave] at h
  exact hSupport σ (fun hz => h (by rw [Pi.smul_apply, hz, smul_zero]))

private theorem free_expVec (t : ℝ) {f : Amp} (hf : Amplitude f) :
    x.F.free t (x.F.expVec f) = x.F.expVec (freeFlight t f) := by
  rw [Fock.free, forwardWave, energyPhase_exp x _ hf, neg_div, neg_neg,
    div_mul_cancel₀ _ c.quantum.ne']

/-- Both factors of the momentum split evolve at the same free time. -/
theorem join_free (hV : MeasurableSet V) {v w : x.H.E}
    (hv : InRegion x Vᶜ v) (hw : InRegion x V w) (t : ℝ) :
    x.F.free t (join hV hv hw) = join hV (inRegion_free hv t) (inRegion_free hw t) := by
  apply eq_of_coherent
  intro f hf
  have hMove (u : x.H.E) :
      ⟪x.F.expVec f, x.F.free t u⟫_ℂ = ⟪x.F.expVec (freeFlight (-t) f), u⟫_ℂ := by
    let U : Unitary x.H x.H := QG.Oscillator.waitUnitary c.hbar x.F.energy t
    change ⟪x.F.expVec f, U u⟫_ℂ = _
    calc
      _ = ⟪U (U.symm (x.F.expVec f)), U u⟫_ℂ := by rw [U.apply_symm_apply]
      _ = ⟪U.symm (x.F.expVec f), u⟫_ℂ := U.inner_map_map _ _
      _ = _ := by
        change ⟪x.F.free (-t) (x.F.expVec f), u⟫_ℂ = _
        rw [free_expVec (-t) hf]
  rw [hMove, join_coherent hV hv hw (freeFlight_valid (-t) hf),
    join_coherent hV (inRegion_free hv t) (inRegion_free hw t) hf, hMove v, hMove w]

private theorem expVec_inRegion {f : Amp} (hf : Amplitude f)
    (hSupp : ∀ p, p ∉ V → f p = 0) : InRegion x V (x.F.expVec f) := by
  intro n
  filter_upwards [x.F.exponential f hf n] with k hk σ h i
  by_contra hi
  apply h
  have hZero : f (k i) (σ i) = 0 := by rw [hSupp (k i) hi, Pi.zero_apply]
  rw [hk, exponentialSector, Finset.prod_eq_zero (Finset.mem_univ i) hZero, zero_div]

/-- Every coherent vector is a join of its two masked coherent factors,
so finite linear combinations of joins are dense in the original space. -/
theorem join_dense (hV : MeasurableSet V) :
    Dense (Submodule.span ℂ {u | ∃ (v w : x.H.E) (hv : InRegion x Vᶜ v) (hw : InRegion x V w),
      u = join hV hv hw} : Set x.H.E) := by
  apply x.F.total.mono
  apply Submodule.span_mono
  rintro _ ⟨f, hf, rfl⟩
  let g : ValidAmp := ⟨f, hf⟩
  have hfIn : Amplitude (V.indicator f) := by
    simpa only [compl_compl] using amplitude_offBand hV.compl hf
  have hv : InRegion x Vᶜ (x.F.expVec (Vᶜ.indicator f)) :=
    expVec_inRegion (amplitude_offBand hV hf) (fun _ hp => indicator_of_notMem hp f)
  have hw : InRegion x V (x.F.expVec (V.indicator f)) :=
    expVec_inRegion hfIn (fun _ hp => indicator_of_notMem hp f)
  have hLeft : left hV hv = maskedCoherent (housingSectors x) V g :=
    Subtype.ext (masked_left hV g).symm
  have hRight : right hV hw = maskedCoherent (housingSectors x) Vᶜ g :=
    Subtype.ext (masked_right hV g).symm
  refine ⟨_, _, hv, hw, ?_⟩
  rw [QG.Scalar.Microscopic.BandFockProduct.join, hLeft, hRight, onCoherent]
  congr 1
  funext p
  by_cases hp : p ∈ V <;> simp [g, hp]

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
