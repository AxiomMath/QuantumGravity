import QG.Scalar.Integration.LocalTests.RegisteredVisibleJoin
import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandCount
import QG.Scalar.Scattering.RadialRegistration

/-! Coherent tests characterize support in the visible momentum region. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel Fields QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)
open private housingSectors housingSectors_expVec
  from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private amplitude_offBand sharpOffBand_projection_expVec
  from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection
open private sharpBandCount_eq_zero from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandCount

set_option autoImplicit false

/-- On the canonical realization the closed off-band subspace is
supported on configurations avoiding the band. -/
theorem inRegion_of_offBand {c : Constants} {V : Set Space3}
    (hV : MeasurableSet V) {v : (base c).H.E}
    (h : v ∈ sharpOffBand (housingSectors (base c)) V) :
    InRegion (base c) Vᶜ v := by
  let S := housingSectors (base c)
  have hFix := (sharpOffBand S V).starProjection_eq_self_iff.mpr h
  let A := sharpBandCount V hV
  have hZero : (A.spectral S).P {0} v = v :=
    (sharpBandCount_zero_projection S hV v).trans hFix
  intro n
  have hWave := A.spectral_event S {0} (measurableSet_singleton 0) n v
  rw [hZero] at hWave
  filter_upwards [hWave] with k hk σ hσ
  have hCount : A.value n k = 0 := by
    by_contra hn
    rw [ite_eq_right (show A.value n k ∉ ({0} : Set ℝ) from hn)] at hk
    exact hσ (congrFun hk σ)
  exact (sharpBandCount_eq_zero hV).mp hCount

/-- If masking all coherent probes off the band leaves their readings unchanged,
every occupied leg of the vector is outside the band. -/
theorem inRegion_of_masked_read {c : Constants} {V : Set Space3}
    (hV : MeasurableSet V) {v : (base c).H.E}
    (h : ∀ f, Amplitude f →
      ⟪(base c).F.expVec (Vᶜ.indicator f), v⟫_ℂ =
        ⟪(base c).F.expVec f, v⟫_ℂ) :
    InRegion (base c) Vᶜ v := by
  let S := housingSectors (base c)
  let K := sharpOffBand S V
  have hFix : K.starProjection v = v := by
    apply eq_of_coherent
    intro f hf
    calc
      ⟪(base c).F.expVec f, K.starProjection v⟫_ℂ =
          ⟪K.starProjection (S.expVec f), v⟫_ℂ := by
        rw [K.inner_starProjection_left_eq_right, housingSectors_expVec (base c) hf]
      _ = ⟪(base c).F.expVec (Vᶜ.indicator f), v⟫_ℂ := by
        rw [sharpOffBand_projection_expVec S hV hf,
          housingSectors_expVec (base c) (amplitude_offBand hV hf)]
      _ = ⟪(base c).F.expVec f, v⟫_ℂ := h f hf
  exact inRegion_of_offBand hV (K.starProjection_eq_self_iff.mp hFix)

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
