import QG.Scalar.Scattering.Transport.FieldAffinePhase
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! Pull the centred-dilation phase estimate back along measurable radial charts. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped ENNReal NNReal

namespace QG.Scalar.Scattering

set_option autoImplicit false

variable {X : Type*} {k : ℕ}

/-- On each fibre, the chart lies on one centred dilation orbit, and the
coordinate of a positive dilation parameter is a Lipschitz function of it. -/
def FieldRadialChart (q : X × ℝ → Shell k) (Ω : Set (X × ℝ)) (B : Finset (Fin k)) : Prop :=
  ∀ x r₀, (x,r₀) ∈ Ω → ∃ f : ℝ → ℝ, (∃ L : ℝ≥0, LipschitzWith L f) ∧
    ∀ r, (x,r) ∈ Ω → ∃ z > (0 : ℝ), f z = r ∧
      q (x,r) = fieldCentredDilation B (q (x,r₀)) z

/-- A chart whose coordinate is a positive multiple of the dilation parameter. -/
theorem FieldRadialChart.of_ratio {q : X × ℝ → Shell k} {Ω : Set (X × ℝ)}
    {B : Finset (Fin k)} (hPos : ∀ x r, (x,r) ∈ Ω → 0 < r)
    (hRadial : ∀ x r r₀, (x,r) ∈ Ω → (x,r₀) ∈ Ω →
      q (x,r) = fieldCentredDilation B (q (x,r₀)) (r/r₀)) :
    FieldRadialChart q Ω B := by
  intro x r₀ hr₀
  refine ⟨fun z => r₀ * z, ⟨‖r₀‖₊, lipschitzWith_smul (β := ℝ) r₀⟩, ?_⟩
  intro r hr
  refine ⟨r/r₀, div_pos (hPos x r hr) (hPos x r₀ hr₀), ?_, hRadial x r r₀ hr hr₀⟩
  change r₀ * (r/r₀) = r
  rw [mul_comm, div_mul_cancel₀ _ (hPos x r₀ hr₀).ne']

variable [MeasurableSpace X] {g : ℕ}

/-- An ambient absolutely continuous chart has absolutely continuous phase
distributions on almost every positive radial section of its domain. -/
theorem fieldAffineChart_phase_ac (μ : Measure X) [SFinite μ]
    (q : X × ℝ → Shell k) (hq : Measurable q) (Ω : Set (X × ℝ)) (hΩ : MeasurableSet Ω)
    (hChart : ((μ.prod volume).restrict Ω).map q ≪ volume)
    (c : Constants) (B : Finset (Fin k)) (hB : 3 ≤ B.card)
    (π : SignedPhasePartition k) (hπ : FieldBlocks g π) (hsize : ∀ a ∈ π, a.1.card ≤ 2)
    (hRadial : FieldRadialChart q Ω B) :
    ∀ᵐ x ∂μ, ((volume : Measure ℝ).restrict {r | (x,r) ∈ Ω}).map
      (fun r => signedPhaseEnergy c π (q (x,r))) ≪ volume := by
  classical
  let Good (u : Shell k) : Prop := ((volume : Measure ℝ).restrict (Ioi 0)).map
    (fun s => signedPhaseEnergy c π (fieldCentredDilation B u s)) ≪ volume
  have hQ : Measure.QuasiMeasurePreserving q ((μ.prod volume).restrict Ω) volume := ⟨hq, hChart⟩
  have hGood : ∀ᵐ z ∂(μ.prod volume).restrict Ω, Good (q z) :=
    hQ.ae (fieldCentredDilation_phase_ac c B hB π hπ hsize)
  filter_upwards [Measure.ae_ae_of_ae_prod ((ae_restrict_iff' hΩ).mp hGood)] with x hx
  let Ωx : Set ℝ := {r | (x,r) ∈ Ω}
  have hΩx : MeasurableSet Ωx := hΩ.preimage (measurable_const.prodMk measurable_id)
  by_cases hBase : ∃ r₀ ∈ Ωx, Good (q (x,r₀))
  · obtain ⟨r₀, hr₀, hGood₀⟩ := hBase
    obtain ⟨f, ⟨L, hf⟩, hOrbit⟩ := hRadial x r₀ hr₀
    let e (s : ℝ) := signedPhaseEnergy c π (fieldCentredDilation B (q (x,r₀)) s)
    let phase (r : ℝ) := signedPhaseEnergy c π (q (x,r))
    have he : Measurable e := by
      apply (signedPhaseEnergy_continuous c π).measurable.comp
      apply Continuous.measurable
      apply continuous_pi
      intro i
      by_cases hi : i ∈ B
      · simp_rw [fieldCentredDilation_apply, ite_eq_left hi]
        exact continuous_const.add (continuous_id.smul continuous_const)
      · simp_rw [fieldCentredDilation_apply, ite_eq_right hi]
        exact continuous_const
    have hPhase : Measurable phase := (signedPhaseEnergy_continuous c π).measurable.comp
      (hq.comp (measurable_const.prodMk measurable_id))
    apply Measure.AbsolutelyContinuous.mk
    intro N hNm hN
    have hNull := hGood₀ hN
    change (((volume : Measure ℝ).restrict (Ioi 0)).map e) N = 0 at hNull
    let Bad : Set ℝ := e ⁻¹' N ∩ Ioi 0
    have hBad : volume Bad = 0 := by
      rwa [Measure.map_apply he hNm, Measure.restrict_apply (he hNm)] at hNull
    have hImage : volume (f '' Bad) = 0 := by
      have h := hf.hausdorffMeasure_image_le (d := 1) zero_le_one Bad
      rw [hausdorffMeasure_real, hBad, mul_zero] at h
      exact le_antisymm h bot_le
    rw [Measure.map_apply hPhase hNm, Measure.restrict_apply (hPhase hNm)]
    apply measure_mono_null _ hImage
    rintro r ⟨hrN, hrΩ⟩
    obtain ⟨z, hz, hfr, hqr⟩ := hOrbit r hrΩ
    refine ⟨z, ⟨?_, hz⟩, hfr⟩
    change signedPhaseEnergy c π (fieldCentredDilation B (q (x,r₀)) z) ∈ N
    rw [← hqr]
    exact hrN
  · have hNull : volume Ωx = 0 := by
      have hAvoid : ∀ᵐ r : ℝ ∂volume, r ∉ Ωx :=
        hx.mono fun r hr hm => hBase ⟨r, hm, hr hm⟩
      simpa only [ae_iff, not_not, ofPred_mem_eq] using hAvoid
    rw [Measure.restrict_eq_zero.mpr hNull, Measure.map_zero]
    exact Measure.AbsolutelyContinuous.zero _

/-- The ambient chart assumption can be checked with any density that is
positive almost everywhere on the chart domain. -/
theorem fieldAffineChart_phase_ac_of_density (μ : Measure X) [SFinite μ]
    (q : X × ℝ → Shell k) (hq : Measurable q) (Ω : Set (X × ℝ)) (hΩ : MeasurableSet Ω)
    (w : X × ℝ → ℝ≥0∞) (hw : AEMeasurable w ((μ.prod volume).restrict Ω))
    (hWeight : ∀ᵐ z ∂(μ.prod volume).restrict Ω, w z ≠ 0)
    (hChart : (((μ.prod volume).restrict Ω).withDensity w).map q ≪ volume)
    (c : Constants) (B : Finset (Fin k)) (hB : 3 ≤ B.card)
    (π : SignedPhasePartition k) (hπ : FieldBlocks g π) (hsize : ∀ a ∈ π, a.1.card ≤ 2)
    (hRadial : FieldRadialChart q Ω B) :
    ∀ᵐ x ∂μ, ((volume : Measure ℝ).restrict {r | (x,r) ∈ Ω}).map
      (fun r => signedPhaseEnergy c π (q (x,r))) ≪ volume :=
  fieldAffineChart_phase_ac μ q hq Ω hΩ
    (((withDensity_absolutelyContinuous' hw hWeight).map hq).trans hChart)
    c B hB π hπ hsize hRadial

end QG.Scalar.Scattering
