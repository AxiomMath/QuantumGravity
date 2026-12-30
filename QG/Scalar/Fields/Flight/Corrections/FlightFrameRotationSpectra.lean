import QG.Scalar.Measurements.Survey.Launches.PilotGrazingFrameRadial

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry
open private frame_inverse_cis from QG.Scalar.Measurements.Survey.Launches.PilotGrazingFrameRadial
open private cis_integral_injective from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderModeUniqueness

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

private theorem flight_frame_rotation_spectra_pair {ι : Type} [Fintype ι]
    (U : Space3 ≃ₗᵢ[ℝ] Space3) {d : ι → Space3 → ℂ} (hd : ∀ i, Integrable (d i))
    {a b : ι → ℂ}
    (h : ∀ x, ∑ i, radialAngularInverse (d i) (U x) * a i =
        ∑ i, radialAngularInverse (d i) x * b i) :
    ∀ᵐ q ∂volume, ∑ i, d i (U q) * a i = ∑ i, d i q * b i := by
  let f (z : ι → ℂ) (k : Space3) := ∑ i, d i k * z i
  have hInt (z : ι → ℂ) : Integrable (f z) :=
    integrable_finsetSum _ fun i _ => (hd i).mul_const (z i)
  have hCis : Continuous cis := by
    unfold cis
    fun_prop
  have hPhase (x : Space3) (i : ι) : Integrable (fun k => cis ⟪k, x⟫_ℝ * d i k) := by
    refine (hd i).norm.mono' ?_ (.of_forall fun k => ?_)
    · exact (hCis.comp (continuous_id.inner continuous_const)).aestronglyMeasurable.mul
        (hd i).aestronglyMeasurable
    · simp only [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul, le_rfl]
  have hInverse (z : ι → ℂ) (x : Space3) :
      (radialAngularFactor : ℂ) * (∫ k, cis ⟪k, x⟫_ℝ * f z k) =
        ∑ i, radialAngularInverse (d i) x * z i := by
    simp only [f, Finset.mul_sum, ← mul_assoc]
    rw [integral_finsetSum _ fun i _ => (hPhase x i).mul_const (z i)]
    simp only [integral_mul_const, frame_inverse_cis, Finset.mul_sum]
    simp only [mul_assoc]
  change (f a ∘ U) =ᵐ[volume] f b
  apply cis_integral_injective
    ((U.measurePreserving.integrable_comp_emb U.toHomeomorph.measurableEmbedding).2 (hInt a))
    (hInt b)
  intro x
  have hx := h x
  rw [← hInverse a (U x), ← hInverse b x] at hx
  have hFactor : (radialAngularFactor : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    unfold radialAngularFactor
    positivity
  refine Eq.trans ?_ (mul_left_cancel₀ hFactor hx)
  simpa only [Function.comp_apply, U.inner_map_map] using
    U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding
      (fun k => cis ⟪k, U x⟫_ℝ * f a k)

private def flightFrameCoefficientRelations {ι : Type} [Fintype ι] (A B : ι → ℂ) :
    Submodule ℂ ((ι → ℂ) × (ι → ℂ)) where
  carrier := {z | ∑ i, A i * z.1 i = ∑ i, B i * z.2 i}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change (∑ i, A i * x.1 i) = ∑ i, B i * x.2 i at hx
    change (∑ i, A i * y.1 i) = ∑ i, B i * y.2 i at hy
    change (∑ i, A i * (x.1 i + y.1 i)) = ∑ i, B i * (x.2 i + y.2 i)
    simp only [mul_add, Finset.sum_add_distrib, hx, hy]
  smul_mem' c x hx := by
    change (∑ i, A i * x.1 i) = ∑ i, B i * x.2 i at hx
    change (∑ i, A i * (c * x.1 i)) = ∑ i, B i * (c * x.2 i)
    simp only [mul_left_comm _ c, ← Finset.mul_sum, hx]

theorem flight_frame_rotation_spectra {ι : Type} [Fintype ι]
    (U : Space3 ≃ₗᵢ[ℝ] Space3) {d : ι → Space3 → ℂ} (hd : ∀ i, Integrable (d i)) :
    ∀ᵐ q ∂volume, ∀ a b : ι → ℂ,
      (∀ x, ∑ i, radialAngularInverse (d i) (U x) * a i =
        ∑ i, radialAngularInverse (d i) x * b i) →
      ∑ i, d i (U q) * a i = ∑ i, d i q * b i := by
  let P := (ι → ℂ) × (ι → ℂ)
  let physical (x : Space3) : Submodule ℂ P :=
    flightFrameCoefficientRelations (fun i => radialAngularInverse (d i) (U x))
      (fun i => radialAngularInverse (d i) x)
  let spectral (q : Space3) : Submodule ℂ P :=
    flightFrameCoefficientRelations (fun i => d i (U q)) (fun i => d i q)
  let R : Submodule ℂ P := ⨅ x, physical x
  obtain ⟨s, hsFinite, hsSpan⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian R)
  let : Fintype s := hsFinite.fintype
  have hGenerators (z : s) : ∀ᵐ q ∂volume, (z : P) ∈ spectral q := by
    have hz : (z : P) ∈ R := by
      rw [← hsSpan]
      exact Submodule.subset_span z.property
    exact flight_frame_rotation_spectra_pair U hd ((Submodule.mem_iInf physical).mp hz)
  filter_upwards [ae_all_iff.2 hGenerators] with q hq a b hab
  have hSub : R ≤ spectral q := by
    rw [← hsSpan]
    exact Submodule.span_le.mpr fun z hz => hq ⟨z, hz⟩
  have habR : (a, b) ∈ R := (Submodule.mem_iInf physical).mpr hab
  exact hSub habR

end QG.Scalar.Fields
