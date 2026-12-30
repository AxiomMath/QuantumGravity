import QG.Scalar.Integration.ClockCoordinates.RegisteredLineCentreSpace

/-! The physically normalized centre transform is unitary on each spatial fibre
and on the full space over the original fine-label measure. -/

noncomputable section

open ContinuousLinearMap Filter FourierTransform MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Boson
open scoped ENNReal FourierTransform InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open QG.Scalar.Microscopic.ClockFibreL2 (hilbertProductFubini)
open QG.Scalar.Microscopic.ReleasedClockResolution (CentreL2 centreMomentum centreMomentum_ae productCentreMomentum)
open private momentumScale momentumScale_ne momentumNormalization momentumNormalization_ne
  from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis
open private complexCentreMomentum productMomentum productMomentum_eq
  from QG.Scalar.Integration.ClockCoordinates.RegisteredLineCentreSpace

set_option autoImplicit false
set_option maxHeartbeats 900000

local instance centreUnitaryMeasurableSpace : MeasurableSpace completedHilbert.E := borel _
local instance centreUnitaryBorelSpace : BorelSpace completedHilbert.E := ⟨rfl⟩

local notation "vol" => (volume : Measure Space3)
local notation "L2" => CentreL2 completedHilbert

private theorem centreScale_pos : 0 < momentumScale := by
  unfold momentumScale
  positivity

private theorem centreNormalization_sq : momentumNormalization ^ 2 = momentumScale ^ 3 := by
  have hb : 0 ≤ 2 * Real.pi := by positivity
  unfold momentumNormalization momentumScale
  rw [← Real.rpow_mul_natCast hb, show ((-3/2 : ℝ) * (2 : ℕ)) = - (3 : ℝ) by norm_num,
    Real.rpow_neg hb, Real.rpow_ofNat, inv_pow]

private theorem centreScale_measure :
    Measure.map (momentumScale • ·) vol = ENNReal.ofReal (momentumScale ^ 3)⁻¹ • vol := by
  have hd : Module.finrank ℝ Space3 = 3 := by simp [finrank_euclideanSpace]
  rw [Measure.map_addHaar_smul vol momentumScale_ne, hd,
    abs_of_pos (inv_pos.mpr (pow_pos centreScale_pos 3))]

private theorem centreMomentum_inner (u v : L2) :
    ⟪centreMomentum u, centreMomentum v⟫_ℂ = ⟪u, v⟫_ℂ := by
  let U : L2 := 𝓕 u
  let V : L2 := 𝓕 v
  let k (p : Space3) : ℂ := ⟪U p, V p⟫_ℂ
  have hk : StronglyMeasurable k := (Lp.stronglyMeasurable U).inner (Lp.stronglyMeasurable V)
  have hmap := integral_map (measurable_const_smul momentumScale).aemeasurable
    (hk.aestronglyMeasurable (μ := Measure.map (momentumScale • ·) vol))
  calc
    ⟪centreMomentum u, centreMomentum v⟫_ℂ =
        ∫ p, (momentumNormalization ^ 2) • k (momentumScale • p) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [centreMomentum_ae u, centreMomentum_ae v] with p hu hv
      rw [hu, hv, inner_smul_left_eq_smul, inner_smul_right_eq_smul, smul_smul, ← pow_two]
    _ = (momentumNormalization ^ 2) • ∫ p, k p ∂(Measure.map (momentumScale • ·) vol) := by
      rw [integral_smul, hmap]
    _ = ⟪U,V⟫_ℂ := by
      rw [centreScale_measure, integral_smul_measure, ENNReal.toReal_ofReal
        (inv_nonneg.mpr (pow_nonneg centreScale_pos.le _)), smul_smul, centreNormalization_sq,
        mul_inv_cancel₀ (pow_ne_zero _ momentumScale_ne), one_smul, L2.inner_def]
    _ = ⟪u,v⟫_ℂ := Lp.inner_fourier_eq u v

private theorem centreMomentum_norm (u : L2) : ‖centreMomentum u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ) (x := u), centreMomentum_inner]

private theorem centreMomentum_surjective : Function.Surjective (centreMomentum (H := completedHilbert)) := by
  intro v
  let D (p : Space3) := momentumScale⁻¹ • p
  have hD : MemLp v 2 (Measure.map D vol) := by
    rw [show D = (momentumScale⁻¹ • ·) from rfl, Measure.map_addHaar_smul vol (inv_ne_zero momentumScale_ne)]
    exact (Lp.memLp v).smul_measure ENNReal.ofReal_ne_top
  let f (p : Space3) := momentumNormalization⁻¹ • v (D p)
  have hf : MemLp f 2 vol :=
    (hD.comp_of_map (measurable_const_smul momentumScale⁻¹).aemeasurable).const_smul _
  let u : L2 := 𝓕⁻ (hf.toLp f)
  refine ⟨u, Lp.ext ?_⟩
  have hu : (𝓕 u : L2) = hf.toLp f := fourier_fourierInv_eq _
  filter_upwards [centreMomentum_ae u, (Measure.quasiMeasurePreserving_smul vol momentumScale_ne).ae_eq_comp
    hf.coeFn_toLp] with p h₁ h₂
  change (hf.toLp f) (momentumScale • p) = f (momentumScale • p) at h₂
  rw [h₁, hu, h₂]
  simp only [f, D, smul_smul, inv_mul_cancel₀ momentumScale_ne, one_smul,
    mul_inv_cancel₀ momentumNormalization_ne]

variable (μ : Measure Front.Fine)

local notation "spatial" => (μ.prod (volume : Measure Space3))
local notation "V" => Lp completedHilbert.E 2 spatial

private theorem productMomentum_norm (u : V) : ‖productMomentum μ u‖ = ‖u‖ := by
  let F := hilbertProductFubini (H := completedHilbert.E) (μ := μ) (ν := vol)
  let T := complexCentreMomentum.compLpL 2 μ
  change ‖F.symm (T (F u))‖ = ‖u‖
  rw [F.symm.norm_map, ← F.norm_map u, Lp.norm_def, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [complexCentreMomentum.coeFn_compLpL (F u)] with q hq
  rw [show T (F u) q = centreMomentum (F u q) from hq, centreMomentum_norm]

private theorem productMomentum_surjective : Function.Surjective (productMomentum μ) := by
  let F := hilbertProductFubini (H := completedHilbert.E) (μ := μ) (ν := vol)
  let J : L2 ≃ₗᵢ[ℂ] L2 :=
    LinearIsometryEquiv.ofSurjective
      { toLinearMap := complexCentreMomentum.toLinearMap
        norm_map' := centreMomentum_norm } centreMomentum_surjective
  let K := J.symm.toLinearIsometry.toContinuousLinearMap
  intro v
  refine ⟨F.symm (K.compLpL 2 μ (F v)), ?_⟩
  change F.symm (complexCentreMomentum.compLpL 2 μ (F (F.symm _))) = v
  rw [F.apply_symm_apply]
  apply F.symm_apply_eq.mpr
  apply Lp.ext
  filter_upwards [complexCentreMomentum.coeFn_compLpL (K.compLpL 2 μ (F v)),
    K.coeFn_compLpL (F v)] with q h₁ h₂
  rw [h₁, h₂]
  exact J.apply_symm_apply _

/-- The normalized Fourier transform in the centre, with the original labels unchanged. -/
def productCentreUnitary : V ≃ₗᵢ[ℂ] V :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (productMomentum μ).toLinearMap
      norm_map' := productMomentum_norm μ } (productMomentum_surjective μ)

theorem productCentreUnitary_apply (u : V) :
    productCentreUnitary μ u = productCentreMomentum u :=
  productMomentum_eq μ u

end QG.Scalar.Integration.RegisteredClockBlocks
