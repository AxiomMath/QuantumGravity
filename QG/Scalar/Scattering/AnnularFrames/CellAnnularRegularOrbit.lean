import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameHaar
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! The real orbit embedding into the vector-valued regular representation. -/

noncomputable section
open Filter Function MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open QG.Scalar.Binding

abbrev RotationWaves (H : Type*) [NormedAddCommGroup H] :=
  Lp H 2 vacancySO3Haar

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Left translation, with the inverse on the argument of the wave. -/
def regularRotate (h : VacancySO3) : RotationWaves H →ₗᵢ[ℝ] RotationWaves H :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_mul_left vacancySO3Haar h⁻¹)

theorem ae_regularRotate (h : VacancySO3) (f : RotationWaves H) :
    ⇑(regularRotate h f) =ᵐ[vacancySO3Haar] fun g => f (h⁻¹ * g) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left vacancySO3Haar h⁻¹)

theorem regularRotate_one (f : RotationWaves H) :
    regularRotate 1 f = f := by
  apply Lp.ext
  simpa only [inv_one, one_mul] using ae_regularRotate 1 f

theorem regularRotate_mul (h k : VacancySO3) (f : RotationWaves H) :
    regularRotate (h * k) f = regularRotate h (regularRotate k f) := by
  apply Lp.ext
  filter_upwards [ae_regularRotate (h * k) f, ae_regularRotate h (regularRotate k f),
    (measurePreserving_mul_left vacancySO3Haar h⁻¹).quasiMeasurePreserving.ae
      (ae_regularRotate k f)] with g hk hh harg
  rw [hk, hh]
  rw [show regularRotate k f (h⁻¹ * g) = f (k⁻¹ * (h⁻¹ * g)) from harg,
    mul_inv_rev, mul_assoc]

/-- The onto real-linear regular action. -/
def regularRotation (h : VacancySO3) : RotationWaves H ≃ₗᵢ[ℝ] RotationWaves H :=
  LinearIsometryEquiv.ofSurjective (regularRotate h) fun f =>
    ⟨regularRotate h⁻¹ f, by rw [← regularRotate_mul, mul_inv_cancel, regularRotate_one]⟩

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

variable (ρ : VacancySO3 → H ≃ₗᵢ[ℝ] H)
variable (hmeas : ∀ x : H, Measurable (fun g => ρ g x))

include hmeas

private theorem memLp_regularOrbit (x : H) :
    MemLp (fun g => ρ g⁻¹ x) 2 vacancySO3Haar :=
  (memLp_const x).congr_norm ((hmeas x).comp measurable_inv).aestronglyMeasurable
    (ae_of_all _ fun g => ((ρ g⁻¹).norm_map x).symm)

private def regularOrbitClass (x : H) : RotationWaves H :=
  (memLp_regularOrbit ρ hmeas x).toLp _

private theorem ae_regularOrbitClass (x : H) :
    ⇑(regularOrbitClass ρ hmeas x) =ᵐ[vacancySO3Haar] fun g => ρ g⁻¹ x :=
  MemLp.coeFn_toLp (memLp_regularOrbit ρ hmeas x)

/-- Each real isometric rotation representation embeds in vector-valued
regular waves through its inverse orbit on normalized Haar measure. -/
def regularOrbitEmbedding : H →ₗᵢ[ℝ] RotationWaves H where
  toFun := regularOrbitClass ρ hmeas
  map_add' x y := by
    apply Lp.ext
    filter_upwards [ae_regularOrbitClass ρ hmeas (x + y), ae_regularOrbitClass ρ hmeas x,
      ae_regularOrbitClass ρ hmeas y,
      Lp.coeFn_add (regularOrbitClass ρ hmeas x) (regularOrbitClass ρ hmeas y)] with g hxy hx hy h
    rw [hxy, h, Pi.add_apply, hx, hy, map_add]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [ae_regularOrbitClass ρ hmeas (c • x), ae_regularOrbitClass ρ hmeas x,
      Lp.coeFn_smul c (regularOrbitClass ρ hmeas x)] with g hcx hx h
    rw [hcx, RingHom.id_apply, h, Pi.smul_apply, hx, map_smul]
  norm_map' x := by
    change ‖regularOrbitClass ρ hmeas x‖ = ‖x‖
    rw [Lp.norm_def, eLpNorm_congr_ae (ae_regularOrbitClass ρ hmeas x)]
    have hn : eLpNorm (fun g => ρ g⁻¹ x) 2 vacancySO3Haar =
        eLpNorm (fun _ : VacancySO3 => x) 2 vacancySO3Haar :=
      eLpNorm_congr_norm_ae (memLp_regularOrbit ρ hmeas x).aestronglyMeasurable
        aestronglyMeasurable_const (ae_of_all _ fun g => (ρ g⁻¹).norm_map x)
    rw [hn, eLpNorm_const' x (by norm_num) (by norm_num), vacancySO3Haar_univ, ENNReal.one_rpow,
      mul_one, toReal_enorm]

theorem ae_regularOrbitEmbedding (x : H) :
    ⇑(regularOrbitEmbedding ρ hmeas x) =ᵐ[vacancySO3Haar] fun g => ρ g⁻¹ x :=
  ae_regularOrbitClass ρ hmeas x

theorem regularOrbitEmbedding_intertwines
    (hmul : ∀ h k : VacancySO3, ∀ x : H, ρ (h * k) x = ρ h (ρ k x))
    (h : VacancySO3) (x : H) :
    regularOrbitEmbedding ρ hmeas (ρ h x) =
      regularRotate h (regularOrbitEmbedding ρ hmeas x) := by
  apply Lp.ext
  filter_upwards [ae_regularOrbitEmbedding ρ hmeas (ρ h x),
    ae_regularRotate h (regularOrbitEmbedding ρ hmeas x),
    (measurePreserving_mul_left vacancySO3Haar h⁻¹).quasiMeasurePreserving.ae
      (ae_regularOrbitEmbedding ρ hmeas x)] with g hl hr hg
  rw [hl, hr]
  rw [show regularOrbitEmbedding ρ hmeas x (h⁻¹ * g) = ρ (h⁻¹ * g)⁻¹ x from hg,
    mul_inv_rev, inv_inv, hmul]

end QG.Scalar.Scattering.AnnularFrame
