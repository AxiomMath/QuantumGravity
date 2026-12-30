import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationIsometry
import QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityCutAction
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation

/-! Proper rotations on each screened Bose occupation at unit rest total. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal ComplexConjugate Matrix

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.LogMass QG.Scalar.Binding
open BindingSourceRotation (spinMix spinEntry spinWeight)

open private OccupationTransport OccupationTransport.mk OccupationTransport.linearIsometry OccupationTransport.coe_ambient
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationIsometry
open private spatialRotationLorentz from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleOrientation
open private spatialRotationLorentz_rest spatialRotationLorentz_rotation tripleMatrixRotation_inv
  tripleMatrixRotation_mul tripleMatrixRotation_one
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleSpin
open private reserve_spinMix_transport from QG.Scalar.Scattering.Reserves.ReserveHalfRotation
open private spinWeight_mul spinWeight_one
  from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation

set_option maxHeartbeats 900000

abbrev RestOccupation (n : ℕ) := fixedTotalOccupation n (1, 0) unitOccupationTotal_future

private def restRotationTransport (n : ℕ) (g : VacancySO3) : OccupationTransport n (1, 0) (1, 0) := by
  refine OccupationTransport.mk
    (vacancyShellIsometry (tripleMatrixRotation g⁻¹).val (2+n)).toHomeomorph.toMeasurableEquiv
    (spatialRotationLorentz (tripleMatrixRotation g)) 1 one_pos 1 one_ne_zero ?_ (fun _ _ => rfl) ?_
  · intro q
    funext i
    change (tripleMatrixRotation g).val ((tripleMatrixRotation g⁻¹).val (q i)) = (1 : ℝ) • q i
    rw [tripleMatrixRotation_inv, LinearIsometryEquiv.apply_symm_apply, one_smul]
  · change ENNReal.ofReal ((1 : ℝ)^2) •
      Measure.map (fun q : Shell (2+n) => (tripleMatrixRotation g⁻¹).val ∘ q)
        (occupationRestMeasure n) = occupationRestMeasure n
    rw [(occupationRestMeasure_rotation (tripleMatrixRotation g⁻¹) n).map_eq]
    simp

private abbrev restRotationMap (n : ℕ) (g : VacancySO3) : RestOccupation n →ₗᵢ[ℂ] RestOccupation n :=
  OccupationTransport.linearIsometry (restRotationTransport n g) unitOccupationTotal_future

private theorem ae_restRotationMap (n : ℕ) (g : VacancySO3) (f : RestOccupation n) :
    ⇑(restRotationMap n g f).val =ᵐ[occupationRestMeasure n]
      fun q => WithLp.toLp 2 (spinMix (tripleMatrixRotation g).val
        (f.val ((tripleMatrixRotation g⁻¹).val ∘ q)).ofLp) := by
  let R := tripleMatrixRotation g
  let A := spatialRotationLorentz R
  have hs : FixedTotalOccupationValid n (1, 0) f.val := f.property
  filter_upwards [OccupationTransport.coe_ambient (restRotationTransport n g) f,
    (occupationRestMeasure_rotation (tripleMatrixRotation g⁻¹) n).quasiMeasurePreserving.ae hs.1]
    with q he hq
  rw [show (restRotationMap n g f).val q = _ from he]
  change WithLp.toLp 2 (((1 : ℝ) : ℂ) • transport A.L ((tripleMatrixRotation g⁻¹).val ∘ q)
    (f.val ((tripleMatrixRotation g⁻¹).val ∘ q)).ofLp) = _
  rw [Complex.ofReal_one, one_smul, ← reserve_spinMix_transport A (spatialRotationLorentz_rest R) hq,
    spatialRotationLorentz_rotation]

private theorem restRotationMap_one (n : ℕ) (f : RestOccupation n) : restRotationMap n 1 f = f := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [ae_restRotationMap n 1 f] with q hq
  rw [hq]
  apply WithLp.ofLp_injective 2
  funext i
  change spinMix (tripleMatrixRotation 1).val (f.val ((tripleMatrixRotation (1 : VacancySO3)⁻¹).val ∘ q)).ofLp i =
    (f.val q).ofLp i
  rw [inv_one, show (tripleMatrixRotation (1 : VacancySO3)).val ∘ q = q from by
    rw [tripleMatrixRotation_one]; rfl]
  change (∑ j, spinWeight (BindingInternalRotation.spatial 1) i j * (f.val q).ofLp j) = _
  simp [spinWeight_one]

private theorem restRotationMap_mul (n : ℕ) (g h : VacancySO3) (f : RestOccupation n) :
    restRotationMap n (g * h) f = restRotationMap n g (restRotationMap n h f) := by
  apply Subtype.ext
  apply Lp.ext
  let R (k : VacancySO3) := (tripleMatrixRotation k).val
  filter_upwards [ae_restRotationMap n (g * h) f, ae_restRotationMap n g (restRotationMap n h f),
    (occupationRestMeasure_rotation (tripleMatrixRotation g⁻¹) n).quasiMeasurePreserving.ae
      (ae_restRotationMap n h f)] with q h₁ h₂ h₃
  change (restRotationMap n h f).val (R g⁻¹ ∘ q) =
    WithLp.toLp 2 (spinMix (R h) (f.val (R h⁻¹ ∘ (R g⁻¹ ∘ q))).ofLp) at h₃
  rw [h₁, h₂, h₃]
  have he : R (g * h)⁻¹ ∘ q = R h⁻¹ ∘ (R g⁻¹ ∘ q) := by
    funext i
    simp only [R, mul_inv_rev, tripleMatrixRotation_mul, comp_apply, LinearIsometryEquiv.trans_apply]
  rw [he]
  apply WithLp.ofLp_injective 2
  funext i
  let v := (f.val (R h⁻¹ ∘ (R g⁻¹ ∘ q))).ofLp
  change (∑ j, spinWeight (BindingInternalRotation.spatial (g*h)) i j * v j) =
    ∑ k, spinWeight (BindingInternalRotation.spatial g) i k *
      ∑ j, spinWeight (BindingInternalRotation.spatial h) k j * v j
  simp only [spinWeight_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Physical rest rotation, with simultaneous momentum pullback and the two tensor
indices of each leg rotated. -/
def restOccupationRotation (n : ℕ) (g : VacancySO3) : RestOccupation n ≃ₗᵢ[ℂ] RestOccupation n :=
  LinearIsometryEquiv.ofSurjective (restRotationMap n g) fun f =>
    ⟨restRotationMap n g⁻¹ f, by rw [← restRotationMap_mul, mul_inv_cancel, restRotationMap_one]⟩

theorem ae_restOccupationRotation (n : ℕ) (g : VacancySO3) (f : RestOccupation n) :
    ⇑(restOccupationRotation n g f).val =ᵐ[occupationRestMeasure n]
      fun q => WithLp.toLp 2 (spinMix (tripleMatrixRotation g).val
        (f.val ((tripleMatrixRotation g⁻¹).val ∘ q)).ofLp) :=
  ae_restRotationMap n g f

theorem restOccupationRotation_mul (n : ℕ) (g h : VacancySO3) (f : RestOccupation n) :
    restOccupationRotation n (g*h) f = restOccupationRotation n g (restOccupationRotation n h f) :=
  restRotationMap_mul n g h f

end QG.Scalar.Scattering.AnnularFrame
