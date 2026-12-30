import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPositionRowChart
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationColumnAgreement

/-! At fixed anchor the two exterior momentum integrations are exactly
the diagonal spin pairing of the measured Fourier columns. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Removal Recognition
open private crossProduct from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSquaredSlots
open private installedCrossProduct_preserving from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledAnchorChart

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [SFinite ν]

/-- The spin contraction is diagonal in the two original exterior
Cartesian spins. The coefficient (M) is independent of both exterior modes. -/
theorem responseCalibration_positionAnchor_fubini
    (M : Z → ℂ) (u v : Z → ResponseCalibrationOutsideMode → ℂ)
    (h : Integrable (fun p : Z × (ResponseCalibrationOutsideMode × ResponseCalibrationOutsideMode) =>
      if p.2.1.2 0 = p.2.2.2 0 then M p.1 * conj (u p.1 p.2.1) * v p.1 p.2.2 else 0)
      (ν.prod (responseCalibrationOutsideModeMeasure.prod responseCalibrationOutsideModeMeasure))) :
    (∫ p : Z × (ResponseCalibrationOutsideMode × ResponseCalibrationOutsideMode),
      (if p.2.1.2 0 = p.2.2.2 0 then M p.1 * conj (u p.1 p.2.1) * v p.1 p.2.2 else 0)
      ∂ν.prod (responseCalibrationOutsideModeMeasure.prod responseCalibrationOutsideModeMeasure)) =
    ∫ z, ∑ d : Spins 1,
      M z * conj (∫ q : Space3, u z (q,d)) * (∫ q : Space3, v z (q,d)) ∂ν := by
  rw [integral_prod _ h]
  apply integral_congr_ae
  filter_upwards [h.prod_right_ae] with z hz
  let μ : Measure Space3 := volume
  let σ : Measure (Spins 1) := count
  let J : (Spins 1 × Spins 1) × (Space3 × Space3) ≃ᵐ
      ResponseCalibrationOutsideMode × ResponseCalibrationOutsideMode :=
    (crossProduct (A := Spins 1) (B := Spins 1) (C := Space3) (D := Space3)).trans
      (MeasurableEquiv.prodComm.prodCongr MeasurableEquiv.prodComm)
  have hJ : MeasurePreserving J ((σ.prod σ).prod (μ.prod μ))
      (responseCalibrationOutsideModeMeasure.prod responseCalibrationOutsideModeMeasure) :=
    (measurePreserving_swap.prod measurePreserving_swap).comp
      (installedCrossProduct_preserving σ σ μ μ)
  let F (p : ResponseCalibrationOutsideMode × ResponseCalibrationOutsideMode) :=
      if p.1.2 0 = p.2.2 0 then M z * conj (u z p.1) * v z p.2 else 0
  change (∫ p, F p ∂responseCalibrationOutsideModeMeasure.prod responseCalibrationOutsideModeMeasure) = _
  have hF : Integrable (fun p => F (J p)) ((σ.prod σ).prod (μ.prod μ)) :=
    hJ.integrable_comp_of_integrable hz
  rw [← hJ.integral_comp' F, integral_prod _ hF]
  have hcount : σ.prod σ = count := by
    apply Measure.ext_of_singleton
    intro p
    rw [show {p} = {p.1} ×ˢ {p.2} from singleton_prod_singleton.symm, prod_prod]
    simp [σ]
  rw [hcount, integral_count, ← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_eq_single d]
  · change (∫ q : Space3 × Space3, (if d 0 = d 0 then
      M z * conj (u z (q.1,d)) * v z (q.2,d) else 0) ∂μ.prod μ) = _
    simp only [ite_true]
    have hf (q : Space3 × Space3) :
        M z * conj (u z (q.1,d)) * v z (q.2,d) =
          M z * (conj (u z (q.1,d)) * v z (q.2,d)) := by ring
    simp_rw [hf]
    rw [integral_const_mul]
    rw [integral_prod_mul (fun q : Space3 => conj (u z (q,d))) (fun q : Space3 => v z (q,d))]
    rw [integral_conj, mul_assoc]
  · intro e _ hne
    have hde : d 0 ≠ e 0 := by
      intro he
      apply hne
      funext q
      have hq : q = 0 := Fin.eq_zero q
      simpa only [hq] using he.symm
    change (∫ q : Space3 × Space3, (if d 0 = e 0 then
      M z * conj (u z (q.1,d)) * v z (q.2,e) else 0) ∂μ.prod μ) = 0
    simp [hde]
  · simp

end QG.Scalar.Fields
