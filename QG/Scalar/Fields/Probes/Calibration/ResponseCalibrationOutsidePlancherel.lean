import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpectators
import QG.Scalar.Geometry.Dirichlet.Fourier

/-! Unitary angular inverse Fourier transform in the one removed variable. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel
open private fourierNormalization from QG.Scalar.Geometry.Dirichlet.Fourier

/-- The Fourier convention uses positive inverse phase and the unitary three-dimensional
angular normalization. -/
def responseCalibrationOutsideFourier (f : Space3 → ℂ) (b : Space3) : ℂ :=
  (fourierNormalization : ℂ) * regularRemovedFourier f (-b)

private theorem outsideNormalization_nonneg : 0 ≤ fourierNormalization := by
  unfold fourierNormalization
  positivity

private theorem outsideNormalization_sq_mul : fourierNormalization ^ 2 * (2 * Real.pi)^3 = 1 := by
  have hpos : 0 < 2 * Real.pi := by positivity
  unfold fourierNormalization
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
  norm_num only [Nat.cast_ofNat]
  rw [Real.rpow_neg hpos.le]
  norm_num only [Real.rpow_ofNat]
  exact inv_mul_cancel₀ (pow_ne_zero _ hpos.ne')

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

private theorem outsideRaw_plancherel {f : Space3 → ℂ} {u : X × Space3 → ℂ}
    (hf : MemLp f 2 volume) (hu : MemLp u 2 (μ.prod volume)) {M : ℝ}
    (hSup : ∀ᵐ k ∂volume, ‖f k‖ ≤ M) :
    let z (p : X × Space3) := conj (f p.2) * u p
    let R (p : X × Space3) := regularRemovedFourier (fun k => z (p.1, k)) p.2
    MemLp R 2 (μ.prod volume) ∧
      (∫ p, ‖R p‖ ^ 2 ∂μ.prod volume) = (2 * Real.pi) ^ 3 * ∫ p, ‖z p‖ ^ 2 ∂μ.prod volume := by
  intro z R
  have hR : MemLp R 2 (μ.prod volume) := (relativeEntry_countContact_spectators hf hu hSup).1
  have hz : MemLp z 2 (μ.prod volume) := by
    have hMf := hf.star.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := (volume : Measure Space3)))
    refine (hu.norm.const_mul M).mono' (hMf.mul hu.aestronglyMeasurable) ?_
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ)
      (ν := (volume : Measure Space3))).ae hSup] with p hp
    simpa only [z, norm_mul, Complex.norm_conj] using mul_le_mul_of_nonneg_right hp (norm_nonneg (u p))
  have huI := hu.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hrows : ∀ᵐ x ∂μ, MemLp (fun k => u (x,k)) 2 volume := by
    filter_upwards [hu.aestronglyMeasurable.prodMk_left, huI.prod_right_ae] with _ hx hi
    exact (memLp_two_iff_integrable_sq_norm hx).mpr hi
  have hRowEq : ∀ᵐ x ∂μ, (∫ b, ‖R (x,b)‖^2) = (2 * Real.pi)^3 * ∫ k, ‖z (x,k)‖^2 := by
    filter_upwards [hrows] with x hx
    have hz₁ : Integrable (fun k => z (x,k)) := hf.star.integrable_mul hx
    have hz₂ : MemLp (fun k => z (x,k)) 2 volume := by
      refine (hx.norm.const_mul M).mono' (hf.star.aestronglyMeasurable.mul hx.aestronglyMeasurable) ?_
      filter_upwards [hSup] with k hk
      simpa only [z, norm_mul, Complex.norm_conj] using mul_le_mul_of_nonneg_right hk (norm_nonneg (u (x,k)))
    exact (regularRemovedFourier_plancherel hz₁ hz₂).2
  have hEq : (∫ p, ‖R p‖^2 ∂μ.prod volume) = (2 * Real.pi)^3 * ∫ p, ‖z p‖^2 ∂μ.prod volume := calc
    _ = ∫ x, ∫ b, ‖R (x,b)‖^2 ∂volume ∂μ := integral_prod _ (hR.integrable_norm_pow (by decide))
    _ = ∫ x, (2 * Real.pi)^3 * ∫ k, ‖z (x,k)‖^2 ∂volume ∂μ := integral_congr_ae hRowEq
    _ = _ := by rw [integral_const_mul, integral_prod _ (hz.integrable_norm_pow (by decide))]
  exact ⟨hR, hEq⟩

private theorem outsideReflect_normalize {R : X × Space3 → ℂ} (hR : MemLp R 2 (μ.prod volume)) :
    let a (p : X × Space3) := (fourierNormalization : ℂ) * R (p.1, -p.2)
    MemLp a 2 (μ.prod volume) ∧
      (∫ p, ‖a p‖ ^ 2 ∂μ.prod volume) = fourierNormalization ^ 2 * ∫ p, ‖R p‖ ^ 2 ∂μ.prod volume := by
  intro a
  let N : X × Space3 ≃ᵐ X × Space3 := (MeasurableEquiv.refl X).prodCongr (MeasurableEquiv.neg Space3)
  have hN : MeasurePreserving N (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).prod (Measure.measurePreserving_neg volume)
  have ha : MemLp a 2 (μ.prod volume) := (hR.comp_measurePreserving hN).const_mul (fourierNormalization : ℂ)
  refine ⟨ha, ?_⟩
  have hA (p : X × Space3) : ‖a p‖^2 = fourierNormalization^2 * ‖R (N p)‖^2 := by
    change ‖(fourierNormalization : ℂ) * R (N p)‖^2 = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg outsideNormalization_nonneg, mul_pow]
  have hRep : (∫ p, ‖R (N p)‖^2 ∂μ.prod volume) = ∫ p, ‖R p‖^2 ∂μ.prod volume :=
    hN.integral_comp' (fun p => ‖R p‖^2)
  calc
    _ = ∫ p, fourierNormalization^2 * ‖R (N p)‖^2 ∂μ.prod volume :=
      integral_congr_ae (ae_of_all _ hA)
    _ = fourierNormalization^2 * ∫ p, ‖R (N p)‖^2 ∂μ.prod volume := integral_const_mul _ _
    _ = fourierNormalization^2 * ∫ p, ‖R p‖^2 ∂μ.prod volume := congrArg (fourierNormalization^2 * ·) hRep

/-- Exact squared norm in the original momentum and spectator product
measure. Only the removed variable is Fourier transformed. -/
theorem responseCalibration_outsideFourier_plancherel {f : Space3 → ℂ} {u : X × Space3 → ℂ}
    (hf : MemLp f 2 volume) (hu : MemLp u 2 (μ.prod volume)) {M : ℝ}
    (hSup : ∀ᵐ k ∂volume, ‖f k‖ ≤ M) :
    let z (p : X × Space3) := conj (f p.2) * u p
    let a (p : X × Space3) := responseCalibrationOutsideFourier (fun k => z (p.1,k)) p.2
    MemLp a 2 (μ.prod volume) ∧ (∫ p, ‖a p‖^2 ∂μ.prod volume) = ∫ p, ‖z p‖^2 ∂μ.prod volume := by
  intro z a
  let R (p : X × Space3) := regularRemovedFourier (fun k => z (p.1, k)) p.2
  obtain ⟨hR, hEq⟩ := outsideRaw_plancherel hf hu hSup
  obtain ⟨ha, hNorm⟩ := outsideReflect_normalize (R := R) hR
  refine ⟨ha, ?_⟩
  exact hNorm.trans (by rw [hEq, ← mul_assoc, outsideNormalization_sq_mul, one_mul])

end QG.Scalar.Fields
