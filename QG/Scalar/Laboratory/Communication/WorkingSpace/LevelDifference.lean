import QG.Scalar.Laboratory.Communication.WorkingSpace.RowDifferenceRules
import QG.Scalar.Laboratory.Communication.WorkingSpace.LevelRisePrice

/-! Common circle and Gaussian integrals transfer a Weyl difference to
the level rise, its adjoint and the vacuum projection. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Approximation Oscillator Fields
open QG.Scalar.Binding.ReceiptPrecursorSwapComparison (vacuumProjection)

private theorem weylPath_comparison {H : Hilbert} {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {r d n : ℕ} {E : Spectrum H} {U : Unitary H H} {C δ : ℝ}
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (A A' : PlaneAction H r)
    (hW : ∀ z, RowPrice E n n (C * (1 + ‖z‖) ^ d) (unitaryOp (A'.W z)))
    (hDiff : ∀ z, RowDifference E U n (δ * (1 + ‖z‖) ^ d)
      (unitaryOp (A.W z)) (unitaryOp (A'.W z)))
    (k : Y → ℂ) (p : Y → PhaseSpace r) (T S : Op H)
    (hT : ∀ v, T v = ∫ t, k t • A.W (p t) v ∂μ)
    (hS : ∀ v, S v = ∫ t, k t • A'.W (p t) v ∂μ)
    (hI : ∀ v, Integrable (fun t => k t • A.W (p t) v) μ)
    (hI' : ∀ v, Integrable (fun t => k t • A'.W (p t) v) μ)
    (hMoment : Integrable (fun t => ‖k t‖ * (1 + ‖p t‖) ^ d) μ) {M : ℝ}
    (hM : (∫ t, ‖k t‖ * (1 + ‖p t‖) ^ d ∂μ) ≤ M) :
    ‖T‖ ≤ M ∧ RowPrice E n n (M * C) S ∧ RowDifference E U n (M * δ) T S := by
  let J := ∫ t, ‖k t‖ * (1 + ‖p t‖)^d ∂μ
  have hMoment₀ : 0 ≤ J := integral_nonneg fun t => by positivity
  have hWeighted (q : ℝ) : Integrable (fun t => ‖k t‖ * (q * (1 + ‖p t‖)^d)) μ := by
    simpa only [mul_left_comm ‖_‖ q] using hMoment.const_mul q
  have hInt (q : ℝ) : (∫ t, ‖k t‖ * (q * (1 + ‖p t‖)^d) ∂μ) = J * q := by
    calc
      _ = q * J := by simp only [J, mul_left_comm ‖_‖ q, integral_const_mul]
      _ = J * q := mul_comm _ _
  refine ⟨T.opNorm_le_bound (hMoment₀.trans hM) (fun v => ?_), ?_, ?_⟩
  · rw [hT]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ t, (‖k t‖ * (1 + ‖p t‖)^d) * ‖v‖ ∂μ := by
        refine integral_mono_ae (hI v).norm (hMoment.mul_const _) (ae_of_all _ fun t => ?_)
        change ‖k t • A.W (p t) v‖ ≤ (‖k t‖ * (1 + ‖p t‖)^d) * ‖v‖
        rw [norm_smul, (A.W (p t)).norm_map]
        have hOne : 1 ≤ 1 + ‖p t‖ := le_add_of_nonneg_right (norm_nonneg _)
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hOne)) (norm_nonneg _)
      _ = J * ‖v‖ := integral_mul_const _ _
      _ ≤ M * ‖v‖ := mul_le_mul_of_nonneg_right hM (norm_nonneg _)
  · have hh := RowPrice.integral μ k (fun t => unitaryOp (A'.W (p t))) S
        (fun t => C * (1 + ‖p t‖)^d) hS hI' (hWeighted C) (ae_of_all _ fun t => hW (p t))
    rw [hInt] at hh
    exact hh.mono_const (mul_le_mul_of_nonneg_right hM hC)
  · have hh := RowDifference.integral μ k (fun t => unitaryOp (A.W (p t)))
        (fun t => unitaryOp (A'.W (p t))) T S (fun t => δ * (1 + ‖p t‖)^d)
        hT hS hI hI' (hWeighted δ) (ae_of_all _ fun t => hDiff (p t))
    rw [hInt] at hh
    exact hh.mono_const (mul_le_mul_of_nonneg_right hM hδ)

/-- One polynomial constant on phase space suffices for both signed
circle paths and the Gaussian vacuum coefficient. -/
theorem levelPlane_uniformDifference (d : ℕ) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ {H : Hilbert} (E : Spectrum H) (U : Unitary H H)
      (n : ℕ) (C δ : ℝ), 1 ≤ C → 0 ≤ δ →
      ∀ (A A' : PlaneAction H (1 + 0)) (B : Resolution 1 0),
        (∀ z, RowPrice E n n (C * (1 + ‖z‖)^d) (unitaryOp (A'.W z))) →
        (∀ z, RowDifference E U n (δ * (1 + ‖z‖)^d)
          (unitaryOp (A.W z)) (unitaryOp (A'.W z))) →
        (∀ k : ℕ, let M := G * (1 + (k : ℝ))^(d + 1)
          (‖levelRise A B k‖ ≤ M ∧ RowPrice E n n (M * C) (levelRise A' B k) ∧
            RowDifference E U n (M * δ) (levelRise A B k) (levelRise A' B k)) ∧
          (‖(levelRise A B k).adjoint‖ ≤ M ∧
            RowPrice E n n (M * C) (levelRise A' B k).adjoint ∧
            RowDifference E U n (M * δ) (levelRise A B k).adjoint (levelRise A' B k).adjoint)) ∧
        (‖vacuumProjection A‖ ≤ G ∧ RowPrice E n n (G * C) (vacuumProjection A') ∧
          RowDifference E U n (G * δ) (vacuumProjection A) (vacuumProjection A')) := by
  obtain ⟨D, _, hD⟩ := levelCircle_weighted_bound d
  let J := ∫ z : PhaseSpace (1 + 0), ‖gaussianVacuumCoeff (1 + 0) z‖ * (1 + ‖z‖)^d
  let G := max 1 (max D J)
  have hDG : D ≤ G := (le_max_left D J).trans (le_max_right 1 _)
  have hJG : J ≤ G := (le_max_right D J).trans (le_max_right 1 _)
  refine ⟨G, le_max_left _ _, ?_⟩
  intro H E U n C δ hC hδ A A' B hW hDiff
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  constructor
  · intro k
    let μ := volume.restrict (Icc (0 : ℝ) (2 * Real.pi))
    have hM : (∫ t, ‖levelCoeff k t‖ * (1 + ‖levelPath B k t‖)^d ∂μ) ≤
        G * (1 + (k : ℝ))^(d + 1) :=
      (hD B k).trans (mul_le_mul_of_nonneg_right hDG (by positivity))
    constructor
    · exact weylPath_comparison (μ := μ) hC₀ hδ A A' hW hDiff (levelCoeff k) (levelPath B k)
        (levelRise A B k) (levelRise A' B k) (levelRise_apply A B k) (levelRise_apply A' B k)
        (fun v => (levelRise_integrand A B k v).2) (fun v => (levelRise_integrand A' B k v).2)
        (levelCircle_weighted_integrable B k d) hM
    · refine weylPath_comparison (μ := μ) hC₀ hδ A A' hW hDiff (fun t => conj (levelCoeff k t))
        (fun t => -levelPath B k t) (levelRise A B k).adjoint (levelRise A' B k).adjoint
        (levelRise_adjoint_apply A B k) (levelRise_adjoint_apply A' B k)
        (fun v => (levelRise_adjoint_integrand A B k v).2)
        (fun v => (levelRise_adjoint_integrand A' B k v).2) ?_ ?_
      · simpa only [Complex.norm_conj, norm_neg, IntegrableOn, μ] using
          levelCircle_weighted_integrable B k d
      · simpa only [Complex.norm_conj, norm_neg] using hM
  · exact weylPath_comparison hC₀ hδ A A' hW hDiff (gaussianVacuumCoeff (1 + 0)) id
      (vacuumProjection A) (vacuumProjection A') (vacuumProjection_apply_integral A)
      (vacuumProjection_apply_integral A') (fun v => (vacuumProjection_integrand A v).2)
      (fun v => (vacuumProjection_integrand A' v).2) (gaussianVacuum_weighted_integrable (1 + 0) d) hJG

end QG.Scalar.Measurements.Laboratory
