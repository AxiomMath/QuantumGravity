import QG.Scalar.Laboratory.Communication.WorkingSpace.LevelIntegralPrice
import QG.Scalar.Laboratory.Communication.WorkingSpace.LevelMoments

/-! Row prices for the circle rise, its adjoint and the plane vacuum. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Approximation Oscillator Fields
open QG.Scalar.Binding.ReceiptPrecursorSwapComparison (vacuumProjection)

private theorem weylPath_rowPrice {H : Hilbert} {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {r d m : ℕ} {E : Spectrum H} {C : ℝ} (A : PlaneAction H r)
    (hW : ∀ z, RowPrice E m m (C * (1 + ‖z‖) ^ d) (unitaryOp (A.W z)))
    (k : Y → ℂ) (p : Y → PhaseSpace r) (T : Op H)
    (hT : ∀ v, T v = ∫ t, k t • A.W (p t) v ∂μ)
    (hI : ∀ v, Integrable (fun t => k t • A.W (p t) v) μ)
    (hMoment : Integrable (fun t => ‖k t‖ * (1 + ‖p t‖) ^ d) μ) :
    RowPrice E m m (C * (∫ t, ‖k t‖ * (1 + ‖p t‖) ^ d ∂μ)) T := by
  have he : (∫ t, ‖k t‖ * (C * (1 + ‖p t‖) ^ d) ∂μ) =
      C * (∫ t, ‖k t‖ * (1 + ‖p t‖) ^ d ∂μ) := by
    simp only [mul_left_comm ‖_‖ C, integral_const_mul]
  rw [← he]
  refine RowPrice.integral μ k (fun t => unitaryOp (A.W (p t))) T
    (fun t => C * (1 + ‖p t‖) ^ d) hT hI ?_ (ae_of_all _ fun t => hW (p t))
  simpa only [mul_left_comm ‖_‖ C] using hMoment.const_mul C

/-- One constant at each phase-space polynomial degree controls the two
circle rises and the Gaussian vacuum, uniformly in the spectral graph order. -/
theorem levelPlane_uniformPrice (d : ℕ) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ {H : Hilbert} (E : Spectrum H) (m : ℕ) (C : ℝ), 1 ≤ C →
      ∀ (A : PlaneAction H (1 + 0)) (B : Resolution 1 0),
        (∀ z, RowPrice E m m (C * (1 + ‖z‖) ^ d) (unitaryOp (A.W z))) →
        (∀ n : ℕ,
          RowPrice E m m ((G * C) * (1 + (n : ℝ)) ^ (d + 1)) (levelRise A B n) ∧
          RowPrice E m m ((G * C) * (1 + (n : ℝ)) ^ (d + 1)) (levelRise A B n).adjoint) ∧
        RowPrice E m m (G * C) (vacuumProjection A) := by
  obtain ⟨D, _, hD⟩ := levelCircle_weighted_bound d
  let J := ∫ z : PhaseSpace (1 + 0), ‖gaussianVacuumCoeff (1 + 0) z‖ * (1 + ‖z‖) ^ d
  let G := max 1 (max D J)
  have hDG : D ≤ G := (le_max_left D J).trans (le_max_right 1 _)
  have hJG : J ≤ G := (le_max_right D J).trans (le_max_right 1 _)
  refine ⟨G, le_max_left _ _, ?_⟩
  intro H E m C hC A B hW
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  constructor
  · intro n
    let μ := volume.restrict (Icc (0 : ℝ) (2 * Real.pi))
    have hBound : C * (∫ t, ‖levelCoeff n t‖ * (1 + ‖levelPath B n t‖) ^ d ∂μ) ≤
        (G * C) * (1 + (n : ℝ)) ^ (d + 1) := calc
      _ ≤ C * (D * (1 + (n : ℝ)) ^ (d + 1)) := mul_le_mul_of_nonneg_left (hD B n) hC₀
      _ ≤ C * (G * (1 + (n : ℝ)) ^ (d + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDG (by positivity)) hC₀
      _ = _ := by ring
    have hRise := weylPath_rowPrice (μ := μ) A hW (levelCoeff n) (levelPath B n)
      (levelRise A B n) (levelRise_apply A B n) (fun v => (levelRise_integrand A B n v).2)
      (levelCircle_weighted_integrable B n d)
    have hAdj := weylPath_rowPrice (μ := μ) A hW (fun t => conj (levelCoeff n t))
      (fun t => -levelPath B n t) (levelRise A B n).adjoint (levelRise_adjoint_apply A B n)
      (fun v => (levelRise_adjoint_integrand A B n v).2)
      (by simpa only [Complex.norm_conj, norm_neg, IntegrableOn, μ] using levelCircle_weighted_integrable B n d)
    exact ⟨hRise.mono_const hBound, hAdj.mono_const (by simpa only [Complex.norm_conj, norm_neg] using hBound)⟩
  · have hVac := weylPath_rowPrice A hW (gaussianVacuumCoeff (1 + 0)) id (vacuumProjection A)
      (vacuumProjection_apply_integral A) (fun v => (vacuumProjection_integrand A v).2)
      (gaussianVacuum_weighted_integrable (1 + 0) d)
    exact hVac.mono_const (by dsimp only [id]; rw [mul_comm G C]; exact mul_le_mul_of_nonneg_left hJG hC₀)

end QG.Scalar.Measurements.Laboratory
