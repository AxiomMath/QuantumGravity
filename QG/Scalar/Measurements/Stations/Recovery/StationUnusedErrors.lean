import QG.Scalar.Measurements.NullFaces.Operators.FaceProjectedSwap
import QG.Scalar.Measurements.NullFaces.Operators.FaceUnusedSwap

/-! Choose a common energy cutoff and writer tolerance before fixing the
uniform Green tail tolerance for the unused-mode estimate. -/

open Set QG.ScalarModel

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory
open private faceProjectedSwapError_nonneg from QG.Scalar.Measurements.NullFaces.Operators.FaceProjectedSwap

set_option autoImplicit false

/-- The squared unused-mode displacement is at most `η` uniformly for
`k ∈ Icc 0 K`, with a single energy cutoff for both writer comparisons. -/
theorem stationUnusedErrors_exists (c : Constants) (E P R K : ℝ)
    (hE : 0 ≤ E) (_hR : 1 ≤ R) (hK : 0 ≤ K) {η : ℝ} (hη : 0 < η) :
    ∃ D > 0, ∃ δ > 0, ∃ ε > 0, ∀ k ∈ Icc 0 K,
      (faceUnusedDisplacementBound (Real.sqrt (E / D)) (δ + δ)
        ((Real.pi / 2) * faceProjectedSwapError c P (2 * D) R
          (fun _ => ((Real.sqrt 2)⁻¹ * k) * ε))) ^ 2 ≤ η := by
  let f (s : ℝ) := (faceUnusedDisplacementBound s s s) ^ 2
  have hf : Continuous f := by
    unfold f faceUnusedDisplacementBound
    fun_prop
  have hfZero : f 0 = 0 := by simp [f, faceUnusedDisplacementBound]
  obtain ⟨r, hr, hClose⟩ := Metric.continuousAt_iff.mp hf.continuousAt η hη
  let s := r / 2
  have hs : 0 < s := half_pos hr
  have hDist : dist s 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.le]
    exact half_lt_self hr
  have hfSmall : f s < η := by
    have h := hClose hDist
    rw [hfZero, Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h

  let D := (E + 1) / s ^ 2
  let δ := s / 2
  have hD : 0 < D := by
    dsimp [D]
    positivity
  have hδ : 0 < δ := half_pos hs
  have ht : Real.sqrt (E / D) ≤ s := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨hs.le, (div_le_iff₀ hD).mpr ?_⟩
    calc
      E ≤ E + 1 := by linarith
      _ = s ^ 2 * D := by
        dsimp only [D]
        field_simp
  have hd : δ + δ = s := by dsimp [δ]; ring

  let A := (Real.pi / 2) * faceProjectedSwapError c P (2 * D) R
    (fun _ => (Real.sqrt 2)⁻¹)
  have hA : 0 ≤ A :=
    mul_nonneg (by positivity)
      (faceProjectedSwapError_nonneg c (by positivity) (fun _ => by positivity))
  have hDenom : 0 < 1 + A * K := by positivity
  let ε := s / (1 + A * K)
  have hε : 0 < ε := div_pos hs hDenom
  refine ⟨D, hD, δ, hδ, ε, hε, ?_⟩
  intro k hk
  have hk₀ : 0 ≤ k := hk.1
  have hγEq :
      (Real.pi / 2) * faceProjectedSwapError c P (2 * D) R
        (fun _ => ((Real.sqrt 2)⁻¹ * k) * ε) = A * k * ε := by
    unfold A faceProjectedSwapError
    dsimp only
    ring
  have hγ : A * k * ε ≤ s := by
    calc
      A * k * ε ≤ (1 + A * K) * ε := by
        apply mul_le_mul_of_nonneg_right _ hε.le
        have hAK := mul_le_mul_of_nonneg_left hk.2 hA
        linarith
      _ = s := by
        dsimp only [ε]
        field_simp
  rw [hd, hγEq]
  have ht₀ := Real.sqrt_nonneg (E / D)
  have hBound : faceUnusedDisplacementBound (Real.sqrt (E / D)) s (A * k * ε) ≤
      faceUnusedDisplacementBound s s s := by
    have hSq := pow_le_pow_left₀ ht₀ ht 2
    have hRadicand : Real.sqrt ((Real.sqrt (E / D)) ^ 2 + 2 * s) ≤
        Real.sqrt (s ^ 2 + 2 * s) :=
      Real.sqrt_le_sqrt (add_le_add hSq le_rfl)
    unfold faceUnusedDisplacementBound
    linarith only [ht, hRadicand, hγ]
  exact (pow_le_pow_left₀ (by unfold faceUnusedDisplacementBound; positivity) hBound 2).trans
    hfSmall.le

end QG.Scalar.Measurements.Stations
