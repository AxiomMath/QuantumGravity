import QG.Scalar.Measurements.Stations.Readout.StationRowPrefix
import QG.Scalar.Measurements.Stations.Pulses.StationPulseMidBound

noncomputable section

open QG.Canonical.StationFlags
open scoped Classical Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private pulseSharpSub from QG.Scalar.Measurements.Stations.Pulses.StationPulseMidpoint
open private pulseMidNormMulThree from QG.Scalar.Measurements.Stations.Pulses.StationPulseMidBound

private theorem stationRowCompare_triangle {V : Type} [SeminormedAddCommGroup V]
    (A B C D : V) : ‖A - D‖ ≤ ‖A - B‖ + ‖B - C‖ + ‖D - C‖ := by
  calc
    _ ≤ ‖A - C‖ + ‖C - D‖ := norm_sub_le_norm_sub_add_norm_sub A C D
    _ ≤ _ := by
      rw [norm_sub_rev C D]
      exact add_le_add (norm_sub_le_norm_sub_add_norm_sub A B C) le_rfl

/-- Compare the chronological ports and every prefix in two perturbed row paths,
with independent aligned frames and incoming field matrices. -/
theorem stationRowCompare {M : ℝ} (hM : 1 ≤ M) :
    ∃ C ≥ (1:ℝ), ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
      (A G B H : Matrix (AxisIndex α) (AxisIndex β) ℝ)
      (Z : Matrix (AxisIndex γ) (AxisIndex β) ℝ),
    symplecticAdjoint A * A = 1 → symplecticAdjoint B * B = 1 →
    ‖A‖ ≤ M → ‖G‖ ≤ M → ‖B‖ ≤ M → ‖H‖ ≤ M → ‖Z‖ ≤ M →
    ∀ (r : β → ℕ) (L k : ℕ), (∀ i, r i < L) → L ≤ 2^k →
    ∀ {δ ν : ℝ}, ‖G-A‖ ≤ δ → ‖H-B‖ ≤ δ → ‖A-B‖ ≤ M*ν →
    δ ≤ ν → (k:ℝ)*(2*M*δ) ≤ ν → ν ≤ 1/2 →
    ∀ (P Q : ℕ → Matrix (AxisIndex γ) (AxisIndex α) ℝ),
    ‖P 0‖ ≤ M → ‖Q 0‖ ≤ M → ‖P 0-Q 0‖ ≤ M*ν →
    StationRowPath G Z r L P → StationRowPath H Z r L Q →
    ‖stationRowPorts G r P - stationRowPorts H r Q‖ ≤ C*ν ∧
    ∀ n ≤ L, ‖P n‖ ≤ C ∧ ‖Q n‖ ≤ C ∧ ‖P n-Q n‖ ≤ C*ν := by
  obtain ⟨C₀, hC₀, hPrefix⟩ := stationRowPrefix hM
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  let T := 2 * M^2
  let U := M + (M + M^2) * M + T * M
  let C := 2 * C₀ + T + U
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hC : 1 ≤ C := by dsimp only [C]; linarith
  have hCC : C₀ ≤ C := by dsimp only [C]; linarith
  have hCT : 2 * C₀ + T ≤ C := by dsimp only [C]; linarith
  have hCU : 2 * C₀ + U ≤ C := by dsimp only [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro α β γ _ _ _ A G B H Z hA hB ha hg hb hh hz r L k hr hL δ ν hdG hdH hab hδ hk hν
    P Q hp hq hpq hP hQ
  have hν0 : 0 ≤ ν := ((norm_nonneg _).trans hdG).trans hδ
  let X := P 0 * A
  let Y := Q 0 * B
  let R (n : ℕ) := Matrix.diagonal (fun i : AxisIndex β => if r i.1 < n then (1:ℝ) else 0)
  let F (n : ℕ) := P 0 + (Z - X) * R n * symplecticAdjoint A
  let K (n : ℕ) := Q 0 + (Z - Y) * R n * symplecticAdjoint B
  obtain ⟨_, hPG, _, hPF⟩ := hPrefix A G Z hA ha hg hz r L k hr hL hdG hδ hk hν P hp hP
  obtain ⟨_, hQH, _, hQK⟩ := hPrefix B H Z hB hb hh hz r L k hr hL hdH hδ hk hν Q hq hQ
  have hXY : ‖X - Y‖ ≤ T * ν := by
    have hEq : X - Y = (P 0 - Q 0) * A + Q 0 * (A - B) := by
      simp only [X, Y, Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [hEq]
    calc
      _ ≤ ‖(P 0 - Q 0) * A‖ + ‖Q 0 * (A - B)‖ := norm_add_le _ _
      _ ≤ ‖P 0 - Q 0‖ * ‖A‖ + ‖Q 0‖ * ‖A - B‖ :=
        add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ ≤ (M * ν) * M + M * (M * ν) :=
        add_le_add (mul_le_mul hpq ha (norm_nonneg _) (mul_nonneg hM0 hν0))
          (mul_le_mul hq hab (norm_nonneg _) hM0)
      _ = _ := by dsimp only [T]; ring
  have hAligned (n : ℕ) : ‖F n - K n‖ ≤ U * ν := by
    have hR : ‖R n‖ ≤ 1 := by
      dsimp only [R]
      rw [Matrix.l2_opNorm_diagonal]
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      split <;> simp
    have hRes : ‖Z - X‖ ≤ M + M^2 := by
      apply (norm_sub_le Z X).trans
      apply add_le_add hz
      rw [pow_two]
      exact (Matrix.l2_opNorm_mul (P 0) A).trans (mul_le_mul hp ha (norm_nonneg _) hM0)
    have hSharp : ‖symplecticAdjoint A - symplecticAdjoint B‖ ≤ M * ν := by
      rw [← pulseSharpSub, stationPulseSharpNorm]
      exact hab
    have hSharpB : ‖symplecticAdjoint B‖ ≤ M := (stationPulseSharpNorm B).trans_le hb
    have hYX : ‖Y - X‖ ≤ T * ν := (norm_sub_rev Y X).trans_le hXY
    have hEq : F n - K n = (P 0 - Q 0) +
        (Z - X) * R n * (symplecticAdjoint A - symplecticAdjoint B) +
        (Y - X) * R n * symplecticAdjoint B := by
      simp only [F, K, Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [hEq]
    calc
      _ ≤ ‖P 0 - Q 0‖ + ‖(Z - X) * R n * (symplecticAdjoint A - symplecticAdjoint B)‖ +
          ‖(Y - X) * R n * symplecticAdjoint B‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖P 0 - Q 0‖ + ‖Z - X‖ * ‖R n‖ * ‖symplecticAdjoint A - symplecticAdjoint B‖ +
          ‖Y - X‖ * ‖R n‖ * ‖symplecticAdjoint B‖ :=
        add_le_add (add_le_add le_rfl
          (pulseMidNormMulThree (Z - X) (R n) (symplecticAdjoint A - symplecticAdjoint B)))
          (pulseMidNormMulThree (Y - X) (R n) (symplecticAdjoint B))
      _ ≤ M * ν + (M + M^2) * 1 * (M * ν) + (T * ν) * 1 * M :=
        add_le_add (add_le_add hpq
          (mul_le_mul (mul_le_mul hRes hR (norm_nonneg _) (by positivity)) hSharp
            (norm_nonneg _) (by positivity)))
          (mul_le_mul (mul_le_mul hYX hR (norm_nonneg _) (mul_nonneg hT hν0)) hSharpB
            (norm_nonneg _) (by positivity))
      _ = _ := by dsimp only [U]; ring
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ ‖stationRowPorts G r P - X‖ + ‖X - Y‖ + ‖stationRowPorts H r Q - Y‖ :=
        stationRowCompare_triangle (stationRowPorts G r P) X Y (stationRowPorts H r Q)
      _ ≤ C₀ * ν + T * ν + C₀ * ν := add_le_add (add_le_add hPG hXY) hQH
      _ = (2 * C₀ + T) * ν := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCT hν0
  · intro n hn
    obtain ⟨hpNorm, hpDiff, _⟩ := hPF n hn
    obtain ⟨hqNorm, hqDiff, _⟩ := hQK n hn
    refine ⟨hpNorm.trans hCC, hqNorm.trans hCC, ?_⟩
    calc
      _ ≤ ‖P n - F n‖ + ‖F n - K n‖ + ‖Q n - K n‖ :=
        stationRowCompare_triangle (P n) (F n) (K n) (Q n)
      _ ≤ C₀ * ν + U * ν + C₀ * ν := add_le_add (add_le_add hpDiff (hAligned n)) hqDiff
      _ = (2 * C₀ + U) * ν := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCU hν0

end QG.Scalar.Measurements.Stations
