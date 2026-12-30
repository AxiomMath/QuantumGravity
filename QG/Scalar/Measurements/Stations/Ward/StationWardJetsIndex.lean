import QG.Scalar.Measurements.Stations.Ward.StationWardJets

/-! Convert the single-mode time jets to a joint degree and frequency bound. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

theorem stationWardJetsIndex {T h : ℝ} (ht : 0 < T)
    {ψ : QuotientPoint → ℝ} (cut : StationWaveWindow 0 T h ψ)
    (n : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ K > (0:ℝ), ∀ {c : Constants} {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {a τ b : ℝ} {p θ : Param}
      {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
      {H : Amp → FaceAffineL2 (B.D θ).B} {u v : QuotientPoint → ℝ}
      {C : StationRankCone D B θ u v H} {m : ℕ},
    C.WardJets ψ n m A → C.WardIndex ψ T n m K := by
  obtain ⟨Q, hQ, decay⟩ := stationWardWindowColumn ht cut n
  let K := (2 : ℝ)^n * Q * A + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro c x e χ hχ a τ b p θ D B H u v C m jets w hw Z hZ i k r hr
  let degreeWeight : ℝ := 1 + (i.degree : ℝ)
  let timeWeight : ℝ := 1 + |(k : ℝ)|
  let E := xNorm m (energyData c w)
  let column := stationWaveTimeColumn T (fun t => ψ (t,r)) (Z i) k r
  have hDegree : 0 < degreeWeight := by dsimp only [degreeWeight]; positivity
  have hEnergy : 0 ≤ E := Real.sqrt_nonneg _
  have hBudget : 0 ≤ A * E / degreeWeight^n :=
    div_nonneg (mul_nonneg hA hEnergy) (pow_nonneg hDegree.le _)
  have hColumn : timeWeight^n * ‖column‖ ≤ Q * (A * E / degreeWeight^n) :=
    decay hr hBudget (fun t h => jets w hw Z hZ i (t,r) h hr) k
  have hSplit : 1+1+(i.degree:ℝ)+|(k:ℝ)| ≤ 2 * degreeWeight * timeWeight := by
    dsimp only [degreeWeight, timeWeight]
    have hDegree₀ : 0 ≤ (i.degree : ℝ) := Nat.cast_nonneg _
    have hFrequency₀ : 0 ≤ |(k : ℝ)| := abs_nonneg _
    nlinarith only [hDegree₀, hFrequency₀, mul_nonneg hDegree₀ hFrequency₀]
  calc
    _ ≤ (2 * degreeWeight * timeWeight)^n * ‖column‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hSplit _) (norm_nonneg _)
    _ = ((2 : ℝ)^n * degreeWeight^n) * (timeWeight^n * ‖column‖) := by
      simp only [mul_pow, mul_assoc]
    _ ≤ ((2 : ℝ)^n * degreeWeight^n) * (Q * (A * E / degreeWeight^n)) :=
      mul_le_mul_of_nonneg_left hColumn (mul_nonneg (by positivity) (pow_nonneg hDegree.le _))
    _ = ((2 : ℝ)^n * Q * A) * E := by
      field_simp [hDegree.ne']
    _ ≤ K * E := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hEnergy

end QG.Scalar.Measurements.Stations
