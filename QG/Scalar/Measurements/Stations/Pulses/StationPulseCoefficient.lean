import QG.Scalar.Measurements.Stations.Pulses.StationPulseRank

noncomputable section

open QG.Canonical.StationFlags
open scoped Classical Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open private pulseSharpAdd pulseSharpSub pulseSharpSmul pulseSymplecticNorm_le_one
  from QG.Scalar.Measurements.Stations.Pulses.StationPulseMidpoint
open private stationPulseRank_add stationPulseRank_sub
  from QG.Scalar.Measurements.Stations.Pulses.StationPulseRank

set_option autoImplicit false

variable {α : Type} [Fintype α]

/-- The real quadratic coefficient associated to a symplectic-skew generator. -/
def stationPulseCoefficient (K : Matrix (AxisIndex α) (AxisIndex α) ℝ) :=
  (1/4:ℝ) • (K * (-symplecticMatrix α))

theorem stationPulseCoefficient_data (K : Matrix (AxisIndex α) (AxisIndex α) ℝ)
    (h : symplecticAdjoint K = -K) :
    let M := stationPulseCoefficient K
    Mᵀ = M ∧ (-4:ℝ) • (M * symplecticMatrix α) = -K ∧
    M.rank ≤ K.rank ∧ ‖M‖ ≤ (1/4)*‖K‖ := by
  intro M
  let J := symplecticMatrix α
  have hSym : J * Kᵀ = K * (-J) := by
    have hAdj : symplecticAdjoint K * (-J) = (-J) * Kᵀ := station_adjoint_mul_J K
    rw [h, Matrix.neg_mul, Matrix.neg_mul] at hAdj
    exact (neg_inj.mp hAdj).symm
  have hJ : (-J) * J = 1 := by
    rw [Matrix.neg_mul, show J * J = -1 from station_symplectic_sq α, neg_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ((1/4:ℝ) • (K * (-J)))ᵀ = (1/4:ℝ) • (K * (-J))
    simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_neg,
      show Jᵀ = -J from station_symplectic_transpose α, neg_neg, hSym]
  · change (-4:ℝ) • (((1/4:ℝ) • (K * (-J))) * J) = -K
    rw [Matrix.smul_mul, Matrix.mul_assoc, hJ, Matrix.mul_one, smul_smul]
    norm_num
  · dsimp only [M, stationPulseCoefficient]
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (by norm_num : (1/4:ℝ) ≠ 0))]
    exact Matrix.rank_mul_le_left _ _
  · change ‖(1/4:ℝ) • (K * (-J))‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _ ≤ ‖K‖ * ‖-J‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ _ := by
        rw [norm_neg]
        exact mul_le_of_le_one_right (norm_nonneg _) (pulseSymplecticNorm_le_one α)

private theorem stationPulseCoefficient_expansion
    (K₀ K₁ R : Matrix (AxisIndex α) (AxisIndex α) ℝ) (s : ℝ) :
    stationPulseCoefficient (K₀ + s • K₁ + s^2 • R) =
      stationPulseCoefficient K₀ + s • stationPulseCoefficient K₁ + s^2 • stationPulseCoefficient R := by
  simp only [stationPulseCoefficient, Matrix.add_mul, Matrix.smul_mul, smul_add, smul_smul]
  module

/-- The rescaled logarithm has an exact second-order expansion with a low-rank remainder. -/
theorem stationPulseCoefficient_split
    (K₀ K₁ L : Matrix (AxisIndex α) (AxisIndex α) ℝ)
    (h₀ : symplecticAdjoint K₀ = -K₀) (h₁ : symplecticAdjoint K₁ = -K₁)
    (hL : symplecticAdjoint L = -L)
    {d : ℕ} (r₀ : K₀.rank ≤ 3*d) (r₁ : K₁.rank ≤ 6*d) (rL : L.rank ≤ 3*d)
    {C ω : ℝ} (hC : 0 ≤ C) (hω : 0 ≤ ω) (s : ℝ)
    (h : ‖L - (s • K₀ + s^2 • K₁)‖ ≤ C * (ω * |s|)^3) :
    ∃ K R : Matrix (AxisIndex α) (AxisIndex α) ℝ,
      symplecticAdjoint K = -K ∧ symplecticAdjoint R = -R ∧ s • K = L ∧
      K = K₀ + s • K₁ + s^2 • R ∧
      stationPulseCoefficient K = stationPulseCoefficient K₀ +
        s • stationPulseCoefficient K₁ + s^2 • stationPulseCoefficient R ∧
      K.rank ≤ 3*d ∧ R.rank ≤ 12*d ∧ ‖R‖ ≤ C*ω^3 := by
  by_cases hs : s = 0
  · subst s
    have hZero : L = 0 := by simpa using h
    refine ⟨K₀, 0, h₀, by simp [symplecticAdjoint], by simp [hZero], by simp, by simp, r₀,
      by simp, ?_⟩
    simpa only [norm_zero] using mul_nonneg hC (pow_nonneg hω 3)
  · let U := L - (s • K₀ + s^2 • K₁)
    let K := s⁻¹ • L
    let R := (s^3)⁻¹ • U
    have hs₃ : s^3 ≠ 0 := pow_ne_zero _ hs
    have hKAdj : symplecticAdjoint K = -K := by
      simp only [K, pulseSharpSmul, hL, smul_neg]
    have hUAdj : symplecticAdjoint U = -U := by
      simp only [U, pulseSharpSub, pulseSharpAdd, pulseSharpSmul, hL, h₀, h₁, smul_neg]
      abel
    have hRAdj : symplecticAdjoint R = -R := by
      simp only [R, pulseSharpSmul, hUAdj, smul_neg]
    have hKScale : s • K = L := by
      dsimp only [K]
      rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
    have hRScale : s^3 • R = U := by
      dsimp only [R]
      rw [smul_smul, mul_inv_cancel₀ hs₃, one_smul]
    have hExpansion : K = K₀ + s • K₁ + s^2 • R := by
      have hScaled : s • K = s • (K₀ + s • K₁ + s^2 • R) := by
        rw [hKScale, smul_add, smul_add, smul_smul, smul_smul, ← pow_two,
          show s * s^2 = s^3 by ring, hRScale]
        dsimp only [U]
        abel
      simpa only [smul_smul, inv_mul_cancel₀ hs, one_smul] using
        congrArg (fun M : Matrix (AxisIndex α) (AxisIndex α) ℝ => s⁻¹ • M) hScaled
    have hCoeff : stationPulseCoefficient K =
        stationPulseCoefficient K₀ + s • stationPulseCoefficient K₁ + s^2 • stationPulseCoefficient R :=
      (congrArg stationPulseCoefficient hExpansion).trans (stationPulseCoefficient_expansion _ _ _ _)
    have hKRank : K.rank ≤ 3*d := by
      dsimp only [K]
      rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hs))]
      exact rL
    have hJetRank : (s • K₀ + s^2 • K₁).rank ≤ 3*d + 6*d := by
      apply (stationPulseRank_add _ _).trans
      rw [Matrix.rank_smul_of_mem_nonZeroDivisors K₀ (mem_nonZeroDivisors_of_ne_zero hs),
        Matrix.rank_smul_of_mem_nonZeroDivisors K₁ (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ hs))]
      exact add_le_add r₀ r₁
    have hRRank : R.rank ≤ 12*d := by
      dsimp only [R, U]
      rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hs₃))]
      exact ((stationPulseRank_sub _ _).trans (add_le_add rL hJetRank)).trans_eq (by ring)
    have hRNorm : ‖R‖ ≤ C*ω^3 := by
      dsimp only [R]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_pow]
      calc
        _ ≤ (|s|^3)⁻¹ * (C * (ω * |s|)^3) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = (C * ω^3) * ((|s|^3)⁻¹ * |s|^3) := by rw [mul_pow]; ring
        _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ (abs_ne_zero.mpr hs)), mul_one]
    exact ⟨K, R, hKAdj, hRAdj, hKScale, hExpansion, hCoeff, hKRank, hRRank, hRNorm⟩

end QG.Scalar.Measurements.Stations
