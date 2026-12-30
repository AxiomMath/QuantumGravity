import QG.Scalar.Measurements.Stations.Pulses.StationMomentBracket
import QG.Scalar.Measurements.Stations.Pulses.StationMomentShift
import QG.Scalar.Measurements.Stations.Pulses.StationPulseRank

noncomputable section

open QG.ScalarModel QG.Canonical.StationFlags
open scoped BigOperators Classical Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open private pulseSymplecticNorm_le_one from QG.Scalar.Measurements.Stations.Pulses.StationPulseMidpoint
open private pulseMidNormMulThree from QG.Scalar.Measurements.Stations.Pulses.StationPulseMidBound
open private stationPulseRank_add stationPulseRank_sub
  from QG.Scalar.Measurements.Stations.Pulses.StationPulseRank

set_option autoImplicit false

variable {ι : Type} [Fintype ι]

/-- The odd second coefficient including the commutator of the first coefficients. -/
def stationPulseOddMatrix (M N P Q : Matrix (AxisIndex ι) (AxisIndex ι) ℝ) :=
  (1/2:ℝ) • (P - Q) + (N * symplecticMatrix ι * M - M * symplecticMatrix ι * N)

theorem stationPulseOddMatrix_cost
    (M N P Q : Matrix (AxisIndex ι) (AxisIndex ι) ℝ)
    (hm : Mᵀ = M) (hn : Nᵀ = N) (hp : Pᵀ = P) (hq : Qᵀ = Q)
    {d : ℕ} (rm : M.rank ≤ d) (rn : N.rank ≤ d) (rp : P.rank ≤ d) (rq : Q.rank ≤ d)
    {A B : ℝ} (hM : ‖M‖ ≤ A) (hN : ‖N‖ ≤ A) (hP : ‖P‖ ≤ B) (hQ : ‖Q‖ ≤ B) :
    let Z := stationPulseOddMatrix M N P Q
    Zᵀ = Z ∧ Z.rank ≤ 4*d ∧ ‖Z‖ ≤ B + 2*A^2 := by
  intro Z
  let J := symplecticMatrix ι
  let T := (1/2:ℝ) • (P - Q)
  let U := N * J * M
  let V := M * J * N
  have hUrank : U.rank ≤ d := (Matrix.rank_mul_le_right _ _).trans rm
  have hVrank : V.rank ≤ d := (Matrix.rank_mul_le_right _ _).trans rn
  have hTrank : T.rank ≤ d + d := by
    dsimp only [T]
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (by norm_num : (1/2:ℝ) ≠ 0))]
    exact (stationPulseRank_sub _ _).trans (add_le_add rp rq)
  have hJ : ‖J‖ ≤ 1 := pulseSymplecticNorm_le_one ι
  have hA : 0 ≤ A := (norm_nonneg M).trans hM
  have hProduct (C D : Matrix (AxisIndex ι) (AxisIndex ι) ℝ)
      (hC : ‖C‖ ≤ A) (hD : ‖D‖ ≤ A) : ‖C * J * D‖ ≤ A^2 := calc
    _ ≤ ‖C‖ * ‖J‖ * ‖D‖ := pulseMidNormMulThree _ _ _
    _ ≤ A * 1 * A := by gcongr
    _ = _ := by ring
  have hTnorm : ‖T‖ ≤ B := by
    dsimp only [T]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    apply (mul_le_mul_of_nonneg_left ((norm_sub_le P Q).trans (add_le_add hP hQ))
      (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq
    ring
  change (T + (U - V))ᵀ = T + (U - V) ∧ (T + (U - V)).rank ≤ 4*d ∧
    ‖T + (U - V)‖ ≤ B + 2*A^2
  refine ⟨?_, ?_, ?_⟩
  · simp only [T, U, V, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_mul, hm, hn, hp, hq, show Jᵀ = -J from station_symplectic_transpose ι,
      Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]
    abel
  · exact ((stationPulseRank_add _ _).trans
      (add_le_add hTrank ((stationPulseRank_sub _ _).trans (add_le_add hUrank hVrank)))).trans_eq
      (by ring)
  · calc
      _ ≤ ‖T‖ + (‖U‖ + ‖V‖) := (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
      _ ≤ B + (A^2 + A^2) := add_le_add hTnorm (add_le_add (hProduct N M hN hM) (hProduct M N hM hN))
      _ = _ := by ring

/-- On the number core the scalar shifts cancel in the commutator, leaving the odd quadratic. -/
theorem stationPulseOddMatrix_action {H K : Hilbert} {V : (ι → ℕ) → K.E → H.E}
    {R : AxisIndex ι → Module.End ℂ H.E} (h : StationMomentLadder V R)
    (hR : ∀ i u, u ∈ stationMomentCore V → R i u ∈ stationMomentCore V)
    (M N P Q : Matrix (AxisIndex ι) (AxisIndex ι) ℝ)
    (hm : Mᵀ = M) (hn : Nᵀ = N) (μ ν : ℝ)
    (v : H.E) (hv : v ∈ stationMomentCore V) :
    let C := stationMomentShift R M μ
    let D := stationMomentShift R N ν
    (2:ℂ)⁻¹ • (stationMomentRaw R P v - stationMomentRaw R Q v) -
      (Complex.I/4) • (D (C v) - C (D v)) =
    stationMomentRaw R (stationPulseOddMatrix M N P Q) v := by
  intro C D
  let J := symplecticMatrix ι
  let T := N * J * M - M * J * N
  have hShift : D * C - C * D =
      stationMomentRaw R N * stationMomentRaw R M - stationMomentRaw R M * stationMomentRaw R N := by
    simp only [C, D, stationMomentShift, sub_mul, mul_sub, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, one_mul, mul_one, smul_sub, smul_smul, mul_comm (ν:ℂ) (μ:ℂ)]
    abel
  have hBracket : D (C v) - C (D v) = (4*Complex.I) • stationMomentRaw R T v := by
    calc
      _ = stationMomentRaw R N (stationMomentRaw R M v) -
          stationMomentRaw R M (stationMomentRaw R N v) := by
        simpa only [LinearMap.sub_apply, Module.End.mul_apply] using
          congrArg (fun E : Module.End ℂ H.E => E v) hShift
      _ = _ := (stationMomentBracket h hR N M hn hm v hv).2
  have hHalf : ((↑(1/2:ℝ)):ℂ) = (2:ℂ)⁻¹ := by norm_num
  have hRaw : stationMomentRaw R (stationPulseOddMatrix M N P Q) =
      (2:ℂ)⁻¹ • (stationMomentRaw R P - stationMomentRaw R Q) + stationMomentRaw R T := by
    change stationMomentRaw R ((1/2:ℝ) • (P - Q) + T) = _
    simp only [stationMomentRaw, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, hHalf, add_smul, sub_smul,
      mul_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum]
  have hScalar : (Complex.I/4) * (4*Complex.I) = -1 := calc
    _ = Complex.I^2 := by ring
    _ = _ := Complex.I_sq
  rw [hBracket, smul_smul, hScalar, neg_one_smul, sub_neg_eq_add, hRaw,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply]

end QG.Scalar.Measurements.Stations
