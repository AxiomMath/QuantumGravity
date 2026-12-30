import QG.Scalar.BlackHoles.Records.Outgoing.ClockParseval

/-! Lebesgue normalization of finite Fourier polynomials on a full period. -/

open MeasureTheory Set

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Synthesize finitely many modes in the Lebesgue-normalized exponential basis,
with each character evaluated in the absolute time coordinate. -/
noncomputable def stationWavePolynomial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : ℝ) (S : Finset ℤ) (x : ℤ → E) (s : ℝ) : E :=
  (Real.sqrt T)⁻¹ • ∑ n ∈ S, fourier n (s : AddCircle T) • x n

/-- The squared Lebesgue norm over any full period is the sum of the squared
norms of the finitely many coefficients. -/
theorem stationWavePolynomial_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {a l : ℝ} (ha : a < l) (S : Finset ℤ) (x : ℤ → E) :
    (∫ s in a..l, ‖stationWavePolynomial (l-a) S x s‖^2) = ∑ n ∈ S, ‖x n‖^2 := by
  let T := l - a
  have hT : 0 < T := sub_pos.mpr ha
  let : Fact (0 < T) := ⟨hT⟩
  let G (m : ℤ) (t : AddCircle T) : E := fourier m t • x m
  let F : AddCircle T → E := ∑ m ∈ S, G m
  have hGc (m : ℤ) : Continuous (G m) :=
    (map_continuous (fourier m)).smul continuous_const
  have hG (m n : ℤ) : fourierCoeff (G m) n = ((Pi.single m (1 : ℂ) : ℤ → ℂ) n) • x m := by
    calc
      fourierCoeff (G m) n = fourierCoeff (T := T) (fourier m) n • x m := by
        simp only [fourierCoeff, G, smul_smul, smul_eq_mul, integral_smul_const]
      _ = _ := by rw [fourierCoeff_fourier]
  have hF (n : ℤ) : fourierCoeff F n = if n ∈ S then x n else 0 := by
    unfold F
    rw [fourierCoeff.sum S G (fun m _ => (hGc m).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), Finset.sum_apply]
    simp only [hG, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq]
  have hInterval (n : ℤ) :
      fourierCoeffOn ha (fun s : ℝ => F (s : AddCircle T)) n = fourierCoeff F n := by
    rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral F n a]
    have hend : a + T = l := by dsimp [T]; ring
    rw [hend]
  have hCoeff (n : ℤ) :
      Records.clockColumnCoeffOn ha (stationWavePolynomial T S x) n =
        if n ∈ S then x n else 0 := by
    let c : ℂ := ((Real.sqrt T)⁻¹ : ℝ)
    have hWave : stationWavePolynomial T S x = c • (fun s : ℝ => F (s : AddCircle T)) := by
      funext s
      simp only [stationWavePolynomial, c, F, G, Pi.smul_apply, Finset.sum_apply,
        RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl
    rw [Records.clockColumnCoeffOn, hWave, fourierCoeffOn.const_smul, hInterval, hF]
    change Real.sqrt T • (c • (if n ∈ S then x n else 0)) = _
    rw [show c • (if n ∈ S then x n else 0) =
        (Real.sqrt T)⁻¹ • (if n ∈ S then x n else 0) by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl]
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hT).ne', one_smul]
  have hCont : Continuous (stationWavePolynomial T S x) := by
    unfold stationWavePolynomial
    exact continuous_const.smul (continuous_finsetSum S fun m _ =>
      (hGc m).comp (AddCircle.continuous_mk' _))
  have hMem : MemLp (stationWavePolynomial T S x) 2 (volume.restrict (Ioc a l)) := by
    apply MemLp.of_bound hCont.aestronglyMeasurable
      (‖(Real.sqrt T)⁻¹‖ * ∑ m ∈ S, ‖x m‖)
    apply ae_of_all
    intro s
    rw [stationWavePolynomial, norm_smul]
    gcongr
    calc
      _ ≤ ∑ m ∈ S, ‖fourier m (s : AddCircle T) • x m‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
  rw [← (Records.hasSum_sq_clockColumnCoeffOn ha hMem).tsum_eq]
  refine (tsum_eq_sum (s := S) fun n hn => ?_).trans (Finset.sum_congr rfl fun n hn => ?_)
  · rw [hCoeff, ite_eq_right hn]
    simp
  · rw [hCoeff, ite_eq_left hn]

end QG.Scalar.Measurements.Stations
