import QG.Scalar.Measurements.Stations.Waves.StationWaveSignedLists
import QG.Scalar.Measurements.Stations.Waves.StationWaveParseval

/-! The finite Fourier synthesis pairs with the same coefficients on each harmonic. -/

open MeasureTheory QG.ScalarModel.Null
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem clockColumnCoeffOn_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {a l : ℝ} (ha : a < l)
    {P : ℝ → E} (hP : Continuous P) (n : ℤ) (y : E) :
    ⟪Records.clockColumnCoeffOn ha P n, y⟫_ℂ =
      ∫ s in a..l, ⟪P s, (Real.sqrt (l-a))⁻¹ • (fourier n (s : AddCircle (l-a)) • y)⟫_ℂ := by
  let T := l-a
  let χ (s : ℝ) := fourier (-n) (s : AddCircle T)
  let G (s : ℝ) := χ s • P s
  let L : E →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp ((innerSL ℂ y).restrictScalars ℝ)
  have hL (u : E) : L u = ⟪u, y⟫_ℂ := inner_conj_symm u y
  have hχ : Continuous χ := (map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' T)
  have hG : IntervalIntegrable G volume a l := (hχ.smul hP).intervalIntegrable _ _
  have hT : 0 < T := sub_pos.mpr ha
  have hScale : Real.sqrt T * (1 / T) = (Real.sqrt T)⁻¹ := by
    field_simp [(Real.sqrt_pos.mpr hT).ne', hT.ne']
    nlinarith only [Real.sq_sqrt hT.le]
  rw [Records.clockColumnCoeffOn, fourierCoeffOn_eq_integral]
  change ⟪Real.sqrt T • ((1 / T : ℝ) • ∫ s in a..l, G s), y⟫_ℂ = _
  rw [smul_smul, hScale, ← hL, L.map_smul, ← L.intervalIntegral_comp_comm hG,
    ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [hL, G, χ, inner_smul_left, fourier_neg, Complex.conj_conj,
    RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, smul_eq_mul, T]

theorem stationWavePolynomialPair {a l : ℝ} (ha : a < l)
    (P : ModeIndex → ℝ → Lp ℝ 2 (volume : Measure ℝ)) (hc : ∀ m, Continuous (P m))
    (S : Finset (ModeIndex × ℤ)) (x : ModeIndex × ℤ → Lp ℂ 2 (volume : Measure ℝ)) :
    (∑ i ∈ S, ⟪stationWaveCoeff ha P i,x i⟫_ℂ) =
      ∑ m ∈ S.image Prod.fst, ∫ s in a..l, ⟪stationWaveComplex (P m s),
        stationWavePolynomial (l-a) (stationWaveFrequencies S m) (fun n => x (m,n)) s⟫_ℂ := by
  let T := l-a
  let Q (m : ModeIndex) := stationWaveComplex ∘ P m
  have hQ (m : ModeIndex) : Continuous (Q m) := stationWaveComplex.continuous.comp (hc m)
  have hPair (m : ModeIndex) :
      (∑ n ∈ stationWaveFrequencies S m, ⟪stationWaveCoeff ha P (m,n), x (m,n)⟫_ℂ) =
        ∫ s in a..l, ⟪Q m s, stationWavePolynomial T (stationWaveFrequencies S m)
          (fun n => x (m,n)) s⟫_ℂ := by
    have hIntegrable (n : ℤ) : IntervalIntegrable
        (fun s => ⟪Q m s, (Real.sqrt T)⁻¹ • (fourier n (s : AddCircle T) • x (m,n))⟫_ℂ)
        volume a l := by
      have hχ : Continuous (fun s : ℝ => fourier n (s : AddCircle T)) :=
        (map_continuous (fourier n)).comp (AddCircle.continuous_mk' T)
      have hColumn : Continuous (fun s : ℝ =>
          (Real.sqrt T)⁻¹ • (fourier n (s : AddCircle T) • x (m,n))) :=
        (hχ.smul continuous_const).const_smul (Real.sqrt T)⁻¹
      exact ((hQ m).inner (𝕜 := ℂ) hColumn).intervalIntegrable _ _
    calc
      _ = ∑ n ∈ stationWaveFrequencies S m, ∫ s in a..l,
          ⟪Q m s, (Real.sqrt T)⁻¹ • (fourier n (s : AddCircle T) • x (m,n))⟫_ℂ :=
        Finset.sum_congr rfl fun n _ => clockColumnCoeffOn_inner ha (hQ m) n (x (m,n))
      _ = ∫ s in a..l, ∑ n ∈ stationWaveFrequencies S m,
          ⟪Q m s, (Real.sqrt T)⁻¹ • (fourier n (s : AddCircle T) • x (m,n))⟫_ℂ :=
        (intervalIntegral.integral_finsetSum (fun n _ => hIntegrable n)).symm
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro s _
        change _ = ⟪Q m s, (Real.sqrt T)⁻¹ • ∑ n ∈ stationWaveFrequencies S m,
          fourier n (s : AddCircle T) • x (m,n)⟫_ℂ
        rw [Finset.smul_sum, inner_sum]
  have hMap : ∀ i ∈ S, Prod.fst i ∈ S.image Prod.fst :=
    fun i hi => Finset.mem_image_of_mem _ hi
  rw [← Finset.sum_fiberwise_of_maps_to hMap (fun i => ⟪stationWaveCoeff ha P i,x i⟫_ℂ)]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hInj : Set.InjOn (Prod.snd : ModeIndex × ℤ → ℤ) ↑(S.filter fun i => i.1 = m) := by
    intro i hi j hj hij
    exact Prod.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) hij
  change _ = ∫ s in a..l, ⟪Q m s, stationWavePolynomial T (stationWaveFrequencies S m)
    (fun n => x (m,n)) s⟫_ℂ
  rw [← hPair m, stationWaveFrequencies, Finset.sum_image hInj]
  exact Finset.sum_congr rfl fun i hi => by rw [← (Finset.mem_filter.mp hi).2]

end QG.Scalar.Measurements.Stations
