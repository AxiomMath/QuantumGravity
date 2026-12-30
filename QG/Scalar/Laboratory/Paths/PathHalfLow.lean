import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail
import QG.Scalar.Integration.Placement.RelativeOrders
import QG.Scalar.Laboratory.Paths.PathHalfEnergy

/-! Combine the homogeneous low-energy bound with a shifted bound above a fixed cutoff. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Recognition Scattering QG.Spectral
open private rareReturn_spectral_compl from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail

/-- A homogeneous half-energy estimate on one positive low interval extends to
the full domain using shifted half-energy control above that interval. -/
theorem pathHalfEnergy_of_low {H : Hilbert} {E : Spectrum H} {U : Unitary H H} {d : ℝ}
    (hE : E.nonnegative) (hd : 0 < d)
    (shift : QG.Scalar.Integration.PowerOrderOn E U Set.univ (1/2) (1/2))
    (low : ∃ C ≥ (0 : ℝ), ∀ {v y : H.E}, E.P (Set.Iic d) v = v →
      Graph (E.mult (radialFockEnergySymbol 0 (1/2))) v y →
      ∃ z, Graph (E.mult (radialFockEnergySymbol 0 (1/2))) (U v) z ∧
        ‖z‖ ≤ C * ‖y‖) : PathHalfEnergy E U := by
  obtain ⟨C, hC, hLow⟩ := low
  obtain ⟨M, hM, hShift⟩ := shift
  let K := (1 + d⁻¹) ^ (1/2 : ℝ)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hMeas := radialFockEnergySymbol_measurable 0 (1/2)
  have hHomogeneous {e : ℝ} (he : 0 ≤ e) :
      ‖radialFockEnergySymbol 0 (1/2) e‖ = e ^ (1/2 : ℝ) := by
    simp only [radialFockEnergySymbol, zero_add, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg he _)]
  have hShifted {e : ℝ} (he : 0 ≤ e) : ‖powerSymbol (1/2) e‖ = (1 + e) ^ (1/2 : ℝ) := by
    simp only [powerSymbol, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one he) _)]
  refine ⟨C + M*K, by positivity, ?_⟩
  intro v y hy
  let vLow := E.P (Iic d) v
  let vHigh := E.P (Ioi d) v
  have hCap : E.P (Iic d) vLow = vLow := by
    exact DFunLike.congr_fun ((E.inter _ _ measurableSet_Iic measurableSet_Iic).symm.trans
      (by rw [inter_self])) v
  obtain ⟨a, ha, haNorm⟩ := hLow hCap (projectionGraph measurableSet_Iic hMeas hy)
  have hHigh := projectionGraph (measurableSet_Ioi (a := d)) hMeas hy
  have hHighLaw : ∀ᵐ e ∂E.law vHigh, d < e := by
    change ∀ᵐ e ∂E.law (E.P (Ioi d) v), e ∈ Ioi d
    rw [projLaw E measurableSet_Ioi]
    exact ae_restrict_mem measurableSet_Ioi
  obtain ⟨s, hs, hsNorm⟩ := graphOfDomination (powerMeas (1/2)) hMeas hHigh hK (by
    filter_upwards [hHighLaw] with e he
    have he₀ := hd.le.trans he.le
    have hInv := mul_le_mul_of_nonneg_left he.le (inv_nonneg.mpr hd.le)
    rw [inv_mul_cancel₀ hd.ne'] at hInv
    dsimp only [K]
    rw [hShifted he₀, hHomogeneous he₀, ← Real.mul_rpow (by positivity) he₀]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    rw [add_mul, one_mul, add_comm 1 e]
    exact add_le_add_right hInv e)
  obtain ⟨t, ht, htNorm⟩ := hShift vHigh (mem_univ _) s hs
  obtain ⟨b, hb, hbNorm⟩ := graphOfDomination hMeas (powerMeas (1/2)) ht zero_le_one (by
    filter_upwards [positiveAE hE (U vHigh)] with e he
    rw [hHomogeneous he, hShifted he, one_mul]
    exact Real.rpow_le_rpow he (by linarith) (by norm_num))
  have hLowNorm : ‖a‖ ≤ C * ‖y‖ := haNorm.trans (mul_le_mul_of_nonneg_left
    ((fromSpectral E).toEvents.contract measurableSet_Iic y) hC)
  have hHighNorm : ‖b‖ ≤ M * K * ‖y‖ := calc
    _ ≤ ‖t‖ := by simpa only [one_mul] using hbNorm
    _ ≤ M * ‖s‖ := htNorm
    _ ≤ M * (K * ‖y‖) := mul_le_mul_of_nonneg_left
      (hsNorm.trans (mul_le_mul_of_nonneg_left
        ((fromSpectral E).toEvents.contract measurableSet_Ioi y) hK)) hM
    _ = _ := (mul_assoc _ _ _).symm
  refine ⟨a + b, ?_, (norm_add_le _ _).trans ?_⟩
  · have hSum : U vLow + U vHigh = U v := by
      rw [← map_add]
      exact congrArg U (rareReturn_spectral_compl E d v)
    rw [← hSum]
    exact graphMem.mpr ((E.mult (radialFockEnergySymbol 0 (1/2))).graph.add_mem
      (graphMem.mp ha) (graphMem.mp hb))
  · rw [add_mul]
    exact add_le_add hLowNorm hHighNorm

end QG.Scalar.Laboratory
