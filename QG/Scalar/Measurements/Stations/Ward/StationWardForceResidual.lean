import QG.Scalar.Measurements.Stations.Cells.StationColumnResidual

/-! Pointwise scalar residual bounds for forced polar columns. -/

noncomputable section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private column_mulVec_sq from QG.Scalar.Measurements.Stations.Cells.StationColumnResidual

set_option autoImplicit false

theorem stationWardForceResidual {M : ℝ} (hM : 1 ≤ M) :
    ∃ C ≥ (1:ℝ), ∀ (W : ℝ × ℝ → ℝ)
      (A V : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (Y : ℝ × ℝ → Fin 2 → ℝ) (p : ℝ × ℝ) (f : Fin 2 → ℝ),
      ContDiffAt ℝ 2 Y p → stationPolarOperator A V Y p = f →
      1 ≤ W p → ‖A p‖ ≤ M →
      ‖V p - (W p - 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ M →
      (∑ i, (stationWaveResidual W (fun q => Y q i) p)^2) ≤
        C * (∑ i, stationWaveDensity W (fun q => Y q i) p) + 2 * ∑ i, (f i)^2 := by
  let C := 1 + 32*M^2 + 4*(M+2)^2
  have hTimeCoeff : 0 ≤ 32*M^2 :=
    mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans hM) _)
  have hValueCoeff : 0 ≤ 4*(M+2)^2 := by positivity
  refine ⟨C, by dsimp only [C]; linarith only [hTimeCoeff, hValueCoeff], ?_⟩
  intro W A V Y p f hY hForce hW hA hV
  let D := V p - W p • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let dt (j : Fin 2) := angularSliceDeriv (fun q => Y q j) p
  let dx (j : Fin 2) := radialSliceDeriv (fun q => Y q j) p
  let d (j : Fin 2) := dx j - dt j
  let derivativeEnergy := ∑ j, ((dt j)^2 + (dx j)^2)
  let valueEnergy := ∑ j, W p * (Y p j)^2
  have hDerivativeNonneg : 0 ≤ derivativeEnergy := by unfold derivativeEnergy; positivity
  have hValueNonneg : 0 ≤ valueEnergy :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (zero_le_one.trans hW) (sq_nonneg _)
  have hEnergy : (∑ i, stationWaveDensity W (fun q => Y q i) p) =
      derivativeEnergy + valueEnergy := by
    simp only [stationWaveDensity, Finset.sum_add_distrib, derivativeEnergy, valueEnergy, dt, dx]
  have hReg (i : Fin 2) : DifferentiableAt ℝ (fun q => Y q i) p :=
    (contDiffAt_pi.mp hY i).differentiableAt (by decide)
  have hDt (i : Fin 2) : fderiv ℝ (fun q => Y q i) p (1,0) = dt i :=
    (angularSliceDeriv_eq (hReg i)).symm
  have hDx (i : Fin 2) : fderiv ℝ (fun q => Y q i) p (0,1) = dx i :=
    (radialSliceDeriv_eq (hReg i)).symm
  have hResidual (i : Fin 2) : stationWaveResidual W (fun q => Y q i) p =
      f i - (2*((A p *ᵥ d) i) + (D *ᵥ Y p) i) := by
    have hEntry := congrFun hForce i
    rw [stationColumnEntry A V hY i] at hEntry
    simp only [hDt, hDx, Finset.sum_add_distrib, ← Finset.mul_sum] at hEntry
    have hEquation : stationWaveResidual 0 (fun q => Y q i) p +
        (2*((A p *ᵥ d) i) + (V p *ᵥ Y p) i) = f i := hEntry
    have hSplit : stationWaveResidual W (fun q => Y q i) p =
        stationWaveResidual 0 (fun q => Y q i) p + W p * Y p i := by
      simp only [stationWaveResidual, Pi.zero_apply, zero_mul, add_zero]
    rw [hSplit]
    simp only [D, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    linarith only [hEquation]
  have hIdentity : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 2 := by
    have h : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖₊ ≤ 2 := by
      rw [Matrix.frobenius_nnnorm_one, nnnorm_one, mul_one, NNReal.sqrt_le_iff_le_sq]
      norm_num
    exact_mod_cast h
  have hD : ‖D‖ ≤ M+2 := by
    have hShift : D = (V p - (W p-1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) - 1 := by
      ext i j
      simp only [D, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hShift]
    exact (norm_sub_le _ _).trans (add_le_add hV hIdentity)
  have hDiff : (∑ j, (d j)^2) ≤ 2 * derivativeEnergy := by
    change (∑ j, (d j)^2) ≤ 2 * ∑ j, ((dt j)^2 + (dx j)^2)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      dsimp only [d]
      nlinarith only [sq_nonneg (dt j + dx j)]
  have hMass : (∑ j, (Y p j)^2) ≤ valueEnergy :=
    Finset.sum_le_sum fun j _ => by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hW (sq_nonneg (Y p j))
  have hDerivative : (∑ i, ((A p *ᵥ d) i)^2) ≤ 2*M^2*derivativeEnergy := calc
    _ ≤ ‖A p‖^2 * ∑ j, (d j)^2 := column_mulVec_sq _ _
    _ ≤ M^2 * (2 * derivativeEnergy) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA 2) hDiff
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    _ = _ := by ring
  have hPotential : (∑ i, ((D *ᵥ Y p) i)^2) ≤ (M+2)^2*valueEnergy := calc
    _ ≤ ‖D‖^2 * ∑ j, (Y p j)^2 := column_mulVec_sq _ _
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hD 2) hMass
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have hRow (i : Fin 2) : (stationWaveResidual W (fun q => Y q i) p)^2 ≤
      16*((A p *ᵥ d) i)^2 + 4*((D *ᵥ Y p) i)^2 + 2*(f i)^2 := by
    rw [hResidual]
    nlinarith only [sq_nonneg (f i + (2*((A p *ᵥ d) i) + (D *ᵥ Y p) i)),
      sq_nonneg (2*((A p *ᵥ d) i) - (D *ᵥ Y p) i)]
  have hCderivative : 32*M^2 ≤ C := by dsimp only [C]; linarith only [hValueCoeff]
  have hCvalue : 4*(M+2)^2 ≤ C := by dsimp only [C]; linarith only [hTimeCoeff]
  rw [hEnergy]
  calc
    _ ≤ ∑ i, (16*((A p *ᵥ d) i)^2 + 4*((D *ᵥ Y p) i)^2 + 2*(f i)^2) :=
      Finset.sum_le_sum fun i _ => hRow i
    _ = 16*(∑ i, ((A p *ᵥ d) i)^2) + 4*(∑ i, ((D *ᵥ Y p) i)^2) + 2*(∑ i, (f i)^2) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 16*(2*M^2*derivativeEnergy) + 4*((M+2)^2*valueEnergy) + 2*(∑ i, (f i)^2) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hDerivative (by norm_num : 0 ≤ (16:ℝ)))
        (mul_le_mul_of_nonneg_left hPotential (by norm_num : 0 ≤ (4:ℝ)))) le_rfl
    _ = (32*M^2)*derivativeEnergy + (4*(M+2)^2)*valueEnergy + 2*(∑ i, (f i)^2) := by ring
    _ ≤ C*derivativeEnergy + C*valueEnergy + 2*(∑ i, (f i)^2) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right hCderivative hDerivativeNonneg)
        (mul_le_mul_of_nonneg_right hCvalue hValueNonneg)) le_rfl
    _ = _ := by rw [mul_add]

end QG.Scalar.Measurements.Stations
