import QG.Scalar.Measurements.Stations.Cells.StationColumnEntry
import QG.Scalar.Measurements.Stations.Waves.StationWaveCurrent
import Mathlib.Analysis.Matrix.Normed

/-! A degree-weighted square bound for the scalar residuals of a polar column. -/

noncomputable section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

private theorem column_mulVec_sq {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    (∑ i, ((A *ᵥ v) i)^2) ≤ ‖A‖^2 * ∑ j, (v j)^2 := by
  have hNorm : ‖A‖^2 = ∑ i, ∑ j, (A i j)^2 := by
    rw [Matrix.frobenius_norm_def]
    simp_rw [Real.rpow_two,Real.norm_eq_abs,sq_abs,← Real.sqrt_eq_rpow]
    exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
  rw [hNorm,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [Matrix.mulVec_apply_eq_sum]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) v

theorem stationColumnResidual {B M : ℝ} (hB : 1 ≤ B) (hM : 1 ≤ M) :
    ∃ C ≥ (1:ℝ), ∀ {a : ℝ}, 6 ≤ a →
    ∀ (W : ℝ × ℝ → ℝ) (A V : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (Y : ℝ × ℝ → Fin 2 → ℝ) (p : ℝ × ℝ),
      ContDiffAt ℝ 2 Y p → stationPolarOperator A V Y p = 0 →
      1 ≤ W p → a ≤ B * W p → ‖A p‖ ≤ M/a →
      ‖V p - (W p - 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ M →
      a * (∑ i, (stationWaveResidual W (fun q => Y q i) p)^2) ≤
        C * ∑ i, stationWaveDensity W (fun q => Y q i) p := by
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  let C := 1 + 16*M^2 + 2*B*(M+2)^2
  have hC : 1 ≤ C := by
    have h := add_nonneg (show 0 ≤ 16*M^2 by positivity) (show 0 ≤ 2*B*(M+2)^2 by positivity)
    unfold C
    linarith only [h]
  refine ⟨C,hC,?_⟩
  intro a ha W A V Y p hY hZero hW hScale hA hV
  have ha₁ : 1 ≤ a := by linarith
  have ha₀ : 0 < a := zero_lt_one.trans_le ha₁
  let D := V p - W p • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let dt (j : Fin 2) := angularSliceDeriv (fun q => Y q j) p
  let dx (j : Fin 2) := radialSliceDeriv (fun q => Y q j) p
  let d (j : Fin 2) := dx j - dt j
  let Et := ∑ j, ((dt j)^2 + (dx j)^2)
  let Ey := ∑ j, W p * (Y p j)^2
  have hEt : 0 ≤ Et := by unfold Et; positivity
  have hEy : 0 ≤ Ey := Finset.sum_nonneg fun j _ => mul_nonneg (zero_le_one.trans hW) (sq_nonneg _)
  have hEnergy : (∑ i, stationWaveDensity W (fun q => Y q i) p) = Et+Ey := by
    simp only [stationWaveDensity,Finset.sum_add_distrib,Et,Ey,dt,dx]
  have hReg (i : Fin 2) : DifferentiableAt ℝ (fun q => Y q i) p :=
    (contDiffAt_pi.mp hY i).differentiableAt (by decide)
  have hDt (i : Fin 2) : fderiv ℝ (fun q => Y q i) p (1,0) = dt i :=
    (angularSliceDeriv_eq (hReg i)).symm
  have hDx (i : Fin 2) : fderiv ℝ (fun q => Y q i) p (0,1) = dx i :=
    (radialSliceDeriv_eq (hReg i)).symm
  have hResidual (i : Fin 2) :
      stationWaveResidual W (fun q => Y q i) p =
        -(2*((A p *ᵥ d) i) + (D *ᵥ Y p) i) := by
    have he := congrFun hZero i
    rw [stationColumnEntry A V hY i] at he
    simp only [hDt,hDx,Pi.zero_apply,Finset.sum_add_distrib,← Finset.mul_sum] at he
    have hEq : stationWaveResidual 0 (fun q => Y q i) p +
        (2*((A p *ᵥ d) i) + (V p *ᵥ Y p) i) = 0 := he
    have hSplit : stationWaveResidual W (fun q => Y q i) p =
        stationWaveResidual 0 (fun q => Y q i) p + W p * Y p i := by
      simp only [stationWaveResidual,Pi.zero_apply,zero_mul,add_zero]
    rw [hSplit]
    simp only [D,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul]
    linarith only [hEq]
  have hIdentity : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 2 := by
    have h : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖₊ ≤ 2 := by
      rw [Matrix.frobenius_nnnorm_one,nnnorm_one,mul_one,NNReal.sqrt_le_iff_le_sq]
      norm_num
    exact_mod_cast h
  have hD : ‖D‖ ≤ M+2 := by
    have he : D = (V p - (W p-1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) - 1 := by
      ext i j
      simp only [D,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
      ring
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add hV hIdentity)
  have hANorm : a * ‖A p‖^2 ≤ M^2 := by
    calc
      _ ≤ a*(M/a)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hA 2) ha₀.le
      _ = M^2/a := by field_simp
      _ ≤ M^2 := div_le_self (sq_nonneg _) ha₁
  have hDiff : (∑ j, (d j)^2) ≤ 2*Et := by
    change (∑ j, (d j)^2) ≤ 2 * ∑ j, ((dt j)^2+(dx j)^2)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by dsimp only [d]; nlinarith [sq_nonneg (dt j + dx j)]
  have hMass : a * (∑ j, (Y p j)^2) ≤ B*Ey := by
    simp only [Ey,Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hScale (sq_nonneg _)
  have hDerivative : a * (∑ i, ((A p *ᵥ d) i)^2) ≤ 2*M^2*Et := by
    calc
      _ ≤ a*(‖A p‖^2 * ∑ j, (d j)^2) := mul_le_mul_of_nonneg_left (column_mulVec_sq (A p) d) ha₀.le
      _ = (a*‖A p‖^2) * ∑ j, (d j)^2 := by ring
      _ ≤ M^2 * ∑ j, (d j)^2 := mul_le_mul_of_nonneg_right hANorm (by positivity)
      _ ≤ M^2 * (2*Et) := mul_le_mul_of_nonneg_left hDiff (sq_nonneg _)
      _ = _ := by ring
  have hDsq : ‖D‖^2 ≤ (M+2)^2 :=
    (sq_le_sq₀ (norm_nonneg _) (by linarith only [hM])).mpr hD
  have hPotential : a * (∑ i, ((D *ᵥ Y p) i)^2) ≤ B*(M+2)^2*Ey := by
    calc
      _ ≤ a*(‖D‖^2 * ∑ j, (Y p j)^2) := mul_le_mul_of_nonneg_left (column_mulVec_sq D (Y p)) ha₀.le
      _ ≤ a*((M+2)^2 * ∑ j, (Y p j)^2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hDsq (by positivity)) ha₀.le
      _ = (M+2)^2 * (a * ∑ j, (Y p j)^2) := by ring
      _ ≤ (M+2)^2 * (B*Ey) := mul_le_mul_of_nonneg_left hMass (sq_nonneg _)
      _ = _ := by ring
  have hRow (i : Fin 2) : (stationWaveResidual W (fun q => Y q i) p)^2 ≤
      8*((A p *ᵥ d) i)^2 + 2*((D *ᵥ Y p) i)^2 := by
    rw [hResidual]
    nlinarith only [sq_nonneg (2*((A p *ᵥ d) i) - (D *ᵥ Y p) i)]
  rw [hEnergy]
  calc
    _ ≤ a * ∑ i, (8*((A p *ᵥ d) i)^2 + 2*((D *ᵥ Y p) i)^2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hRow i) ha₀.le
    _ = 8*(a * ∑ i, ((A p *ᵥ d) i)^2) + 2*(a * ∑ i, ((D *ᵥ Y p) i)^2) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      ring
    _ ≤ 8*(2*M^2*Et) + 2*(B*(M+2)^2*Ey) :=
      add_le_add (mul_le_mul_of_nonneg_left hDerivative (by norm_num))
        (mul_le_mul_of_nonneg_left hPotential (by norm_num))
    _ = (16*M^2)*Et + (2*B*(M+2)^2)*Ey := by ring
    _ ≤ C*Et + C*Ey := by
      have hCEt : 16*M^2 ≤ C := by unfold C; linarith only [show 0 ≤ 2*B*(M+2)^2 by positivity]
      have hCEy : 2*B*(M+2)^2 ≤ C := by unfold C; linarith only [sq_nonneg M]
      exact add_le_add (mul_le_mul_of_nonneg_right hCEt hEt) (mul_le_mul_of_nonneg_right hCEy hEy)
    _ = C*(Et+Ey) := by ring

end QG.Scalar.Measurements.Stations
