import QG.Scalar.Measurements.Survey.Launches.PilotGrazingWave
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingMoving
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-! Time differentiation of the normalized grazing carrier at a fixed observation point. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory.NativePilotAdmission MvPolynomial
open scoped Matrix InnerProductSpace

set_option autoImplicit false

theorem pilotGrazingWave_time {l t : ℝ} {y p : ℝ → Space3} {v w : Space3}
    (hy : HasDerivAt y v t) (hp : HasDerivAt p w t)
    {Z : ℝ → Matrix (Fin 3) (Fin 3) ℂ} {V : Matrix (Fin 3) (Fin 3) ℂ}
    {q : ℝ → MvPolynomial (Fin 3) ℂ} {a : MvPolynomial (Fin 3) ℂ} {n : ℕ}
    (hs : (Z t)ᵀ = Z t) (hq : ∀ s, (q s).totalDegree ≤ n)
    (hZ : ∀ i j, HasDerivAt (fun s => Z s i j) (V i j) t)
    (hd : ∀ m, HasDerivAt (fun s => AddMonoidAlgebra.coeff (q s) m)
      (AddMonoidAlgebra.coeff a m) t)
    (z : Space3) :
    let X := l • (z-y t)
    let x := fun i => X i
    let g := fun s => pilotGrazingEval (Z s) (q s)
    let c := ((l * Real.sqrt l : ℝ) : ℂ) * grazingCarrierPhase (l^2 • p t) (z-y t)
    HasDerivAt (fun s => pilotGrazingWave l (y s) (l^2 • p s) (g s) z)
      (-Complex.I * c * (
        (((l^2 * ⟪p t,v⟫_ℝ - l * ⟪w,X⟫_ℝ : ℝ) : ℂ) * g t x) +
        (l:ℂ) * (∑ i, (v i:ℂ) * pilotGrazingMomentum i (g t) x) +
        Complex.I * deriv (fun s => g s x) t)) t := by
  intro X x g c
  let offset (s : ℝ) : Space3 := z - y s
  let xs (s : ℝ) (i : Fin 3) : ℝ := (l • offset s) i
  let N : ℂ := ((l * Real.sqrt l : ℝ) : ℂ)
  let carrier (s : ℝ) := N * grazingCarrierPhase ((l^2 : ℝ) • p s) (offset s)
  let rate := l * ⟪w,X⟫_ℝ - l^2 * ⟪p t,v⟫_ℝ
  let momentum := ∑ i, (v i : ℂ) * pilotGrazingMomentum i (g t) x
  have hOffset : HasDerivAt offset (-v) t := by
    simpa only [zero_sub] using! (hasDerivAt_const t z).sub hy
  have hCoord (i : Fin 3) : HasDerivAt (fun s => xs s i) (-(l * v i)) t := by
    have h := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) _ (l • offset t) i).comp_hasDerivAt t
      (hOffset.const_smul l)
    change HasDerivAt (fun s => xs s i) ((l • (-v)) i) t at h
    simpa only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, mul_neg] using h
  have hAngle : HasDerivAt (fun s => ⟪(l^2 : ℝ) • p s,offset s⟫_ℝ) rate t := by
    refine ((hp.const_smul (l^2 : ℝ)).inner ℝ hOffset).congr_deriv ?_
    dsimp only [rate, X, offset]
    simp only [Pi.smul_apply, inner_neg_right, real_inner_smul_left, real_inner_smul_right]
    ring
  have hCarrier : HasDerivAt carrier (c * (Complex.I * (rate : ℂ))) t := by
    simpa only [carrier, c, N, offset, grazingCarrierPhase, mul_assoc] using
      ((hAngle.ofReal_comp.const_mul Complex.I).cexp).const_mul N
  have hEnvelope : HasDerivAt (fun s => g s (xs s))
      (deriv (fun s => g s x) t - Complex.I * ((l : ℂ) * momentum)) t := by
    have h := pilotGrazingEval_moving hs hq hZ hd hCoord
    change HasDerivAt (fun s => g s (xs s)) (deriv (fun s => g s x) t +
      Complex.I * ∑ i, ((-(l * v i) : ℝ) : ℂ) * pilotGrazingMomentum i (g t) x) t at h
    refine h.congr_deriv ?_
    simp only [Complex.ofReal_neg, Complex.ofReal_mul, neg_mul, mul_assoc, Finset.sum_neg_distrib,
      ← Finset.mul_sum, mul_neg, sub_eq_add_neg, momentum]
  change HasDerivAt (fun s => carrier s * g s (xs s)) _ t
  refine (hCarrier.mul hEnvelope).congr_deriv ?_
  change c * (Complex.I * (rate : ℂ)) * g t x +
      c * (deriv (fun s => g s x) t - Complex.I * ((l : ℂ) * momentum)) =
    -Complex.I * c * (
      (((l^2 * ⟪p t,v⟫_ℝ - l * ⟪w,X⟫_ℝ : ℝ) : ℂ) * g t x) +
      (l : ℂ) * momentum + Complex.I * deriv (fun s => g s x) t)
  have hRate : (rate : ℂ) = -((l^2 * ⟪p t,v⟫_ℝ - l * ⟪w,X⟫_ℝ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg]
    congr 1
    dsimp only [rate]
    ring
  rw [hRate]
  linear_combination c * deriv (fun s => g s x) t * Complex.I_mul_I

end QG.Scalar.Measurements.Stations
