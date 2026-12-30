import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchTaylor
import QG.ScalarModel.Oscillators

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open private launchTaylor_line from QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchTaylor

def flightFrameMomentumJet (a : Space3 → ℂ) (j : ℕ) (v : Fin j → Axis) (y : Space3) : ℂ :=
  (-Complex.I)^j * ((j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j a y (fun r => axis (v r)))

theorem flight_frame_momentum_jet {a : Space3 → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (j : ℕ) (v : Fin j → Axis) :
    ContDiff ℝ ∞ (flightFrameMomentumJet a j v) ∧ HasCompactSupport (flightFrameMomentumJet a j v) := by
  let evaluate := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Space3) ℂ
    (fun r => axis (v r))
  have hDerivative : ContDiff ℝ ∞ (iteratedFDeriv ℝ j a) := ha.iteratedFDeriv_right (by simp)
  have hEvaluate : ContDiff ℝ ∞ (fun y => iteratedFDeriv ℝ j a y (fun r => axis (v r))) :=
    evaluate.contDiff.comp hDerivative
  constructor
  · unfold flightFrameMomentumJet
    have hScale := hEvaluate.const_smul (j.factorial : ℝ)⁻¹
    exact (contDiff_const (c := (-Complex.I)^j)).mul hScale
  · have hDerivativeSupport : HasCompactSupport (iteratedFDeriv ℝ j a) := hc.iteratedFDeriv j
    have hEvaluateSupport : HasCompactSupport (fun y => iteratedFDeriv ℝ j a y (fun r => axis (v r))) :=
      hDerivativeSupport.comp_left (g := evaluate) (map_zero evaluate)
    exact hEvaluateSupport.comp_left (g := fun z : ℂ =>
      (-Complex.I)^j * ((j.factorial : ℝ)⁻¹ • z)) (by simp)

private theorem flightFrame_momentum_sum (a : Space3 → ℂ) (y X : Space3) (j : ℕ) :
    (∑ v : Fin j → Axis,
      flightFrameMomentumJet a j v y * ∏ r, ((X (v r) : ℂ) * Complex.I)) =
      (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j a y (fun _ => X) := by
  let D := ((j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j a y).toMultilinearMap
  change _ = D (fun _ => X)
  have hExpand : (fun _ : Fin j => X) = fun _ => ∑ i : Axis, X i • axis i := by
    funext r
    simpa only [axis, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr X).symm
  rw [hExpand, D.map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [D.map_smul_univ]
  let q : ℂ := (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j a y (fun r => axis (v r))
  change ((-Complex.I)^j * q) * (∏ r, (X (v r) : ℂ) * Complex.I) = (∏ r, X (v r)) • q
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Complex.real_smul, Complex.ofReal_prod]
  calc
    _ = ((-Complex.I)^j * Complex.I^j) * ((∏ r, (X (v r) : ℂ)) * q) := by ring
    _ = _ := by rw [← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow, one_mul]

theorem flight_frame_momentum_taylor {a : Space3 → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (N : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ y X : Space3, ∀ d : ℝ, 0 ≤ d →
      ‖a (y + d • X) - ∑ j ∈ Finset.range (N+1), ∑ v : Fin j → Axis,
        (d:ℂ)^j * (flightFrameMomentumJet a j v y * ∏ r, ((X (v r) : ℂ) * Complex.I))‖ ≤
          C * (d * ‖X‖)^(N+1) := by
  obtain ⟨B, hB, hDeriv⟩ := hc.exists_bound_iteratedFDeriv ha (N+1)
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro y X d hd
  let v := d • X
  let g := fun t : ℝ => a (y + t • v)
  have hg : ContDiff ℝ ∞ g :=
    ha.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hLine (j : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin j g (Icc 0 1) t =
        iteratedFDeriv ℝ j a (y + t • v) (fun _ => v) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hg.of_le (by simp)).contDiffAt ht]
    exact launchTaylor_line a ha j y v t
  have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖iteratedDerivWithin (N+1) g (Icc 0 1) t‖ ≤ B * ‖v‖^(N+1) := by
    rw [hLine (N+1) t ht]
    refine ((iteratedFDeriv ℝ (N+1) a (y + t • v)).le_opNorm _).trans ?_
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      mul_le_mul_of_nonneg_right (hDeriv (N+1) le_rfl (y + t • v))
        (pow_nonneg (norm_nonneg v) (N+1))
  have hTaylor : taylorWithinEval g N (Icc 0 1) 0 1 =
      ∑ j ∈ Finset.range (N+1), ∑ v : Fin j → Axis,
        (d:ℂ)^j * (flightFrameMomentumJet a j v y * ∏ r, ((X (v r) : ℂ) * Complex.I)) := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, flightFrame_momentum_sum, hLine j 0 ⟨le_rfl, zero_le_one⟩]
    simp only [sub_zero, one_pow, mul_one, zero_smul, add_zero, v]
    rw [ContinuousMultilinearMap.map_smul_univ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.real_smul,
      Complex.ofReal_pow]
    ring
  have hRem := taylor_mean_remainder_bound (n := N) zero_le_one
    (hg.of_le (by simp)).contDiffOn (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) hD
  rw [hTaylor] at hRem
  simp only [g, one_smul, sub_zero, one_pow, mul_one] at hRem
  have hNorm : ‖v‖ = d * ‖X‖ := by
    simp [v, norm_smul, Real.norm_of_nonneg hd]
  rw [hNorm] at hRem
  refine hRem.trans ((div_le_self (by positivity) ?_).trans ?_)
  · exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos N)
  · exact mul_le_mul_of_nonneg_right (le_max_right 1 B) (pow_nonneg (mul_nonneg hd (norm_nonneg _)) _)

end QG.Scalar.Fields
