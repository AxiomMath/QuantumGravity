import QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticLargeForm
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryLogJet
import QG.Scalar.Scattering.Trees.Vertices.FourScalarHardBound

/-! Logarithmic derivatives of the trial-profile correction, on every
active conserving pair of the physical spectator chart. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private shellAt_rest_dilation fixedTotalSpinCoeff_rest
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryLogJet

/-- The moving tree accounts for the exponential inside the derivative.
The resulting function is evaluated at the actual active collision parameter. -/
def trialCorrectionLogProfile (β : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (iteratedDeriv k (fun x => Real.exp x * β (Real.exp x)) (Real.log t)) / t

theorem trialCorrectionLogProfile_zero (β : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    trialCorrectionLogProfile β 0 t = β t := by
  rw [trialCorrectionLogProfile, iteratedDeriv_zero, Real.exp_log ht]
  exact mul_div_cancel_left₀ _ ht.ne'

theorem continuousOn_trialCorrectionLogProfile (β : ℝ → ℝ) {X : ℝ} (k : ℕ)
    (hβ : ContDiffOn ℝ k (fun x => β (Real.exp x)) (Iio X)) :
    ContinuousOn (trialCorrectionLogProfile β k) (Ioo 0 (Real.exp X)) := by
  let F (x : ℝ) := Real.exp x * β (Real.exp x)
  have hF : ContDiffOn ℝ k F (Iio X) := Real.contDiff_exp.contDiffOn.mul hβ
  apply ContinuousOn.div _ continuousOn_id (fun _ ht => ht.1.ne')
  have hG : ContinuousOn (iteratedDeriv k F) (Iio X) :=
    (hF.continuousOn_iteratedDerivWithin (by simp) isOpen_Iio.uniqueDiffOn).congr
      (fun _ hx => (iteratedDerivWithin_of_isOpen isOpen_Iio hx).symm)
  exact hG.comp (fun t ht => (Real.continuousAt_log ht.1.ne').continuousWithinAt)
    (fun t ht => (Real.log_lt_iff_lt_exp ht.1).mpr ht.2)

theorem norm_trialCorrectionLogProfile_le (β : ℝ → ℝ) (k : ℕ) {X B t : ℝ}
    (hβ : ContDiffOn ℝ k (fun x => β (Real.exp x)) (Iio X))
    (hB : ∀ j ≤ k, ∀ x < X, ‖iteratedDeriv j (fun y => β (Real.exp y)) x‖ ≤ B)
    (ht : t ∈ Ioo 0 (Real.exp X)) : ‖trialCorrectionLogProfile β k t‖ ≤ 2^k * B := by
  let x := Real.log t
  let f (y : ℝ) := β (Real.exp y)
  have hx : x < X := (Real.log_lt_iff_lt_exp ht.1).mpr ht.2
  have hfx : ContDiffAt ℝ k f x := hβ.contDiffAt (isOpen_Iio.mem_nhds hx)
  have he (j : ℕ) : iteratedDeriv j Real.exp x = t := by
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
    exact Real.exp_log ht.1
  rw [trialCorrectionLogProfile, iteratedDeriv_fun_mul Real.contDiff_exp.contDiffAt hfx,
    norm_div, Real.norm_of_nonneg ht.1.le]
  apply (div_le_iff₀ ht.1).mpr
  change ‖∑ j ∈ Finset.range (k+1),
    (k.choose j : ℝ) * iteratedDeriv j Real.exp x * iteratedDeriv (k-j) f x‖ ≤ _
  calc
    _ ≤ ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * t * B := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      have hcoeff : 0 ≤ (k.choose j : ℝ) * t :=
        mul_nonneg (Nat.cast_nonneg _) ht.1.le
      rw [he j, norm_mul, Real.norm_of_nonneg hcoeff]
      exact mul_le_mul_of_nonneg_left (hB (k-j) (Nat.sub_le _ _) x hx) hcoeff
    _ = _ := by
      simp_rw [mul_assoc, ← Finset.sum_mul]
      norm_cast
      rw [Nat.sum_range_choose]
      ring

theorem trialPairCorrection_logMass_dilation (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (p q : Shell 2) (hp : total p ∈ futureCone) (he : total p = total q)
    (i j : Spins 2) (x : ℝ) :
    let m := Real.exp (logMassOfLogCollision c x)
    let a := invariantMass (total p)^2
    let F (y : ℝ) := Real.exp y * β (Real.exp y)
    trialPairCorrection A c β (m • p) (m • q) i j =
      if mixedPair i ∧ mixedPair j then
        (treeEntry c p q i j * (A.bump (pairCos p q i j) : ℂ) /
          (2 * (c.G / c.hbar * a : ℝ) : ℂ)) * (F (x+Real.log a) : ℂ)
      else 0 := by
  intro m a F
  have hm : 0 < m := Real.exp_pos _
  have ha : 0 < a := sq_pos_of_pos (invariantMass_pos_of_future _ hp)
  have ht : c.G * invariantMass (total (m • p))^2 / c.hbar = Real.exp x * a := by
    rw [total_smul m hm.le, invariantMass_smul m hm.le, mul_pow]
    calc
      _ = (c.G * m^2 / c.hbar) * a := by dsimp only [a]; ring
      _ = _ := by rw [logCollision_exp_logMass]
  rw [trialPairCorrection, ht, treeEntry_dilate c m hm, pairCos_hard_dilate hp he.symm i j hm]
  split_ifs
  · simp only [F, Real.exp_add, Real.exp_log ha, Complex.real_smul, Complex.ofReal_mul]
    have hc : Real.exp x = c.G / c.hbar * m^2 := by
      rw [← logCollision_exp_logMass c x]
      change c.G * m^2 / c.hbar = _
      ring
    rw [hc]
    push_cast
    field_simp [c.gravity.ne', c.quantum.ne', ha.ne']
  · rfl

theorem iteratedDeriv_trialPairCorrection_logMass (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (p q : Shell 2) (hp : total p ∈ futureCone) (he : total p = total q)
    (i j : Spins 2) (k : ℕ) (x : ℝ)
    (hβ : ContDiffAt ℝ k (fun y => β (Real.exp y)) (x + Real.log (invariantMass (total p)^2))) :
    let m := Real.exp (logMassOfLogCollision c x)
    iteratedDeriv k (fun y =>
      trialPairCorrection A c β (Real.exp (logMassOfLogCollision c y) • p)
        (Real.exp (logMassOfLogCollision c y) • q) i j) x =
      trialPairCorrection A c (trialCorrectionLogProfile β k) (m • p) (m • q) i j := by
  intro m
  let a := invariantMass (total p)^2
  let F (y : ℝ) := Real.exp y * β (Real.exp y)
  let C := treeEntry c p q i j * (A.bump (pairCos p q i j) : ℂ) /
    (2 * (c.G / c.hbar * a : ℝ) : ℂ)
  have ha : 0 < a := sq_pos_of_pos (invariantMass_pos_of_future _ hp)
  change ContDiffAt ℝ k (fun y => β (Real.exp y)) (x+Real.log a) at hβ
  have heq (y : ℝ) :
      trialPairCorrection A c β (Real.exp (logMassOfLogCollision c y) • p)
        (Real.exp (logMassOfLogCollision c y) • q) i j =
        if mixedPair i ∧ mixedPair j then C * (F (y+Real.log a) : ℂ) else 0 :=
    trialPairCorrection_logMass_dilation A c β p q hp he i j y
  simp_rw [heq]
  rw [trialPairCorrection_logMass_dilation A c (trialCorrectionLogProfile β k) p q hp he i j x]
  by_cases h : mixedPair i ∧ mixedPair j
  · simp only [ite_eq_left h]
    change iteratedDeriv k (fun y => C * (F (y+Real.log a) : ℂ)) x =
      C * (Real.exp (x+Real.log a) * trialCorrectionLogProfile β k (Real.exp (x+Real.log a)) : ℝ)
    rw [iteratedDeriv_const_mul_field, mul_comm (Real.exp _), trialCorrectionLogProfile,
      div_mul_cancel₀ _ (Real.exp_pos _).ne', Real.log_exp]
    have hF : ContDiffAt ℝ k F (x+Real.log a) := Real.contDiff_exp.contDiffAt.mul hβ
    have hG : ContDiffAt ℝ k (fun y => F (y+Real.log a)) x :=
      hF.comp x (contDiffAt_id.add contDiffAt_const)
    congr 1
    change iteratedDeriv k (Complex.ofRealCLM ∘ (fun y => F (y+Real.log a))) x =
      Complex.ofRealCLM (iteratedDeriv k F (x+Real.log a))
    rw [← show iteratedDeriv k (fun y => F (y+Real.log a)) x = _ from
      congrFun (iteratedDeriv_comp_add_const (n := k) (f := F) (s := Real.log a)) x]
    simp only [iteratedDeriv]
    rw [Complex.ofRealCLM.iteratedFDeriv_comp_left hG (by simp)]
    rfl
  · simp only [ite_eq_right h, iteratedDeriv_fun_const_zero]

end QG.Scalar.Scattering
