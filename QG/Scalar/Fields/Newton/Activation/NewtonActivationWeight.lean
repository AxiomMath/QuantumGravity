import QG.Scalar.Fields.Transfers.MovingOrderedWaitStrongGuard

/-! The scalar product in the strong multiplier and the support of its soft factors. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Scalar.Scattering Canonical.CellRegion Canonical.RadialDelay
open private softLambda softGamma softAngle softAverage softAverageWeight
  softAverageWeight_measurable softDenominator from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier
open private theta_measurable weightedEnergy_measurable vectorV_measurable
  from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveCarrier
open private weightedEnergy_perm vectorV_perm from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection
open private strongProfile_measurable strongProfile_range
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitStrongGuard

set_option autoImplicit false

variable {c : Constants} {M : UpperMesh}

/-- The product of the strong profile, the two soft cutoffs and the angular factor. -/
def newtonActivationWeight (d : Design c M) (F : Profiles) (a : ℝ)
    (i : ℕ) (zeta : ℝ → ℝ) {n : ℕ} (k : Shell n) : ℝ :=
  let r := scale i
  let j := d.windows.stage r
  movingOrderedWait_strongProfile
      (weightedEnergy c r (fun z => (1 + z^2)^2 * zeta z^2) k / a) *
    softLambda a (U c F j r k) * softGamma (D c F j r k / F.epsilon j) *
    Real.sin (softAngle (softAverage c F j a r k))

theorem newtonActivationWeight_measurable (d : Design c M) (F : Profiles) (a : ℝ)
    (i : ℕ) {zeta : ℝ → ℝ} (hzeta : Measurable zeta) (n : ℕ) :
    Measurable (newtonActivationWeight d F a i zeta : Shell n → ℝ) := by
  let r := scale i
  let j := d.windows.stage r
  have hSmooth : Measurable Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 0)).continuous.measurable
  have hU : Measurable (U c F j r : Shell n → ℝ) :=
    weightedEnergy_measurable c r (((F.lambdaSmooth j 0).continuous.measurable).pow_const 2) n
  have hTheta : Measurable (fun z => theta F j z ^ 2) := (theta_measurable F j).pow_const 2
  have hV : Measurable (V c F j r : Shell n → ℝ) := weightedEnergy_measurable c r hTheta n
  have hD : Measurable (D c F j r : Shell n → ℝ) :=
    (hV.pow_const 2).sub ((vectorV_measurable c F j n r).norm.pow_const 2)
  have hDen : Measurable (fun k : Shell n => softDenominator a (V c F j r k)) := by
    unfold softDenominator
    have hCut : Measurable (fun k : Shell n => Real.smoothTransition (16 * V c F j r k / a - 1)) :=
      hSmooth.comp (((hV.const_mul 16).div_const a).sub_const 1)
    exact hV.add ((hCut.const_sub 1).const_mul (a / 16))
  have hA : Measurable (softAverage c F j a r : Shell n → ℝ) :=
    (weightedEnergy_measurable c r (hTheta.mul (softAverageWeight_measurable j)) n).div hDen
  have hL : Measurable (softLambda a ∘ U c F j r : Shell n → ℝ) :=
    hSmooth.comp (((hU.const_mul 8).div_const a).sub_const 1)
  have hG : Measurable (fun k : Shell n => softGamma (D c F j r k / F.epsilon j)) :=
    hSmooth.comp (((hD.div_const _).div_const 2).sub_const 1)
  have hAngle : Measurable (softAngle ∘ softAverage c F j a r : Shell n → ℝ) :=
    (hSmooth.comp ((hA.const_mul 2).sub_const (1 / 2))).const_mul (Real.pi / 2)
  have hz : Measurable (fun z : ℝ => (1 + z^2)^2 * zeta z^2) :=
    ((measurable_const.add (measurable_id.pow_const 2)).pow_const 2).mul (hzeta.pow_const 2)
  have hProfile :=
    strongProfile_measurable.comp ((weightedEnergy_measurable c r hz n).div_const a)
  exact ((hProfile.mul hL).mul hG).mul (Real.measurable_sin.comp hAngle)

theorem newtonActivationWeight_perm (d : Design c M) (F : Profiles) (a : ℝ)
    (i : ℕ) (zeta : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    newtonActivationWeight d F a i zeta (k ∘ σ) = newtonActivationWeight d F a i zeta k := by
  simp only [newtonActivationWeight, U, D, V, softAverage, weightedEnergy_perm, vectorV_perm]

theorem abs_newtonActivationWeight_le (d : Design c M) (F : Profiles) (a : ℝ)
    (i : ℕ) (zeta : ℝ → ℝ) {n : ℕ} (k : Shell n) :
    |newtonActivationWeight d F a i zeta k| ≤ 1 := by
  have hSmooth (t : ℝ) : |Real.smoothTransition t| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact Real.smoothTransition.le_one t
  have hProfile (t : ℝ) : |movingOrderedWait_strongProfile t| ≤ 1 := by
    rw [abs_of_nonneg (strongProfile_range t).1]
    exact (strongProfile_range t).2
  simp only [newtonActivationWeight, abs_mul]
  calc
    _ ≤ ((1 : ℝ) * 1 * 1) * 1 := by
      gcongr
      · exact hProfile _
      · exact hSmooth _
      · exact hSmooth _
      · exact Real.abs_sin_le_one _
    _ = _ := by norm_num

/-- The two soft cutoffs already vanish when their respective dyad tests fail. -/
theorem movingOrderedWait_strongWeight_eq_newtonActivationWeight
    (d : Design c M) (F : Profiles) {a : ℝ} (ha : 0 < a) (start : ℝ)
    (i : ℕ) (zeta : ℝ → ℝ) {n : ℕ} (k : Shell n)
    (hWindow : k ∉ windowSet c d.windows n) (hCarrier : ¬carrier c d.windows start k)
    (hn : 5 ≤ n) (hEnergy : energy c k / scale i ∈ Icc (a / 2) (2 * a)) :
    movingOrderedWait_strongWeight d F a start i zeta k =
      newtonActivationWeight d F a i zeta k := by
  unfold movingOrderedWait_strongWeight
  split_ifs with hRegion
  · rfl
  let r := scale i
  let j := d.windows.stage r
  by_cases hU : a / 8 ≤ U c F j r k
  · have hD : D c F j r k < 2 * F.epsilon j := lt_of_not_ge fun hD =>
      hRegion ⟨hWindow, hCarrier, hn, hEnergy, hU, hD⟩
    have hZero : D c F j r k / F.epsilon j / 2 - 1 ≤ 0 := by
      have hDiv : D c F j r k / F.epsilon j ≤ 2 :=
        (div_le_iff₀ (F.epsilon_pos j)).2 hD.le
      linarith
    dsimp only [j, r] at hZero
    simp only [newtonActivationWeight, softGamma, Real.smoothTransition.zero_of_nonpos hZero,
      mul_zero, zero_mul]
  · have hZero : 8 * U c F j r k / a - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_iff₀ ha, one_mul]
      linarith [lt_of_not_ge hU]
    dsimp only [j, r] at hZero
    simp only [newtonActivationWeight, softLambda, Real.smoothTransition.zero_of_nonpos hZero,
      mul_zero, zero_mul]

end QG.Scalar.Fields
