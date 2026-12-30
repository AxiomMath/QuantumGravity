import QG.Scalar.Fields.Newton.Activation.NewtonActivationWeight
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor
import QG.Scalar.Scattering.PhaseSpace.PairMeasurable

/-! Physical additive coordinates for the activation multiplier. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Scalar.Scattering Canonical.CellRegion Canonical.RadialDelay
open private softLambda softGamma softAngle softAverage softAverageWeight
  softAverageWeight_measurable softDenominator from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier
open private theta_measurable omega_measurable from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveCarrier
open private trialTheta_range from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor

set_option autoImplicit false

/-- The strong, scalar soft, angular numerator, and three vector coordinates
of a single physical leg, all weighted by its energy. -/
def newtonActivationLeg (c : Constants) (F : Profiles) (j : ℕ) (r : ℝ)
    (zeta : ℝ → ℝ) (i : Fin 7) (k : Space3) : ℝ :=
  let ω := omega c r k
  let t := theta F j ω ^ 2
  legEnergy c k *
    ![(1 + ω^2)^2 * zeta ω^2, F.lambda j ω ^ 2, t, t * softAverageWeight j ω,
      t * unitDirection k 0, t * unitDirection k 1, t * unitDirection k 2] i

/-- The strong activation as a function of the seven summed coordinates. -/
def newtonActivationSymbol (a ε : ℝ) (p : Fin 7 → ℝ) : ℝ :=
  movingOrderedWait_strongProfile (p 0 / a) * softLambda a (p 1) *
    softGamma ((p 2 ^ 2 - (p 4 ^ 2 + p 5 ^ 2 + p 6 ^ 2)) / ε) *
    Real.sin (softAngle (p 3 / softDenominator a (p 2)))

theorem newtonActivationWeight_eq_symbol {c : Constants} {M : UpperMesh}
    (d : Design c M) (F : Profiles) (a : ℝ) (i : ℕ) (zeta : ℝ → ℝ) {n : ℕ} (k : Shell n) :
    let r := scale i
    let j := d.windows.stage r
    newtonActivationWeight d F a i zeta k =
      newtonActivationSymbol a (F.epsilon j)
        (fun t => (∑ l, newtonActivationLeg c F j r zeta t (k l)) / r) := by
  intro r j
  have hVector (t : Fin 3) : vectorV c F j r k t =
      (∑ l, legEnergy c (k l) * (theta F j (omega c r (k l)) ^ 2 * unitDirection (k l) t)) / r := by
    rw [vectorV, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
    congr 1
    let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) t
    change P (∑ l, (legEnergy c (k l) * theta F j (omega c r (k l)) ^ 2) • unitDirection (k l)) = _
    rw [map_sum]
    change (∑ l, (legEnergy c (k l) * theta F j (omega c r (k l)) ^ 2) * unitDirection (k l) t) = _
    simp only [mul_assoc]
  have hNorm :
      ‖vectorV c F j r k‖ ^ 2 =
        ((∑ l, newtonActivationLeg c F j r zeta 4 (k l)) / r)^2 +
        ((∑ l, newtonActivationLeg c F j r zeta 5 (k l)) / r)^2 +
        ((∑ l, newtonActivationLeg c F j r zeta 6 (k l)) / r)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hVector 0, hVector 1, hVector 2]
    rfl
  change movingOrderedWait_strongProfile
      (weightedEnergy c r (fun z => (1 + z^2)^2 * zeta z^2) k / a) *
    softLambda a (U c F j r k) * softGamma (D c F j r k / F.epsilon j) *
    Real.sin (softAngle (softAverage c F j a r k)) = _
  rw [D, hNorm]
  rfl

theorem newtonActivationLeg_measurable (c : Constants) (F : Profiles) (j : ℕ) (r : ℝ)
    {zeta : ℝ → ℝ} (hzeta : Measurable zeta) (i : Fin 7) :
    Measurable (newtonActivationLeg c F j r zeta i) := by
  have hω := omega_measurable c r
  have hStrong : Measurable (fun ω : ℝ => (1 + ω^2)^2 * zeta ω^2) :=
    ((measurable_const.add (measurable_id.pow_const 2)).pow_const 2).mul (hzeta.pow_const 2)
  have hLambda := ((F.lambdaSmooth j 0).continuous.measurable.comp hω).pow_const 2
  have hTheta := ((theta_measurable F j).comp hω).pow_const 2
  have hAngular := (softAverageWeight_measurable j).comp hω
  have hUnit : Measurable (unitDirection : Space3 → Space3) :=
    measurable_norm.inv.smul measurable_id
  have hDir (t : Fin 3) : Measurable (fun k : Space3 => unitDirection k t) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) t).measurable.comp hUnit
  have hE := legEnergy_measurable c
  fin_cases i
  · exact hE.mul (hStrong.comp hω)
  · exact hE.mul hLambda
  · exact hE.mul hTheta
  · exact hE.mul (hTheta.mul hAngular)
  · exact hE.mul (hTheta.mul (hDir 0))
  · exact hE.mul (hTheta.mul (hDir 1))
  · exact hE.mul (hTheta.mul (hDir 2))

private theorem activationLegEnergy_nonneg (c : Constants) (k : Space3) : 0 ≤ legEnergy c k :=
  div_nonneg (mul_nonneg c.quantum.le (norm_nonneg _)) (Real.sqrt_nonneg _)

theorem abs_newtonActivationLeg_le (c : Constants) (F : Profiles) (j : ℕ) (r : ℝ)
    {zeta : ℝ → ℝ} {Z : ℝ} (hZ : 1 ≤ Z) (hzeta : ∀ ω : ℝ, |(1 + ω^2)^2 * zeta ω^2| ≤ Z)
    (i : Fin 7) (k : Space3) :
    |newtonActivationLeg c F j r zeta i k| ≤ Z / c.mass * (c.hbar * ‖k‖) := by
  let ω := omega c r k
  have hLeg (b : ℝ) (hb : |b| ≤ Z) : |legEnergy c k * b| ≤ Z / c.mass * (c.hbar * ‖k‖) := by
    rw [abs_mul, abs_of_nonneg (activationLegEnergy_nonneg c k)]
    calc
      _ ≤ legEnergy c k * Z := mul_le_mul_of_nonneg_left hb (activationLegEnergy_nonneg c k)
      _ = _ := by unfold legEnergy; ring
  have hSq {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) : |b^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg b)]
    simpa only [one_pow] using pow_le_pow_left₀ hb.1 hb.2 2
  have hLambda := hSq (F.lambdaRange j ω)
  have hTheta := hSq (trialTheta_range F j ω)
  have hAngular : |softAverageWeight j ω| ≤ 1 := by
    unfold softAverageWeight
    split
    · simp
    · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
  have hDir (t : Fin 3) : |unitDirection k t| ≤ 1 :=
    ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le (unitDirection k) t)).trans
      (norm_unitDirection_le_one k)
  have hProd {b e : ℝ} (hb : |b| ≤ 1) (he : |e| ≤ 1) : |b * e| ≤ Z := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg b) he).trans (hb.trans hZ)
  fin_cases i
  · exact hLeg _ (hzeta ω)
  · exact hLeg _ (hLambda.trans hZ)
  · exact hLeg _ (hTheta.trans hZ)
  · exact hLeg _ (hProd hTheta hAngular)
  · exact hLeg _ (hProd hTheta (hDir 0))
  · exact hLeg _ (hProd hTheta (hDir 1))
  · exact hLeg _ (hProd hTheta (hDir 2))

theorem newtonActivationLeg_two_nonneg (c : Constants) (F : Profiles) (j : ℕ) (r : ℝ)
    (zeta : ℝ → ℝ) (k : Space3) : 0 ≤ newtonActivationLeg c F j r zeta 2 k :=
  mul_nonneg (activationLegEnergy_nonneg c k) (sq_nonneg _)

end QG.Scalar.Fields
