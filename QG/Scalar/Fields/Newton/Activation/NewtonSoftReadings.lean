import QG.Scalar.Fields.Newton.Activation.NewtonReadingEnergy
import QG.Scalar.Fields.Newton.Activation.NewtonActivationLeg
import QG.Scalar.Fields.Newton.Activation.NewtonSoftPlateau

/-! The six soft-leg readings in the original energy coordinates. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.CellRegion Canonical.RadialDelay
open private softAverageWeight softAverageWeight_measurable
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier
open private theta_measurable from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveCarrier
open private trialLength_pos trialTheta_range from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor
open private window_weight_pair from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
open private energy_density from QG.Scalar.Fields.Newton.Activation.NewtonReadingEnergy

set_option autoImplicit false

/-- The soft lambda, scalar, angular and three vector weights after
removing the common one-leg energy factor. -/
def newtonSoftWeights (F : Profiles) (j : ℕ) (ω : ℝ) (k : Space3) : Fin 6 → ℝ :=
  let t := theta F j ω ^ 2
  ![F.lambda j ω ^ 2, t, t * softAverageWeight j ω,
    t * unitDirection k 0, t * unitDirection k 1, t * unitDirection k 2]

theorem newton_soft_readings (c : Constants) (F : Profiles) (j : ℕ) {L r : ℝ}
    (hL : 0 < L) (hr : 0 < r) (ζ : ℝ → ℝ) (f : Amp) (i : Fin 6) :
    newtonReading f L r (newtonActivationLeg c F j r ζ i.succ) =
      (L / r / c.mass) * ∫ k, newtonSoftWeights F j ((L / r)⁻¹ * (c.length * ‖k‖)) k i *
        ScalarModel.sq (toEnergy c f) k := by
  have hLeg (k : Space3) :
      newtonActivationLeg c F j r ζ i.succ k =
        legEnergy c k * newtonSoftWeights F j (omega c r k) k i := by
    fin_cases i <;> rfl
  rw [newtonReading, window_weight_pair, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  have hω : omega c r (L⁻¹ • k) = (L / r)⁻¹ * (c.length * ‖k‖) := by
    rw [omega, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le, inv_div, div_eq_mul_inv]
    ring
  have hDir : unitDirection (L⁻¹ • k) = unitDirection k := by
    unfold unitDirection
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le, mul_inv, smul_smul]
    congr 1
    rw [mul_comm _ ‖k‖⁻¹, mul_assoc, inv_inv, mul_inv_cancel₀ hL.ne', mul_one]
  have hW (ω : ℝ) : newtonSoftWeights F j ω (L⁻¹ • k) i = newtonSoftWeights F j ω k i := by
    simp only [newtonSoftWeights, hDir]
  dsimp only
  rw [newtonPulledWeight, hLeg, hω, hW, energy_density, legEnergy, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hL).le]
  have hm : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  field_simp

theorem newton_soft_weights_measurable_bound (c : Constants) (F : Profiles) (j : ℕ)
    (q : ℝ) (i : Fin 6) :
    Measurable (fun k : Space3 => newtonSoftWeights F j (q⁻¹ * (c.length * ‖k‖)) k i) ∧
      ∀ k : Space3, |newtonSoftWeights F j (q⁻¹ * (c.length * ‖k‖)) k i| ≤ 1 := by
  let ω (k : Space3) := q⁻¹ * (c.length * ‖k‖)
  have hω : Measurable ω := by unfold ω; fun_prop
  have hLambda := ((F.lambdaSmooth j 0).continuous.measurable.comp hω).pow_const 2
  have hTheta := ((theta_measurable F j).comp hω).pow_const 2
  have hAngular := (softAverageWeight_measurable j).comp hω
  have hUnit : Measurable (unitDirection : Space3 → Space3) :=
    measurable_norm.inv.smul measurable_id
  have hDir (t : Fin 3) : Measurable (fun k : Space3 => unitDirection k t) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) t).measurable.comp hUnit
  constructor
  · fin_cases i
    · exact hLambda
    · exact hTheta
    · exact hTheta.mul hAngular
    · exact hTheta.mul (hDir 0)
    · exact hTheta.mul (hDir 1)
    · exact hTheta.mul (hDir 2)
  · intro k
    have hSq {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) : |b ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      simpa only [one_pow] using pow_le_pow_left₀ hb.1 hb.2 2
    have hL := hSq (F.lambdaRange j (ω k))
    have hT := hSq (trialTheta_range F j (ω k))
    have hA : |softAverageWeight j (ω k)| ≤ 1 := by
      unfold softAverageWeight
      split
      · simp
      · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
    have hD (t : Fin 3) : |unitDirection k t| ≤ 1 :=
      ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le (unitDirection k) t)).trans
        (norm_unitDirection_le_one k)
    have hMul {a d : ℝ} (ha : |a| ≤ 1) (hd : |d| ≤ 1) : |a * d| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg a) hd).trans ha
    fin_cases i
    · exact hL
    · exact hT
    · exact hMul hT hA
    · exact hMul hT (hD 0)
    · exact hMul hT (hD 1)
    · exact hMul hT (hD 2)

theorem newton_soft_weights_eventually (c : Constants) (F : Profiles)
    {j : ℕ → ℕ} {q : ℕ → ℝ} {s : ℝ} (hj : Tendsto j atTop atTop)
    (hs : 0 < s) (hq : Tendsto q atTop (𝓝 s)) {k : Space3} (hk : k ≠ 0) (i : Fin 6) :
    ∀ᶠ n in atTop, newtonSoftWeights F (j n) ((q n)⁻¹ * (c.length * ‖k‖)) k i =
      ![1, 1, 1, unitDirection k 0, unitDirection k 1, unitDirection k 2] i := by
  have hPos : 0 < s⁻¹ * (c.length * ‖k‖) :=
    mul_pos (inv_pos.mpr hs) (mul_pos (trialLength_pos (c := c)) (norm_pos_iff.mpr hk))
  have hInv : Tendsto (fun n => (q n)⁻¹) atTop (𝓝 s⁻¹) :=
    (continuousAt_inv₀ hs.ne').tendsto.comp hq
  have hLim := hInv.mul_const (c.length * ‖k‖)
  filter_upwards [newton_soft_plateau F hj hPos hLim] with n hn
  rw [newtonSoftWeights, hn.1, hn.2.1, hn.2.2, one_pow, one_mul, one_mul, one_mul, one_mul]

end QG.Scalar.Fields
