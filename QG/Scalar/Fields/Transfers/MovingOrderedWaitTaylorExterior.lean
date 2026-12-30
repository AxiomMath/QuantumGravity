import QG.Scalar.Fields.Transfers.MovingOrderedWaitMassShell
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSoftSymmetry

/-! The original support, cone and angle factors of the selected Taylor
exterior with its mass profile exposed for the physical subtraction. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.CellRegion Canonical.RadialDelay
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialPhase
open private softLambda softGamma softAngle softAverage softAverageWeight softAverageWeight_measurable
  softDenominator dyadRegion_measurable from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier
open private window_perm carrier_perm weightedEnergy_perm vectorV_perm
  from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection
open private theta_measurable weightedEnergy_measurable vectorV_measurable
  from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveCarrier
open private delayEnergy_perm from QG.Scalar.Scattering.Delay.DelayPieceProjection

private def movingOrderedWaitActivationWeight (c : Constants) (W : Windows) (F : Profiles)
    (a start : ℝ) (i : ℕ) {n : ℕ} (k : Shell n) : ℝ :=
  let r := scale i
  let j := W.stage r
  if dyadRegion c W F a start i k then
    softLambda a (U c F j r k) * softGamma (D c F j r k / F.epsilon j) *
      Real.sin (softAngle (softAverage c F j a r k))
  else 0

private theorem movingOrderedWaitActivationWeight_measurable {c : Constants} {M : UpperMesh}
    (d : Design c M) (F : Profiles) (a start : ℝ) (i n : ℕ) :
    Measurable (movingOrderedWaitActivationWeight c d.windows F a start i : Shell n → ℝ) := by
  let r := scale i
  let j := d.windows.stage r
  have hU : Measurable (U c F j r : Shell n → ℝ) :=
    weightedEnergy_measurable c r (((F.lambdaSmooth j 0).continuous.measurable).pow_const 2) n
  have hV : Measurable (V c F j r : Shell n → ℝ) :=
    weightedEnergy_measurable c r ((theta_measurable F j).pow_const 2) n
  have hD : Measurable (D c F j r : Shell n → ℝ) :=
    (hV.pow_const 2).sub ((vectorV_measurable c F j n r).norm.pow_const 2)
  have hA : Measurable (softAverage c F j a r : Shell n → ℝ) := by
    unfold softAverage
    apply (weightedEnergy_measurable c r
      (((theta_measurable F j).pow_const 2).mul (softAverageWeight_measurable j)) n).div
    exact hV.add ((((Real.smoothTransition.contDiff (n := 0)).continuous.measurable.comp
      (((hV.const_mul 16).div_const a).sub_const 1)).const_sub 1).const_mul (a/16))
  have hL : Measurable (softLambda a ∘ U c F j r : Shell n → ℝ) :=
    (Real.smoothTransition.contDiff (n := 0)).continuous.measurable.comp (((hU.const_mul 8).div_const a).sub_const 1)
  have hG : Measurable (fun k : Shell n => softGamma (D c F j r k / F.epsilon j)) :=
    (Real.smoothTransition.contDiff (n := 0)).continuous.measurable.comp (((hD.div_const _).div_const 2).sub_const 1)
  have hθ : Measurable (softAngle ∘ softAverage c F j a r : Shell n → ℝ) :=
    ((Real.smoothTransition.contDiff (n := 0)).continuous.measurable.comp
      ((hA.const_mul 2).sub_const (1/2))).const_mul (Real.pi/2)
  exact (hL.mul hG |>.mul (Real.measurable_sin.comp hθ)).ite
    (dyadRegion_measurable d F a start i n) measurable_const

private theorem movingOrderedWaitActivationWeight_perm (c : Constants) (W : Windows) (F : Profiles)
    (a start : ℝ) (i : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    movingOrderedWaitActivationWeight c W F a start i (k ∘ σ) =
      movingOrderedWaitActivationWeight c W F a start i k := by
  simp only [movingOrderedWaitActivationWeight, dyadRegion, window_perm, carrier_perm, delayEnergy_perm,
    U, D, V, softAverage, weightedEnergy_perm, vectorV_perm]
  split_ifs with h <;> simp_all

private theorem movingOrderedWaitActivationWeight_bound (c : Constants) (W : Windows) (F : Profiles)
    (a start : ℝ) (i : ℕ) {n : ℕ} (k : Shell n) :
    |movingOrderedWaitActivationWeight c W F a start i k| ≤ 1 := by
  unfold movingOrderedWaitActivationWeight
  split_ifs
  · have hS (t : ℝ) : |Real.smoothTransition t| ≤ 1 := by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg t)]
      exact Real.smoothTransition.le_one t
    simp only [softLambda,softGamma,abs_mul]
    exact (mul_le_mul (mul_le_mul (hS _) (hS _) (abs_nonneg _) zero_le_one)
      (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq (by norm_num)
  · simp

variable {c : Constants} (x : Realized c) {M : UpperMesh} (d : Design c M)
  (F : Profiles) (a start : ℝ) (i : ℕ)

private def movingOrderedWaitActivationObservable : ShellObservable ℝ where
  value := fun _ => movingOrderedWaitActivationWeight c d.windows F a start i
  measurable := movingOrderedWaitActivationWeight_measurable d F a start i
  perm := fun _ => movingOrderedWaitActivationWeight_perm c d.windows F a start i

/-- The exterior without its mass factor. This uses the exact selected
dyadic region, low-energy ramp, cone ramp and angular multiplier. -/
def movingOrderedWaitActivation : Op x.H :=
  ((movingOrderedWaitActivationObservable d F a start i).spectral (fockCoordinates x.F)).bounded
    (fun t => (max (-1) (min t 1) : ℝ))

private theorem movingOrderedWaitActivation_borel :
    IsBoundedBorel (fun t : ℝ => ((max (-1) (min t 1) : ℝ) : ℂ)) := by
  refine ⟨(measurable_const.max (measurable_id.min measurable_const)).complex_ofReal,1,fun t => ?_⟩
  rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

/-- The original spectral measure reads the exact unfactored exterior
on every sector of the physical Fock space. -/
theorem movingOrderedWaitActivation_wave (n : ℕ) (v : x.H.E) :
    x.F.wave n (movingOrderedWaitActivation x d F a start i v) =ᵐ[volume] fun k =>
      (movingOrderedWaitActivationWeight c d.windows F a start i k : ℂ) • x.F.wave n v k := by
  filter_upwards [(movingOrderedWaitActivationObservable d F a start i).spectral_bounded
    (fockCoordinates x.F) movingOrderedWaitActivation_borel n v] with k hk
  change x.F.wave n (movingOrderedWaitActivation x d F a start i v) k = _ at hk
  rw [hk]
  have h := abs_le.mp (movingOrderedWaitActivationWeight_bound c d.windows F a start i k)
  simp only [movingOrderedWaitActivationObservable,min_eq_left h.2,max_eq_right h.1]
  rfl

/-- The mass profile of the scattering exterior is evaluated in physical energy per dyad.
The factor `c.mass` converts to its normalized energy. -/
def movingOrderedWaitTaylorMassProfile (c : Constants) (a e : ℝ) : ℝ :=
  AnnularFrame.chi (e/c.mass/a) / (e/c.mass)

theorem movingOrderedWaitTaylorMassProfile_measurable (c : Constants) (a : ℝ) :
    Measurable (movingOrderedWaitTaylorMassProfile c a) :=
  ((AnnularFrame.chi_smooth 0).continuous.measurable.comp
    ((measurable_id.div_const c.mass).div_const a)).div (measurable_id.div_const c.mass)

theorem movingOrderedWaitTaylorMassProfile_bound (c : Constants) {a : ℝ} (ha : 0 < a) (e : ℝ) :
    |movingOrderedWaitTaylorMassProfile c a e| ≤ 2/a := by
  unfold movingOrderedWaitTaylorMassProfile
  by_cases h : AnnularFrame.chi (e/c.mass/a) = 0
  · rw [h,zero_div,abs_zero]; positivity
  · have hS := AnnularFrame.chi_support (subset_tsupport _ h)
    have he : a/2 < e/c.mass := by
      have ht := (lt_div_iff₀ ha).mp hS.1
      linarith
    have he' : 0 < e/c.mass := lt_trans (by positivity) he
    rw [abs_div,abs_of_pos he']
    exact (div_le_div_of_nonneg_right (AnnularFrame.chi_abs_le_one _) he'.le).trans
      ((div_le_div_iff₀ he' ha).mpr (by linarith))

/-- The scattering selected exterior equals the physical activation times the unsubtracted
mass profile on the original Fock space. -/
theorem movingOrderedWaitTaylorExterior_factor (ha : 0 < a) :
    trialSoftMultiplier x d F a start i =
      movingOrderedWaitActivation x d F a start i * x.F.energy.bounded
        (fun t => (movingOrderedWaitTaylorMassProfile c a (t/scale i) : ℂ)) := by
  let f (t : ℝ) := (movingOrderedWaitTaylorMassProfile c a (t/scale i) : ℂ)
  have hf : IsBoundedBorel f := ⟨((movingOrderedWaitTaylorMassProfile_measurable c a).comp
    (measurable_id.div_const _)).complex_ofReal,2/a,fun t => by
      rw [show f t = (_ : ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs]
      exact movingOrderedWaitTaylorMassProfile_bound c ha _⟩
  apply ContinuousLinearMap.ext
  intro v
  apply wave_extensionality x.F
  intro n
  filter_upwards [trialSoftMultiplier_wave x d F ha start i n v,
    movingOrderedWaitActivation_wave x d F a start i n (x.F.energy.bounded f v),
    fock_energy_bounded_wave x.F hf n v] with k h₁ h₂ h₃
  rw [show (movingOrderedWaitActivation x d F a start i * x.F.energy.bounded f) v =
    movingOrderedWaitActivation x d F a start i (x.F.energy.bounded f v) from rfl]
  rw [h₁,h₂,h₃,smul_smul]
  congr 1
  simp only [trialSoftMultiplierWeight,movingOrderedWaitActivationWeight,f,movingOrderedWaitTaylorMassProfile,energy]
  split_ifs with h
  · push_cast
    rw [show (freeTotal c.hbar k).1 / c.mass / scale i = (freeTotal c.hbar k).1 / scale i / c.mass by ring]
    ring
  · simp

end QG.Scalar.Fields
