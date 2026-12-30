import QG.Scalar.Fields.Transfers.MovingDistinguishedGuards
import QG.Scalar.Fields.Transfers.MovingOrderedWaitMeasuredGates
import QG.Scalar.Fields.Transfers.MovingOrderedWaitTaylorExterior
import QG.Scalar.Fields.Transfers.MovingOrderedWaitStrongGuard
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramShell

/-! Exact identification of the strong endpoint measurement with the
ordered Taylor guard on the same physical Cartesian coordinates. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering Canonical.CellRegion Canonical.RadialDelay
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialPhase
open private movingOrderedWaitActivationWeight from QG.Scalar.Fields.Transfers.MovingOrderedWaitTaylorExterior
open private trialOrderedGuardWeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramShell

/-- The strong guard uses normalized shell energy and the original
reference length. Its hard-energy measurement can still be kept in
physical energy units. -/
def movingOrderedWaitStrongWeight (c : Constants) (r : ℝ) (ζ : ℝ → ℝ) (k : Space3) : ℝ :=
  legEnergy c k * ((1+(omega c r k)^2)^2 * (ζ (omega c r k))^2) / r

/-- The strong weight is the same weighted additive observable in
the Cartesian wave number and in shell units. -/
theorem movingOrderedWaitStrongWeight_eq (c : Constants) {r : ℝ} (hr : r ≠ 0)
    (ζ : ℝ → ℝ) (k : Space3) :
    movingOrderedWaitStrongWeight c r ζ k =
      movingStrongGuardWeight (c.hbar * c.length / c.mass) (r*c.length) (ζ ∘ omega c r) k := by
  have hlen : c.length ≠ 0 := (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)).ne'
  unfold movingOrderedWaitStrongWeight movingStrongGuardWeight legEnergy omega
  simp only [Function.comp_apply]
  field_simp

/-- This is the literal smooth strong threshold selected in the
ordered construction, flat through 25 and vanishing from 64. -/
def movingOrderedWaitStrongProfile (a t : ℝ) : ℂ :=
  (Real.smoothTransition ((64 - t/a)/39) : ℂ)

theorem movingOrderedWaitStrongProfile_borel (a : ℝ) : IsBoundedBorel (movingOrderedWaitStrongProfile a) := by
  refine ⟨?_,1,fun t => ?_⟩
  · unfold movingOrderedWaitStrongProfile
    fun_prop
  · rw [movingOrderedWaitStrongProfile,Complex.norm_real,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _

/-- Equality is on the original completed physical Fock space and holds
sector by sector with all occupations retained. -/
theorem movingOrderedWaitStrongGuard_eq {c : Constants} (x : Realized c) (a : ℝ) {r : ℝ} (hr : r ≠ 0)
    {ζ : ℝ → ℝ} (hζ : Measurable ζ) :
    let w := movingStrongGuardWeight (c.hbar * c.length / c.mass) (r*c.length) (ζ ∘ omega c r)
    let hw : Measurable w := movingStrongGuardWeight_measurable _ _
      (hζ.comp (measurable_norm.const_mul c.length |>.const_mul r))
    movingOrderedWaitAdditiveGate x hw (movingOrderedWaitStrongProfile a) = trialOrderedStrongGuard x a r hζ := by
  intro w hw
  let S := fockCoordinates x.F
  let G := movingOrderedWaitAdditiveGate x hw (movingOrderedWaitStrongProfile a)
  apply ContinuousLinearMap.ext
  intro v
  apply S.ext
  intro n
  filter_upwards [(sharpAdditiveObservable w hw).spectral_bounded S
    (movingOrderedWaitStrongProfile_borel a) n v, trialOrderedStrongGuard_wave x a r hζ n v] with k h₁ h₂
  change x.F.wave n (G v) k = x.F.wave n (trialOrderedStrongGuard x a r hζ v) k
  change x.F.wave n (G v) k = _ at h₁
  rw [h₁,h₂]
  congr 1
  change movingOrderedWaitStrongProfile a (∑ i, w (k i)) = (trialOrderedGuardWeight c a r ζ k : ℂ)
  simp only [w, ← movingOrderedWaitStrongWeight_eq c hr, movingOrderedWaitStrongWeight, trialOrderedGuardWeight,
    weightedEnergy, Finset.sum_div, movingOrderedWaitStrongProfile]

private theorem strongProfile_eq (t : ℝ) :
    movingOrderedWait_strongProfile t = Real.smoothTransition ((64-t)/39) := by
  let z := (t-25)/39
  have hz : (64-t)/39 = 1-z := by dsimp [z]; ring
  rw [hz]
  change 1 - Real.smoothTransition z = Real.smoothTransition (1-z)
  have h : expNegInvGlue z + expNegInvGlue (1-z) ≠ 0 :=
    (Real.smoothTransition.pos_denom z).ne'
  unfold Real.smoothTransition
  rw [sub_sub_cancel, add_comm (expNegInvGlue (1-z))]
  field_simp
  ring

/-- The original strong exterior is exactly the scattering strong endpoint guard times the
remaining activation, in the all-occupation carrier. -/
theorem movingOrderedWait_strongGuard_factor {c : Constants} (x : Realized c)
    {M : UpperMesh} (d : Design c M) (F : Profiles) (a start : ℝ) (i : ℕ)
    {ζ : ℝ → ℝ} (hζ : Measurable ζ) :
    movingOrderedWait_strongGuard (fockCoordinates x.F) d F a start i ζ hζ =
      trialOrderedStrongGuard x a (scale i) hζ * movingOrderedWaitActivation x d F a start i := by
  let A := movingOrderedWaitActivation x d F a start i
  let G := trialOrderedStrongGuard x a (scale i) hζ
  apply ContinuousLinearMap.ext
  intro v
  apply wave_extensionality x.F
  intro n
  filter_upwards [movingOrderedWait_strongGuard_wave (fockCoordinates x.F) d F a start i ζ hζ n v,
    trialOrderedStrongGuard_wave x a (scale i) hζ n (A v),
    movingOrderedWaitActivation_wave x d F a start i n v] with k hFull hG hA
  change x.F.wave n (movingOrderedWait_strongGuard (fockCoordinates x.F) d F a start i ζ hζ v) k = _ at hFull
  change _ = x.F.wave n (G (A v)) k
  rw [hFull,hG,hA,smul_smul]
  simp only [fockCoordinates, movingOrderedWait_strongWeight, movingOrderedWaitActivationWeight]
  split_ifs
  · congr 1
    rw [strongProfile_eq, trialOrderedGuardWeight]
    push_cast
    ring
  · simp


end QG.Scalar.Fields
