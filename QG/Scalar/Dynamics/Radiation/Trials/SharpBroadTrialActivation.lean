import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialMask
import QG.Scalar.Fields.Newton.Activation.NewtonActivationValue
import QG.Scalar.Fields.Newton.Activation.NewtonStrongReading
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinRoundedWitness

/-! The squared activation on the active mass support. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering Canonical.CellRegion Canonical.RadialDelay

set_option autoImplicit false

/-- On the small order-two ball, the strong guard equals one on the active
mass support, leaving only the soft mask and the squared cone factor. -/
theorem broad_trial_activation {c : Constants} {M : UpperMesh} (d : Design c M)
    (F : Profiles) {a l : ℝ} (ha : 0 < a) (hl : 0 < l) (i : ℕ)
    {f : Amp} (hy : X 2 (toEnergy c f))
    (hY : xNorm 2 (toEnergy c f) ≤ Real.sqrt (c.mass * a) / (4 * (1 + c.length ^ 2)))
    (hMass : movingOrderedWaitTaylorMassProfile c a
      (l / scale i * normAmp (toEnergy c f) ^ 2) ≠ 0) :
    let j := d.windows.stage (scale i)
    let p := fun t => newtonReading f l (scale i)
      (newtonActivationLeg c F j (scale i) (fun _ => 0) t)
    newtonActivationValue d F a i (trialOrderedExteriorTaper d.windows i) f l ^ 2 =
      broadTrialMask a p * (1 + broadTrialConeLoss (F.epsilon j) p) := by
  intro j p
  let ζ := trialOrderedExteriorTaper d.windows i
  let q (t : Fin 7) := newtonReading f l (scale i) (newtonActivationLeg c F j (scale i) ζ t)
  have hr : 0 < scale i := by unfold scale; positivity
  have hReading : q 0 ≤ 25 * a := by
    apply newton_strong_reading ha hl hr hy hY hMass F j (ζ := ζ)
    intro w
    change |trialPrimeTheta j w| ≤ 1
    exact (abs_of_nonneg (trialPrimeTheta_range j w).1).trans_le (trialPrimeTheta_range j w).2
  have hStrong := movingOrderedWait_strongProfile_low ((div_le_iff₀ ha).mpr hReading)
  have hSoft (t : Fin 7) (ht : t ≠ 0) : q t = p t := by
    have hLeg : newtonActivationLeg c F j (scale i) ζ t =
        newtonActivationLeg c F j (scale i) (fun _ => 0) t := by
      fin_cases t
      · exact (ht rfl).elim
      all_goals rfl
    exact congrArg (newtonReading f l (scale i)) hLeg
  change newtonActivationSymbol a (F.epsilon j) q ^ 2 =
    broadTrialMask a p * (1 + broadTrialConeLoss (F.epsilon j) p)
  rw [newtonActivationSymbol, hStrong, one_mul,
    hSoft 1 (by decide), hSoft 2 (by decide), hSoft 3 (by decide),
    hSoft 4 (by decide), hSoft 5 (by decide), hSoft 6 (by decide), broadTrialMask, broadTrialConeLoss]
  ring

end QG.Scalar.Dynamics.Radiation
