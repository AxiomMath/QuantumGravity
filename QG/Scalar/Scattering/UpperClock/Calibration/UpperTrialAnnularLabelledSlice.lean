import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularLabelledCount
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialDividedLadders

/-! Exact divided-ladder compression between the labelled annular Fock
inputs at the two physical counts. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
variable {V : Set Space3} (hV : MeasurableSet V)

/-- The normalized labelled Hilbert space before moving unchanged active
legs into the Cartesian spectator factor. -/
abbrev TrialAnnularLabels (V : Set Space3) (p q : ℕ) :=
  Lp (EuclideanSpace ℂ (Spins p × Spins q)) 2 (trialAnnularMeasure V p q)

/-- Compress a localized row between the physical count carriers, with
the divided ladder coefficient for the unchanged active occupation. -/
def trialAnnularFockSlice (o i s d : ℕ) (r : ℝ)
    (T : TrialAnnularLabels V (s+i) d →L[ℂ]
      TrialAnnularLabels V (s+o) d) : Op H :=
  (trialDividedLadderFactor r o i s : ℂ) • (trialAnnularFockLabelledInput F hV (s+o) d).adjoint.comp
    (T.comp (trialAnnularFockLabelledInput F hV (s+i) d))

theorem trialAnnularFockSlice_norm_sq_le (o i s d : ℕ) {r B : ℝ}
    (hr : 1 ≤ r) (hB : 0 ≤ B) (hs : (s : ℝ) ≤ B*r^2)
    (T : TrialAnnularLabels V (s+i) d →L[ℂ]
      TrialAnnularLabels V (s+o) d) (v : H.E) :
    ‖trialAnnularFockSlice F hV o i s d r T v‖ ^ 2 ≤
      (B+(o : ℝ)+(i : ℝ))^(o+i) * ‖T‖ ^ 2 *
        (Boson.sectorMass (F.wave ((s+i)+d) v)).real (trialActiveCountEvent V ((s+i)+d) (s+i)) := by
  let u := trialAnnularFockLabelledInput F hV (s+i) d v
  let A := (trialAnnularFockLabelledInput F hV (s+o) d).adjoint
  have hA : ‖A‖ ≤ 1 := by
    change ‖(trialAnnularFockLabelledInput F hV (s+o) d).adjoint‖ ≤ 1
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact trialAnnularFockLabelledInput_norm_le F hV (s+o) d
  have hAT : ‖A (T u)‖ ≤ ‖T‖ * ‖u‖ := calc
    _ ≤ ‖A‖ * ‖T u‖ := A.le_opNorm _
    _ ≤ ‖T u‖ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hA (norm_nonneg _)
    _ ≤ _ := T.le_opNorm _
  change ‖(trialDividedLadderFactor r o i s : ℂ) • A (T u)‖ ^ 2 ≤ _
  calc
    _ = (trialDividedLadderFactor r o i s)^2 * ‖A (T u)‖ ^ 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    _ ≤ (B+(o : ℝ)+(i : ℝ))^(o+i) * (‖T‖ * ‖u‖)^2 :=
      mul_le_mul (trialDividedLadderFactor_sq_le hr hB o i s hs)
        ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hAT) (sq_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_pow, mul_assoc]
      congr 1
      exact congrArg (fun z : ℝ => ‖T‖ ^ 2 * z)
        (trialAnnularFockLabelledInput_norm_sq F hV (s+i) d v)

end QG.Scalar.Scattering
