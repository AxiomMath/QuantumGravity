import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledShiftSupport
import Mathlib.MeasureTheory.Function.Floor

/-! Joint sharp occupations in the original divided calibration annuli. -/

noncomputable section
open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Fields Recognition
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialPhase

private theorem countBandNumber_eq_card {m : ℕ} (k : Shell m)
    {V : Set Space3} (hV : MeasurableSet V) :
    (relativeEntry_countBandNumber V hV).value m k = (trialActiveLegs V k).card := by
  change (∑ i : Fin m, if k i ∈ V then (1 : ℝ) else 0) = _
  simp [trialActiveLegs]

/-- Measure the original annular occupations jointly, on the same shells
as the physical gate and the installed Einstein kernel. -/
def responseCalibrationJointCounts (j : ℕ) : ShellObservable (Index j → ℕ) where
  value _ k a := (trialActiveLegs (annulus a) k).card
  measurable m := Measurable.of_eval fun a => by
    have h := (relativeEntry_countBandNumber (annulus a) (annulus_measurable a)).measurable m
    rw [show (relativeEntry_countBandNumber (annulus a) (annulus_measurable a)).value m =
      (fun k : Shell m => ((trialActiveLegs (annulus a) k).card : ℝ)) from
        funext fun k => countBandNumber_eq_card k (annulus_measurable a)] at h
    simpa only [Function.comp_def, Nat.floor_natCast] using Nat.measurable_floor.comp h
  perm m e k := by
    funext a
    exact_mod_cast (countBandNumber_eq_card (k ∘ e) (annulus_measurable a)).symm.trans
      (((relativeEntry_countBandNumber (annulus a) (annulus_measurable a)).perm m e k).trans
        (countBandNumber_eq_card k (annulus_measurable a)))

/-- The sharp subspace projection for one original count profile. -/
def responseCalibrationCountPiece {H : Hilbert} (S : Sectors H) {j : ℕ}
    (n : Index j → ℕ) : Op H :=
  ((responseCalibrationJointCounts j).spectral S).P {n}

theorem responseCalibration_countPiece_sharp {H : Hilbert} (S : Sectors H) {j : ℕ}
    (n : Index j → ℕ) (v : H.E) :
    responseCalibrationSharp S n (responseCalibrationCountPiece S n v) := by
  intro a
  let A := responseCalibrationJointCounts j
  let B := relativeEntry_countBandNumber (annulus a) (annulus_measurable a)
  let w := responseCalibrationCountPiece S n v
  apply S.ext
  intro m
  filter_upwards [A.spectral_event S {n} (measurableSet_singleton _) m v,
    B.spectral_event S {(n a : ℝ)} (measurableSet_singleton _) m w] with k hA hB
  change S.wave m w k = _ at hA
  rw [hB, hA]
  by_cases hk : A.value m k = n
  · have he : B.value m k = (n a : ℝ) := by
      rw [countBandNumber_eq_card]
      exact congrArg (fun p : Index j → ℕ => (p a : ℝ)) hk
    simp [hk, he]
  · simp [hk]

/-- The finite count box at a fixed stage. -/
def responseCalibrationCountBox (j : ℕ) (N : ℕ) : Finset (Index j → ℕ) :=
  Fintype.piFinset fun _ => Finset.range (N+1)

theorem responseCalibration_mem_countBox {j N : ℕ} (n : Index j → ℕ) :
    n ∈ responseCalibrationCountBox j N ↔ ∀ a, n a ≤ N := by
  simp [responseCalibrationCountBox, Fintype.mem_piFinset]

/-- A wave supported in the count box is resolved by its joint singleton
projections. The condition is imposed on the original sector measure. -/
theorem responseCalibration_countPiece_sum {H : Hilbert} (S : Sectors H) {j N : ℕ}
    (v : H.E) (hv : ∀ m, ∀ᵐ k ∂volume, (responseCalibrationJointCounts j).value m k ∉
      responseCalibrationCountBox j N → S.wave m v k = 0) :
    (∑ n ∈ responseCalibrationCountBox j N, responseCalibrationCountPiece S n v) = v := by
  let A := responseCalibrationCountBox j N
  let O := responseCalibrationJointCounts j
  apply S.ext
  intro m
  have hAll : ∀ᵐ k ∂volume, ∀ n, S.wave m (responseCalibrationCountPiece S n v) k =
      if O.value m k = n then S.wave m v k else 0 := by
    refine ae_all_iff.mpr fun n => ?_
    simpa only [responseCalibrationCountPiece, mem_singleton_iff, O] using
      O.spectral_event S {n} (measurableSet_singleton _) m v
  filter_upwards [Fields.wave_sum S A (fun n => responseCalibrationCountPiece S n v) m,
    hAll, hv m] with k hSum hPiece hZero
  rw [hSum]
  rw [Finset.sum_apply]
  simp only [hPiece]
  rw [Finset.sum_ite_eq]
  split
  · rfl
  · rename_i hk
    exact (hZero hk).symm

end QG.Scalar.Scattering.ParticleCalibration
