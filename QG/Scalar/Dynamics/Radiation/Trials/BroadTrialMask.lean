import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalEdge
import QG.Scalar.Fields.Newton.Activation.NewtonActivationLeg
import QG.Scalar.Laboratory.Newton.Flow.NewtonDilationTruncation

/-! The six soft coordinates on the unit shell. Their angular test uses
the original measured energy and momentum of the first edge. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open MeasureTheory
open Geometry.Dirichlet
open Canonical.CellRegion (bandScale Profiles)
open private softLambda softGamma softAngle softDenominator
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier
open private realMultiplier_physical pair_weight_move from QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier
open private window_weight_pair from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli

private abbrev E := ↥freeSpace

/-- The two masks left when the strong guard and the angular taper equal one. -/
def broadTrialMask (a : ℝ) (p : Fin 7 → ℝ) : ℝ :=
  (softLambda a (p 1) * Real.sin (softAngle (p 3 / softDenominator a (p 2)))) ^ 2

/-- Subtract the plateau before multiplying by the saturated mass. -/
def broadTrialConeLoss (ε : ℝ) (p : Fin 7 → ℝ) : ℝ :=
  softGamma ((p 2 ^ 2 - (p 4 ^ 2 + p 5 ^ 2 + p 6 ^ 2)) / ε) ^ 2 - 1

variable (c : Constants) (F : Profiles) (j : ℕ)

private theorem leg_bound (i : Fin 7) (k : Space3) :
    |newtonActivationLeg c F j 1 (fun _ => 0) i k| ≤ 1 / c.mass * (c.hbar * ‖k‖) :=
  abs_newtonActivationLeg_le c F j 1 le_rfl (fun _ => by norm_num) i k

private theorem rate_nonneg : 0 ≤ 1 / c.mass := div_nonneg zero_le_one (Real.sqrt_nonneg _)

/-- The first slot is zero. The strong guard will be removed by its
own small-ball estimate before these readings are used. -/
def broadTrialSoftReads (z : E) (i : Fin 7) : ℝ :=
  newtonStrongReading zero_lt_one zero_lt_one (rate_nonneg c)
    (newtonActivationLeg_measurable c F j 1 measurable_const i) (leg_bound c F j i) z

theorem broad_trial_reads_at {f : Amp} (hy : X 2 (toEnergy c f)) (i : Fin 7) :
    broadTrialSoftReads c F j (trialStrongPoint hy) i =
      newtonReading f 1 1 (newtonActivationLeg c F j 1 (fun _ => 0) i) :=
  newtonStrongReading_physical _ _ _ _ _ hy

private theorem reads_integral {y : Amp} (hy : X 2 y) (i : Fin 7) :
    broadTrialSoftReads c F j (trialStrongPoint hy) i =
      ∫ k, newtonActivationLeg c F j 1 (fun _ => 0) i k / (c.hbar * ‖k‖) * ScalarModel.sq y k := by
  rw [broadTrialSoftReads,newtonStrongReading,newtonEnergyMultiplier,realMultiplier_physical,
    trialWeakPhasePair_physical,pair_weight_move,window_weight_pair]
  simp only [newtonEnergyReadingSymbol,newtonPulledWeight,one_pow,inv_one,one_smul,div_one,one_mul]
  ring

theorem broad_trial_read_pos (z : E) : 0 ≤ broadTrialSoftReads c F j z 2 := by
  obtain ⟨y,hy,he⟩ := freeSpace_realize z.property
  rw [← (Subtype.ext he : trialStrongPoint hy = z),reads_integral]
  exact integral_nonneg fun k => mul_nonneg
    (div_nonneg (newtonActivationLeg_two_nonneg _ _ _ _ _ k)
      (mul_nonneg c.quantum.le (norm_nonneg k))) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem broad_trial_reads_cut (k : ℕ)
    (h : ∀ i : Fin 7, ∀ x ∉ Metric.ball (0 : Space3) (k:ℝ),
      newtonActivationLeg c F j 1 (fun _ => 0) i x = 0) (z : E) :
    broadTrialSoftReads c F j (newtonCut k z) = broadTrialSoftReads c F j z := by
  obtain ⟨y,hy,he⟩ := freeSpace_realize z.property
  funext i
  rw [← (Subtype.ext he : trialStrongPoint hy = z),newtonCut_apply,reads_integral,reads_integral]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Metric.ball (0 : Space3) (k:ℝ)
  · simp only [ScalarModel.sq,energyCutoff,indicator_of_mem hx]
  simp only [h i x hx,zero_div,zero_mul]

end QG.Scalar.Dynamics.Radiation
