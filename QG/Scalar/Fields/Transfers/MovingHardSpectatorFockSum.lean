import QG.Scalar.Fields.Transfers.MovingHardSpectatorFockReverse
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionSandwich

/-! Finite mixed Cartesian collision rows in the original trial shell. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering Canonical.CellRegion Canonical.RadialDelay Canonical.LogMass

/-- One measured Cartesian coefficient in the several-leg term. Both
lists have at least two active legs, and both hard counts include all
hard spectators. The soft momenta are among the Cartesian variables. -/
structure MixedCollisionRow (j : ℕ) where
  m : ℕ
  n : ℕ
  l : ℕ
  inputHard : Finset (Fin (n+2))
  outputHard : Finset (Fin (m+2))
  inputNonempty : inputHard.Nonempty
  outputNonempty : outputHard.Nonempty
  inputBound : inputHard.card + l ≤ j
  outputBound : outputHard.card + l ≤ j
  radius : ℝ
  bound : ℝ
  radius_nonneg : 0 ≤ radius
  spectatorEnergy : Modes l → ℝ
  energy_measurable : Measurable spectatorEnergy
  kernel : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ
  kernel_measurable : ∀ d e, Measurable (kernel d e)
  kernel_bound : ∀ d e z, ‖kernel d e z‖ ≤ bound
  kernel_support : ∀ d e {z}, kernel d e z ≠ 0 →
    (∀ i, ‖z.1 i‖ ≤ radius) ∧ (∀ i, ‖z.2 i‖ ≤ radius)

namespace MixedCollisionRow

variable {j : ℕ} (A : MixedCollisionRow j)
variable {H : Hilbert} {c : Constants} (F : Fock H c.hbar)

/-- One row with its two separated spectator words and its physical
screened and Bose end maps. The coefficient is used once. -/
def operator (r : ℝ) : Op H :=
  hardMixedCollisionBlock F r A.inputHard A.outputHard
    (hardSpectatorCartesianRow c A.energy_measurable A.radius_nonneg
      A.kernel_measurable A.kernel_bound A.kernel_support)

/-- The explicit price of the row is independent of the dyadic
radius at fixed compact kernel bound and active and spectator sizes. -/
def price : ℝ :=
  Real.sqrt (((A.inputHard.card+A.l).choose A.inputHard.card : ℝ) *
    ((A.outputHard.card+A.l).choose A.outputHard.card : ℝ)) *
  ((1 + ∫ q, ‖hardSpectatorAngularEta q‖)^(A.l+A.l) *
    (Real.sqrt (Fintype.card (Spins (A.m+2))) *
      (Fintype.card (Spins (A.n+2)) *
        Real.sqrt (spatialTrialRowPrice (A.m+1) A.n A.radius A.bound))))

theorem operator_norm (r : ℝ) : ‖A.operator F r‖ ≤ A.price := by
  let T := hardSpectatorCartesianRow c A.energy_measurable A.radius_nonneg
    A.kernel_measurable A.kernel_bound A.kernel_support
  refine (hardMixedCollisionBlock_norm F r A.inputHard A.outputHard T).trans ?_
  unfold price
  gcongr
  refine ContinuousLinearMap.opNorm_le_bound T (by positivity) fun u => ?_
  let R := spatialTrialActiveSpinRow c (dm A.l) A.energy_measurable A.radius_nonneg
    A.kernel_measurable A.kernel_bound A.kernel_support 0
  change ‖(hardSpectatorCarrier (A.m+2) A.l).symm (R (hardSpectatorCarrier (A.n+2) A.l u))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  refine (R.le_opNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right (spatialTrialActiveSpinRow_norm_le c (dm A.l)
    A.energy_measurable A.radius_nonneg A.kernel_measurable A.kernel_bound A.kernel_support 0)
    (norm_nonneg _)

theorem operator_momentum (r : ℝ) {B : Set Space3} (hB : MeasurableSet B) :
    Commute (A.operator F r) (F.charge.P (Prod.snd ⁻¹' B)) :=
  hardMixedCollisionBlock_momentum hB c F A.energy_measurable A.radius_nonneg
    A.kernel_measurable A.kernel_bound A.kernel_support r A.inputHard A.outputHard
    A.inputNonempty A.outputNonempty

theorem operator_decay (r : ℝ) (ϑ : Cutoff) (v : H.E) :
    Tendsto (fun t => A.operator F r (F.free t v)) (cocompact ℝ) (𝓝 0) :=
  hardMixedCollisionBlock_decay c F A.energy_measurable A.radius_nonneg
    A.kernel_measurable A.kernel_bound A.kernel_support r ϑ A.inputHard A.outputHard v

end MixedCollisionRow

variable {H : Hilbert} {c : Constants} (F : Fock H c.hbar)
variable {ι : Type*} {j : ℕ} (s : Finset ι) (A : ι → MixedCollisionRow j)

/-- The finite sum over the ordered terms at stage (j). -/
def movingHardCollisionSum (r : ℝ) : Op H :=
  ∑ i ∈ s, (A i).operator F r

theorem movingHardCollisionSum_norm (r : ℝ) :
    ‖movingHardCollisionSum F s A r‖ ≤ ∑ i ∈ s, (A i).price :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (A i).operator_norm F r)

theorem movingHardCollisionSum_momentum (r : ℝ) {B : Set Space3} (hB : MeasurableSet B) :
    Commute (movingHardCollisionSum F s A r) (F.charge.P (Prod.snd ⁻¹' B)) :=
  Commute.sum_left s _ _ fun i _ => (A i).operator_momentum F r hB

/-- The two-ended limit survives the complete finite stage sum, with
no density or time cutoff imposed on the original Fock vector. -/
theorem movingHardCollisionSum_decay (r : ℝ) (ϑ : Cutoff) (v : H.E) :
    Tendsto (fun t => movingHardCollisionSum F s A r (F.free t v)) (cocompact ℝ) (𝓝 0) := by
  simpa only [movingHardCollisionSum, sum_apply, Finset.sum_const_zero] using
    tendsto_finsetSum s (fun i _ => (A i).operator_decay F r ϑ v)

/-- Closing the stage list under reversal makes exactly this ordered
sum self-adjoint. The reversal is a permutation of the original terms. -/
theorem movingHardCollisionSum_selfAdjoint (r : ℝ) (σ : Equiv.Perm ι)
    (hs : s.map σ.toEmbedding = s)
    (hσ : ∀ i ∈ s, star ((A i).operator F r) = (A (σ i)).operator F r) :
    IsSelfAdjoint (movingHardCollisionSum F s A r) := by
  change star (∑ i ∈ s, (A i).operator F r) = _
  rw [star_sum]
  calc
    _ = ∑ i ∈ s, (A (σ i)).operator F r := Finset.sum_congr rfl hσ
    _ = ∑ i ∈ s.map σ.toEmbedding, (A i).operator F r :=
      (Finset.sum_map s σ.toEmbedding (fun i => (A i).operator F r)).symm
    _ = _ := by rw [hs]; rfl

end QG.Scalar.Fields
