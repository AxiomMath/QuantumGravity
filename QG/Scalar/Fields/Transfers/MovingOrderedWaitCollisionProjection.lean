import QG.Scalar.Fields.Transfers.MovingOrderedWaitHard
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSoftShell

/-! The full hard-list restriction on the canonical ordered trial. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Scattering Canonical.CellRegion
open Canonical.RadialDelay
open private dyadRegion_measurable from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier
open private window_perm carrier_perm weightedEnergy_perm vectorV_perm
  from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection
open private delayEnergy_perm from QG.Scalar.Scattering.Delay.DelayPieceProjection
open private trialSoftRegion_energy from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSoftShell

variable {c : Constants} {M : UpperMesh}

/-- On the dimensionless trial scale, each hard leg has measured energy
at least the closed lower edge. The bound is on the full particle count
and the upper hard count is the very same stage as in the dyad. -/
def movingOrderedWait_collisionRegion (d : Design c M) (F : Profiles) (a start : ℝ)
    (i n : ℕ) : Set (Shell n) :=
  {k | dyadRegion c d.windows F a start i k ∧
    (n : ℝ) ≤ (scale i)^3 ∧
    (∑ j, movingOrderedWait_hardWeight (c.hbar/c.mass) (scale i) (k j)) ∈
      Icc 1 (d.windows.stage (scale i) : ℝ)}

private theorem movingOrderedWait_collisionRegion_measurable (d : Design c M) (F : Profiles)
    (a start : ℝ) (i n : ℕ) :
    MeasurableSet (movingOrderedWait_collisionRegion d F a start i n) := by
  apply (dyadRegion_measurable d F a start i n).inter
  exact (MeasurableSet.const _).inter (measurableSet_Icc.preimage
    (Finset.measurable_sum _ fun j _ => (movingOrderedWait_hardWeight_measurable _ _).comp
      (measurable_pi_apply j)))

private theorem movingOrderedWait_collisionRegion_perm (d : Design c M) (F : Profiles)
    (a start : ℝ) (i n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    k ∘ σ ∈ movingOrderedWait_collisionRegion d F a start i n ↔
      k ∈ movingOrderedWait_collisionRegion d F a start i n := by
  simp only [movingOrderedWait_collisionRegion, mem_ofPred_eq, dyadRegion, window_perm,
    carrier_perm, delayEnergy_perm, U, D, V, weightedEnergy_perm, vectorV_perm]
  rw [show (∑ j, movingOrderedWait_hardWeight (c.hbar/c.mass) (scale i) ((k ∘ σ) j)) =
      ∑ j, movingOrderedWait_hardWeight (c.hbar/c.mass) (scale i) (k j) from
    Equiv.sum_comp σ fun j => movingOrderedWait_hardWeight (c.hbar/c.mass) (scale i) (k j)]

/-- Both ends of the physical collision use the original dyad exclusions
and the two new count tests on the same completed carrier. -/
def movingOrderedWait_collisionProjection (x : Realized c)
    (d : Design c M) (F : Profiles) (a start : ℝ) (i : ℕ) : Op x.H :=
  shellSetProjection x (movingOrderedWait_collisionRegion d F a start i)
    (movingOrderedWait_collisionRegion_measurable d F a start i)
    (movingOrderedWait_collisionRegion_perm d F a start i)

theorem movingOrderedWait_collisionProjection_projection (x : Realized c)
    (d : Design c M) (F : Profiles) (a start : ℝ) (i : ℕ) :
    IsStarProjection (movingOrderedWait_collisionProjection x d F a start i) := by
  have h := shellSetProjection_projection x _ (movingOrderedWait_collisionRegion_measurable d F a start i)
    (movingOrderedWait_collisionRegion_perm d F a start i)
  exact ⟨h.2,h.1⟩

theorem movingOrderedWait_collisionProjection_norm (x : Realized c)
    (d : Design c M) (F : Profiles) (a start : ℝ) (i : ℕ) :
    ‖movingOrderedWait_collisionProjection x d F a start i‖ ≤ 1 :=
  (movingOrderedWait_collisionProjection_projection x d F a start i).norm_le

theorem movingOrderedWait_collisionProjection_wave (x : Realized c)
    (d : Design c M) (F : Profiles) (a start : ℝ) (i n : ℕ) (v : x.H.E) :
    x.F.wave n (movingOrderedWait_collisionProjection x d F a start i v) =ᵐ[volume]
      fun k => if k ∈ movingOrderedWait_collisionRegion d F a start i n
        then x.F.wave n v k else 0 :=
  shellSetProjection_wave x _ _ _ n v

/-- Every bounded free spectral weight commutes with the collision
projection, at each occupation before taking any limit. -/
theorem movingOrderedWait_collisionProjection_commutes (x : Realized c)
    (d : Design c M) (F : Profiles) (a start : ℝ) (i : ℕ) {f : ℝ → ℂ}
    (hf : IsBoundedBorel f) :
    Commute (movingOrderedWait_collisionProjection x d F a start i) (x.F.energy.bounded f) := by
  let R := movingOrderedWait_collisionProjection x d F a start i
  let U := x.F.energy.bounded f
  apply ContinuousLinearMap.ext
  intro v
  change R (U v) = U (R v)
  apply wave_extensionality x.F
  intro n
  filter_upwards [movingOrderedWait_collisionProjection_wave x d F a start i n (U v),
    movingOrderedWait_collisionProjection_wave x d F a start i n v,
    fock_energy_bounded_wave x.F hf n (R v), fock_energy_bounded_wave x.F hf n v]
      with k hRU hR hUR hU
  rw [hRU,hUR,hR,hU]
  split <;> simp

/-- The true collision restriction is supported in the physical energy
projection with the Planck mass conversion at both ends. -/
theorem movingOrderedWait_collisionProjection_energy_support (x : Realized c)
    (d : Design c M) (F : Profiles) (a start : ℝ) (i : ℕ) :
    let R := movingOrderedWait_collisionProjection x d F a start i
    let P := trialSoftEnergyProjection x a i
    P*R = R ∧ R*P = R := by
  intro R P
  let B := trialShell (c.mass*a) i
  have hB : MeasurableSet B := measurableSet_Icc
  have hP : P = x.F.energy.bounded (ind B) := (boundedInd _ hB).symm
  have hComm : Commute R P := hP ▸
    movingOrderedWait_collisionProjection_commutes x d F a start i (indBB hB)
  have hLeft : P*R = R := by
    apply ContinuousLinearMap.ext
    intro v
    change P (R v) = R v
    rw [hP]
    apply wave_extensionality x.F
    intro n
    filter_upwards [fock_energy_bounded_wave x.F (indBB hB) n (R v),
      movingOrderedWait_collisionProjection_wave x d F a start i n v] with k he hR
    rw [he,hR]
    split_ifs with hk
    · have hE : (freeTotal c.hbar k).1 ∈ B := trialSoftRegion_energy hk.1
      simp [ind,hE]
    · simp
  exact ⟨hLeft,hComm.eq.trans hLeft⟩

/-- Both window exclusions survive the hard-list restriction. Thus once
the stage is active the two projections leave its collision row unchanged. -/
theorem movingOrderedWait_collisionProjection_active_support (x : Realized c)
    (d : Design c M) {a : ℝ} {m : ℕ} (A : Canonical.CellRegion.Data x d.windows a m)
    {i : ℕ} (hi : m ≤ i) :
    let R := movingOrderedWait_collisionProjection x d A.profiles a A.carrierStart i
    A.active*R = R ∧ R*A.active = R := by
  intro R
  have hLeft : A.active*R = R := by
    apply ContinuousLinearMap.ext
    intro v
    change A.active (R v) = R v
    apply wave_extensionality x.F
    intro n
    filter_upwards [A.wave n (R v),
      movingOrderedWait_collisionProjection_wave x d A.profiles a A.carrierStart i n v]
        with k hA hR
    rw [hA,hR]
    by_cases hk : k ∈ movingOrderedWait_collisionRegion d A.profiles a A.carrierStart i n
    · have ha : k ∈ activeSet c d.windows A.profiles a A.carrierStart m n := ⟨i,hi,hk.1⟩
      simp only [ite_eq_left ha,ite_eq_left hk]
    · simp only [ite_eq_right hk,ite_self]
  have hR : IsSelfAdjoint R :=
    (movingOrderedWait_collisionProjection_projection x d A.profiles a A.carrierStart i).2
  exact ⟨hLeft,by
    simpa only [star_mul,A.projection.1.star_eq,hR.star_eq] using congrArg star hLeft⟩

end QG.Scalar.Fields
