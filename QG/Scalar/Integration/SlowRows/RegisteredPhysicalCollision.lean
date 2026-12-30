import QG.Scalar.Integration.SlowRows.RegisteredMixedCollisionFit
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionInstall

/-! Measured collision on the registered ordered shell with the scattering caps. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Integration

open ScalarModel Fields Scattering Canonical Canonical.CellFrame Canonical.LogMass
open Canonical.RadialDelay Canonical.RadialGroup Canonical.UpperClock

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {M : UpperMesh} {d : Design c M}
  {a : ℝ} {onset : ℕ}

local notation "dyad" i => Canonical.CellRegion.scale i

/-- Physical data for the installation at the original design's stage count. The width
guard covers both orientations of every row. -/
structure RegisteredPhysicalCollisionStage (d : Design c M) (i : ℕ) where
  softRegion : Set Space3
  measurableRegion : MeasurableSet softRegion
  softBand : softRegion ⊆ movingOrderedWait_softBand (c.hbar / c.mass) (dyad i)
  softScale : ℝ
  softScale_pos : 0 < softScale
  size : ℕ
  row : Fin size → MixedCollisionRow (d.windows.stage (dyad i))
  taper : ℝ → ℝ
  taperMeasurable : Measurable taper
  taperBound : ℝ
  taper_bound : ∀ e, |taper e| ≤ taperBound
  transferBudget : ℝ
  transfer_nonneg : 0 ≤ transferBudget
  transfer_square : transferBudget ^ 2 ≤ dyad i
  row_transfer : ∀ k, c.hbar * max ((row k).m + 2 : ℕ) ((row k).n + 2 : ℕ) * (row k).radius +
    8 * |c.hbar| * (row k).l ≤ transferBudget

namespace RegisteredPhysicalCollisionStage

variable {i : ℕ} (Q : RegisteredPhysicalCollisionStage d i)
  (R : CellRegion.Data x d.windows a onset)

/-- The physical collision with the registered hard projection and the same real energy
taper on both sides. -/
def collision : Op x.H :=
  movingOrderedWait_physicalPairedCollision x d R.profiles a R.carrierStart i
    Q.measurableRegion Q.softBand Q.softScale_pos R.a_pos.le Finset.univ Q.row Q.taper

variable {zeta : ℝ → ℝ} (hzeta : Measurable zeta)

/-- Install the physical slots while keeping the original guarded
ordinary rows and mass gate. -/
def installed (A : MovingOrderedWaitShell x.H) : MovingOrderedWaitShell x.H :=
  movingOrderedWait_installPhysicalCollision x d R.profiles a R.carrierStart i
    Q.measurableRegion Q.softBand Q.softScale_pos R.a_pos.le Finset.univ Q.row Q.taper
    (orderedGuardedShell R zeta hzeta A i)

theorem installed_interaction (A : MovingOrderedWaitShell x.H) :
    (Q.installed R hzeta A).interaction (dyad i) =
      mixedCollisionOrdinaryPart (orderedGuardedShell R zeta hzeta A i) (dyad i) + Q.collision R :=
  movingOrderedWait_installPhysicalCollision_interaction x d R.profiles a R.carrierStart i
    Q.measurableRegion Q.softBand Q.softScale_pos R.a_pos.le Finset.univ Q.row Q.taper
    (orderedGuardedShell R zeta hzeta A i)

theorem collision_laws (ϑ : Cutoff) :
    IsSelfAdjoint (Q.collision R) ∧
      TrialTransferUp x.F.energy (Q.collision R) (Real.sqrt (dyad i)) ∧
      ∀ v, Tendsto (fun t => Q.collision R (x.F.free t v)) (cocompact ℝ) (𝓝 0) := by
  have h := movingOrderedWait_physicalPairedCollision_shell x Q.measurableRegion d R.profiles a
    R.carrierStart i Q.softBand Q.softScale_pos R.a_pos.le Finset.univ Q.row ϑ
    Q.taperMeasurable Q.taper_bound Q.transfer_nonneg Q.transfer_square (fun k _ => Q.row_transfer k)
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.2⟩

end RegisteredPhysicalCollisionStage

variable (R : CellRegion.Data x d.windows a onset) {zeta : ℝ → ℝ} (hzeta : Measurable zeta)
  (A : ℕ → MovingOrderedWaitShell x.H) {C : ℕ → Op x.H}

/-- The scattering cap agrees with the full selected shell, at every power whose
intermediate energies fit inside the original cap. -/
theorem physicalCollision_boundaryShell_cap_pow (i : ℕ) (Q : RegisteredPhysicalCollisionStage d i) (ϑ : Cutoff)
    (hCoefficient : C i = (Q.installed R hzeta (A i)).interaction (dyad i))
    (hOrdinary : TrialTransferUp x.F.energy (mixedCollisionOrdinaryPart
      (orderedGuardedShell R zeta hzeta (A i) i) (dyad i)) (Real.sqrt (dyad i)))
    (b ℓ : ℝ) (n : ℕ) (hCap : ℓ + (n : ℝ) * Real.sqrt (dyad i) ≤ 32 * b) :
    coarseBoundaryShell x C b i ^ n * x.F.energy.P (Iic ℓ) =
      (C i) ^ n * x.F.energy.P (Iic ℓ) := by
  unfold coarseBoundaryShell
  rw [hCoefficient]
  exact movingOrderedWait_installPhysicalCollision_cap_pow x d R.profiles a R.carrierStart i
    Q.measurableRegion Q.softBand Q.softScale_pos R.a_pos.le Finset.univ Q.row Q.taper
    (orderedGuardedShell R zeta hzeta (A i) i) ϑ Q.taperMeasurable Q.taper_bound Q.transfer_nonneg
    Q.transfer_square (fun k _ => Q.row_transfer k) hOrdinary ℓ (32 * b) n hCap

variable {ζ : ℝ} (D : TrialShellBounds x.F.energy C (c.mass * a) ζ)

/-- The common upper width controls all words in the original finite scattering
compression, including products across distinct physical shells. -/
theorem physicalCollision_boundaryCompression_cap_pow (b ℓ : ℝ) (n : ℕ) (ϑ : Cutoff)
    {w : ℝ} (hw : 0 ≤ w) (hCap : ℓ + (n : ℝ) * w ≤ 32 * b)
    (stages : ∀ i ∈ coarseBoundaryShells D b, RegisteredPhysicalCollisionStage d i)
    (hCoefficient : ∀ i hi, C i = ((stages i hi).installed R hzeta (A i)).interaction (dyad i))
    (hWidth : ∀ i ∈ coarseBoundaryShells D b, Real.sqrt (dyad i) ≤ w)
    (hOrdinary : ∀ i ∈ coarseBoundaryShells D b, TrialTransferUp x.F.energy
      (mixedCollisionOrdinaryPart (orderedGuardedShell R zeta hzeta (A i) i) (dyad i)) w) :
    D.compression (32 * b) ^ n * x.F.energy.P (Iic ℓ) =
      (∑ i ∈ coarseBoundaryShells D b, C i) ^ n * x.F.energy.P (Iic ℓ) := by
  have hSum : TrialTransferUp x.F.energy (∑ i ∈ coarseBoundaryShells D b, C i) w := by
    intro cut
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hCoefficient i hi, (stages i hi).installed_interaction R hzeta (A i)]
    exact ((hOrdinary i hi).add (((stages i hi).collision_laws R ϑ).2.1.mono (hWidth i hi))) cut
  have hCompression :
      x.F.energy.P (Iic (32 * b)) * (∑ i ∈ coarseBoundaryShells D b, C i) *
        x.F.energy.P (Iic (32 * b)) = D.compression (32 * b) := by
    simp only [TrialShellBounds.compression, coarseBoundaryShells, Finset.mul_sum, Finset.sum_mul]
  rw [← hCompression]
  exact hSum.compressed_pow hw ℓ (32 * b) n hCap

/-- Supply the two signed boundary limits on the selected physical interaction. The spatial
test concerns that exact capped coefficient. -/
theorem physicalCollision_boundaryTests (b : ℝ) (ϑ : Cutoff)
    (stages : ∀ i ∈ coarseBoundaryShells D b, RegisteredPhysicalCollisionStage d i)
    (hCoefficient : ∀ i hi, C i = ((stages i hi).installed R hzeta (A i)).interaction (dyad i))
    (hOrdinary : ∀ i ∈ coarseBoundaryShells D b, OrderedShellOrdinaryDispersion x (A i))
    (hSpatial : ∀ i ∈ coarseBoundaryShells D b,
      Commute (coarseBoundaryShell x C b i) (coarseSpatialCut x b)) :
    ShellBoundaryTests D b := by
  refine ⟨hSpatial, fun i hi out v => ?_⟩
  let P := x.F.energy.P (Iic (32 * b))
  have h : decaysOnFree x (C i) := by
    rw [hCoefficient i hi, (stages i hi).installed_interaction R hzeta (A i)]
    intro side u
    have hend : (times side : Filter ℝ) ≤ cocompact ℝ := by
      cases side
      · exact atBot_le_cocompact
      · exact atTop_le_cocompact
    have hOrd := orderedShell_guardedOrdinary_decays R hzeta (A i) i (hOrdinary i hi) side u
    have hCollision := ((stages i hi).collision_laws R ϑ).2.2 u
    simpa only [mixedCollisionOrdinaryPart, Canonical.CellRegion.scale, add_apply, add_zero, times] using
      hOrd.add (hCollision.mono_left hend)
  have hCap := (P.continuous.tendsto 0).comp (h out (P v))
  rw [map_zero] at hCap
  refine hCap.congr fun t => ?_
  change P (C i (x.F.free t (P v))) = P (C i (P (x.F.free t v)))
  rw [show P (x.F.free t v) = x.F.free t (P v) from
    delayFreeCommutation_of_energyProjection x measurableSet_Iic t v]

end QG.Scalar.Integration
