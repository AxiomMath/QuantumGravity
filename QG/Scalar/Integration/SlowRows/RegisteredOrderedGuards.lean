import QG.Scalar.Fields.Transfers.MovingOrderedWaitStrongGuard
import QG.Scalar.Fields.Transfers.MovingOrderedWaitSoftDecay
import QG.Scalar.Fields.Transfers.MovingOrderedWaitBudget
import QG.Scalar.Measurements.NullFaces.Operators.FaceMomentumCount

/-! The physical gates on the original registered ordered trial carrier. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration

open ScalarModel Recognition Boson Spectral Fields Scattering
open Canonical Canonical.CellRegion Canonical.RadialDelay
open QG.Scalar.Laboratory (faceFockSectors)
open private Sectors.energy_bounded_wave from QG.Boson.JointFlight

variable {H : Hilbert} {h : ℝ} {c : Constants} {x : Realized c} {M : UpperMesh} {d : Design c M}
  {a : ℝ} {onset : ℕ}

/-- The reconstructed sector chart and the realized Fock spectrum have
the same bounded energy action on the same Hilbert space. -/
theorem orderedShell_sectorEnergy_bounded (F : Fock H h) {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    ((faceFockSectors F).fock h).energy.bounded f = F.energy.bounded f := by
  apply ContinuousLinearMap.ext
  intro v
  apply wave_extensionality F
  intro n
  filter_upwards [Sectors.energy_bounded_wave (faceFockSectors F) (h := h) hf n v,
    fock_energy_bounded_wave F hf n v] with k hChart hFock
  exact hChart.trans hFock.symm

/-- Install the two measured gates while preserving the supplied active
rows, the mass gate, the three branch factors and the ordinary window. -/
def orderedGuardedShell (R : CellRegion.Data x d.windows a onset)
    (zeta : ℝ → ℝ) (hzeta : Measurable zeta) (A : MovingOrderedWaitShell x.H) (i : ℕ) :
    MovingOrderedWaitShell x.H :=
  { A with
    strongGuard := movingOrderedWait_strongGuard (faceFockSectors x.F) d R.profiles a
      R.carrierStart i zeta hzeta
    hardProjection := movingOrderedWait_collisionProjection x d R.profiles a R.carrierStart i }

/-- Both installed guards commute with every bounded Borel function
of the actual free energy. -/
theorem orderedGuardedShell_commutes (R : CellRegion.Data x d.windows a onset)
    {zeta : ℝ → ℝ} (hzeta : Measurable zeta) (A : MovingOrderedWaitShell x.H) (i : ℕ)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    let S := orderedGuardedShell R zeta hzeta A i
    Commute S.strongGuard (x.F.energy.bounded f) ∧ Commute S.hardProjection (x.F.energy.bounded f) := by
  intro S
  constructor
  · rw [← orderedShell_sectorEnergy_bounded x.F hf]
    exact movingOrderedWait_strongGuard_commutes (faceFockSectors x.F) d R.profiles a
      R.carrierStart i zeta hzeta hf
  · exact movingOrderedWait_collisionProjection_commutes x d R.profiles a R.carrierStart i hf

theorem orderedGuardedShell_free_commutes (R : CellRegion.Data x d.windows a onset)
    {zeta : ℝ → ℝ} (hzeta : Measurable zeta) (A : MovingOrderedWaitShell x.H) (i : ℕ) (t : ℝ) :
    let S := orderedGuardedShell R zeta hzeta A i
    Commute S.strongGuard (x.F.free t : Op x.H) ∧ Commute S.hardProjection (x.F.free t : Op x.H) :=
  orderedGuardedShell_commutes R hzeta A i (forwardBB c.hbar t)

/-- Both endpoint gates are supported in the same physical free shell. -/
theorem orderedGuardedShell_support (R : CellRegion.Data x d.windows a onset)
    {zeta : ℝ → ℝ} (hzeta : Measurable zeta) (A : MovingOrderedWaitShell x.H) (i : ℕ) :
    let S := orderedGuardedShell R zeta hzeta A i
    let P := x.F.energy.P (trialShell (c.mass * a) i)
    (P * S.strongGuard = S.strongGuard ∧ S.strongGuard * P = S.strongGuard) ∧
      (P * S.hardProjection = S.hardProjection ∧ S.hardProjection * P = S.hardProjection) := by
  intro S P
  constructor
  · dsimp only [S, orderedGuardedShell]
    have hB : MeasurableSet (trialShell (c.mass * a) i) := measurableSet_Icc
    have hP : ((faceFockSectors x.F).fock c.hbar).energy.P (trialShell (c.mass * a) i) = P := by
      change _ = x.F.energy.P (trialShell (c.mass * a) i)
      rw [← boundedInd _ hB, ← boundedInd _ hB, orderedShell_sectorEnergy_bounded x.F (indBB hB)]
    simpa only [hP] using movingOrderedWait_strongGuard_energy_support
      (faceFockSectors x.F) d R.profiles a R.carrierStart i zeta hzeta
  · exact movingOrderedWait_collisionProjection_energy_support x d R.profiles a R.carrierStart i

theorem orderedGuardedShell_hard_active (R : CellRegion.Data x d.windows a onset)
    {zeta : ℝ → ℝ} (hzeta : Measurable zeta) (A : MovingOrderedWaitShell x.H) {i : ℕ}
    (hi : onset ≤ i) :
    let P := (orderedGuardedShell R zeta hzeta A i).hardProjection
    R.active * P = P ∧ P * R.active = P :=
  movingOrderedWait_collisionProjection_active_support x d R hi

/-- On active dyads the strong guard is supported in the same original
carrier as the collision projection. -/
theorem orderedGuardedShell_strong_active (R : CellRegion.Data x d.windows a onset)
    {zeta : ℝ → ℝ} (hzeta : Measurable zeta) (A : MovingOrderedWaitShell x.H) {i : ℕ}
    (hi : onset ≤ i) :
    let U := (orderedGuardedShell R zeta hzeta A i).strongGuard
    R.active * U = U ∧ U * R.active = U := by
  intro U
  have hLeft : R.active * U = U := by
    apply ContinuousLinearMap.ext
    intro v
    change R.active (U v) = U v
    apply wave_extensionality x.F
    intro n
    filter_upwards [R.wave n (U v), movingOrderedWait_strongGuard_wave
      (faceFockSectors x.F) d R.profiles a R.carrierStart i zeta hzeta n v] with k hR hU
    change x.F.wave n (U v) k = _ at hU
    rw [hR, hU]
    by_cases hk : dyadRegion c d.windows R.profiles a R.carrierStart i k
    · have ha : k ∈ activeSet c d.windows R.profiles a R.carrierStart onset n := ⟨i, hi, hk⟩
      rw [ite_eq_left ha]
    · simp [movingOrderedWait_strongWeight, hk]
  have hU : IsSelfAdjoint U :=
    movingOrderedWait_strongGuard_selfAdjoint (faceFockSectors x.F) d R.profiles a
      R.carrierStart i zeta hzeta
  exact ⟨hLeft, by
    simpa only [star_mul, R.projection.1.star_eq, hU.star_eq] using congrArg star hLeft⟩

/-- Active dyads are reduced by the original carrier. Pre-onset
vanishing is supplied for the actual coefficient list. -/
theorem orderedShell_coefficients_active (R : CellRegion.Data x d.windows a onset)
    {zeta : ℝ → ℝ} (hzeta : Measurable zeta) (A : ℕ → MovingOrderedWaitShell x.H)
    {C : ℕ → Op x.H}
    (hCoefficient : ∀ i, C i = (orderedGuardedShell R zeta hzeta (A i) i).interaction ((2 : ℝ)^i))
    (hBeforeOnset : ∀ i < onset, C i = 0) (i : ℕ) :
    Commute (C i) R.active := by
  by_cases hi : onset ≤ i
  · rw [hCoefficient i]
    obtain ⟨hS₁, hS₂⟩ := orderedGuardedShell_strong_active R hzeta (A i) hi
    obtain ⟨hP₁, hP₂⟩ := orderedGuardedShell_hard_active R hzeta (A i) hi
    have hLeft : R.active * (orderedGuardedShell R zeta hzeta (A i) i).interaction ((2 : ℝ)^i) =
        (orderedGuardedShell R zeta hzeta (A i) i).interaction ((2 : ℝ)^i) := by
      simp only [MovingOrderedWaitShell.interaction, mul_add, ← mul_assoc, hS₁, hP₁]
    have hRight : (orderedGuardedShell R zeta hzeta (A i) i).interaction ((2 : ℝ)^i) * R.active =
        (orderedGuardedShell R zeta hzeta (A i) i).interaction ((2 : ℝ)^i) := by
      simp only [MovingOrderedWaitShell.interaction, add_mul, mul_assoc, hS₂, hP₂]
    exact hRight.trans hLeft.symm
  · rw [hBeforeOnset i (Nat.lt_of_not_ge hi)]
    exact Commute.zero_left _

/-- Symmetry of the remaining ordered factors. The installed strong
guard and collision projection supply their own symmetry. -/
structure OrderedShellSymmetry (A : MovingOrderedWaitShell H) : Prop where
  soft : IsSelfAdjoint A.soft
  upper : IsSelfAdjoint A.upper
  intermediate : IsSelfAdjoint A.intermediate
  collision : IsSelfAdjoint A.collision
  massGate : IsSelfAdjoint A.massGate
  ordinaryWindow : IsSelfAdjoint A.ordinaryWindow
  upperGuard : IsSelfAdjoint A.upperGuard
  intermediateGuard : IsSelfAdjoint A.intermediateGuard
  intermediateAngle : IsSelfAdjoint A.intermediateAngle

/-- The ordered word has both physical shell supports because the two
outermost gates already have them. The same coefficient identity
controls the sum, both caps and the generator consumer. -/
theorem orderedShell_trialBounds (R : CellRegion.Data x d.windows a onset)
    {zeta : ℝ → ℝ} (hzeta : Measurable zeta) (A : ℕ → MovingOrderedWaitShell x.H)
    {C : ℕ → Op x.H} {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hCoefficient : ∀ i, C i = (orderedGuardedShell R zeta hzeta (A i) i).interaction ((2 : ℝ)^i))
    (hSymm : ∀ i, OrderedShellSymmetry (A i))
    (hRate : ∀ i, ‖(orderedGuardedShell R zeta hzeta (A i) i).interaction ((2 : ℝ)^i)‖ ≤
      ζ * (c.mass * a) * (2 : ℝ)^i / 6) :
    TrialShellBounds x.F.energy C (c.mass * a) ζ := by
  refine ⟨mul_pos (Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)) R.a_pos, hζ, ?_, fun i => (hCoefficient i).symm ▸ hRate i, ?_⟩
  · intro i
    rw [hCoefficient i]
    obtain ⟨⟨hS₁, hS₂⟩, ⟨hP₁, hP₂⟩⟩ := orderedGuardedShell_support R hzeta (A i) i
    dsimp only at hS₁ hS₂ hP₁ hP₂ ⊢
    constructor
    · simp only [MovingOrderedWaitShell.interaction, mul_add, ← mul_assoc, hS₁, hP₁]
    · simp only [MovingOrderedWaitShell.interaction, add_mul, mul_assoc, hS₂, hP₂]
  · intro i
    rw [hCoefficient i]
    let S := orderedGuardedShell R zeta hzeta (A i) i
    have hStrong := movingOrderedWait_strongGuard_selfAdjoint (faceFockSectors x.F) d
      R.profiles a R.carrierStart i zeta hzeta
    have hHard := (movingOrderedWait_collisionProjection_projection x d R.profiles a R.carrierStart i).2
    exact S.interaction_selfAdjoint _ (hSymm i).soft (hSymm i).upper (hSymm i).intermediate
      (hSymm i).collision hStrong (hSymm i).massGate (hSymm i).upperGuard
      (hSymm i).intermediateGuard (hSymm i).intermediateAngle hHard (hSymm i).ordinaryWindow

/-- Independent stage choices at the physical shell budget. The price in the dispersion
estimate is multiplied by the Planck mass, including its soft input allowance. The
hypotheses are applied estimates in the chosen ordinary branch and the active collision
bound. -/
theorem orderedShell_choose_physicalStagePrices (R : CellRegion.Data x d.windows a onset)
    {zeta : ℝ → ℝ} (hzeta : Measurable zeta) {ζ Ca Ci Cc δa δi : ℝ}
    (hζ : 0 < ζ) (hCa : 0 ≤ Ca) (hCi : 0 ≤ Ci) (hδa : 0 < δa) (hδi : 0 < δi) :
    ∃ σa ∈ Ioo (0 : ℝ) δa, ∃ σi ∈ Ioo (0 : ℝ) δi, ∃ radius ≥ (1 : ℝ),
      ∀ (i : ℕ), radius ≤ (2 : ℝ)^i → ∀ A : MovingOrderedWaitShell x.H,
        ‖A.massGate‖ ≤ 2/a → ‖A.ordinaryWindow‖ ≤ 2/a →
        ‖A.soft‖ ≤ (ζ*c.mass)*a^3/96 →
        ‖A.upperGuard*A.upper*A.upperGuard‖ ≤ 2*(2 : ℝ)^i*σa*Ca →
        ‖(A.intermediateAngle*A.intermediateGuard)*A.intermediate*
          (A.intermediateGuard*A.intermediateAngle)‖ ≤ 2*(2 : ℝ)^i*σi*Ci →
        ‖A.collision‖ ≤ Cc →
        ‖(orderedGuardedShell R zeta hzeta A i).interaction ((2 : ℝ)^i)‖ ≤
          ζ*(c.mass*a)*(2 : ℝ)^i/6 := by
  obtain ⟨σa, hσa, σi, hσi, radius, hRadius, hPrice⟩ :=
    movingOrderedWait_choose_stage_prices (H := x.H) (Cc := Cc) R.a_pos
      (mul_pos hζ (Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity))) hCa hCi hδa hδi
  refine ⟨σa, hσa, σi, hσi, radius, hRadius, ?_⟩
  intro i hi A hD hW hS hA hI hC
  have hStrong := movingOrderedWait_strongGuard_norm (faceFockSectors x.F) d R.profiles a
    R.carrierStart i zeta hzeta
  have hHard := movingOrderedWait_collisionProjection_norm x d R.profiles a R.carrierStart i
  rw [← mul_assoc ζ c.mass a]
  exact hPrice _ hi (orderedGuardedShell R zeta hzeta A i) hStrong hD hHard hW hS hA hI hC

end QG.Scalar.Integration
