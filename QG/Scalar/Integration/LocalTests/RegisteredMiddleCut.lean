import QG.Scalar.Fields.Occupation.GuardDiagonals
import QG.Scalar.Integration.Splitting.RegisteredSubtractionMiddle
import QG.Scalar.Scattering.Collision.Generators.Core

/-! Projection, count and energy properties of the original middle guard. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSubtraction

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Scattering.RadialRegistration (base)
open private outerSubtractionObservable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard
open private outerVisibleCarrierObservable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier
open private reached_prefix_energy_eq reached_prefix_mass_pos
  from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem spectral_projection {H : Hilbert} (E : Spectrum H) {B : Set ℝ}
    (hB : MeasurableSet B) : IsStarProjection (E.P B) :=
  ⟨(E.inter B B hB hB).symm.trans (congrArg E.P (inter_self B)), E.symm B hB⟩

/-- The middle guard is the product of commuting physical projections. -/
theorem middle_project (c : Constants) (visible : ℕ) (stage : ℕ → ℕ) (j : ℕ) :
    Body.project (middle c visible stage j) := by
  let S := outerSubtractionObservable c visible (r j) ((stage j : ℝ)^(-3/4 : ℝ))
  let E : Spectrum completedHilbert := (base c).F.energy
  let B := band c j
  have hB : MeasurableSet B := measurableSet_Icc
  have hOne : MeasurableSet ({1} : Set ℝ) := measurableSet_singleton _
  have hComm : Commute ((S.spectral completedSectors).P {1}) (E.P B) := by
    change Commute ((S.spectral completedSectors).P {1}) ((base c).F.energy.P B)
    rw [(base c).F.totalEnergy B hB]
    exact shell_commute completedSectors S (ShellObservable.charge c.hbar) hOne (measurable_fst hB)
  have hP := (spectral_projection (S.spectral completedSectors) hOne).mul
    (spectral_projection E hB) hComm
  exact ⟨hP.isSelfAdjoint, hP.isIdempotentElem⟩

/-- The middle guard preserves every finite count cutoff. -/
theorem middle_count (c : Constants) (visible : ℕ) (stage : ℕ → ℕ) (j : ℕ)
    {n : ℕ} {v : completedHilbert.E} (hv : finiteCount (base c) n v) :
    finiteCount (base c) n (middle c visible stage j v) := by
  apply (finiteCount_iff (x := base c) n _).mpr
  intro m hm
  have hz := (finiteCount_iff (x := base c) n v).mp hv m hm
  change completedSectors.wave m v =ᵐ[volume] 0 at hz
  change completedSectors.wave m (middle c visible stage j v) =ᵐ[volume] 0
  filter_upwards [middle_wave c visible stage j m v, hz] with k hk hzero
  change completedSectors.wave m v k = (0 : Spins m → ℂ) at hzero
  change completedSectors.wave m (middle c visible stage j v) k = (0 : Spins m → ℂ)
  rw [hk, hzero, ite_self]

/-- The upper endpoint of the middle band caps the output energy. -/
theorem middle_energy (c : Constants) (visible : ℕ) (stage : ℕ → ℕ) (j : ℕ)
    (v : completedHilbert.E) :
    boundedEnergy (base c) (c.mass * (16 * r j)) (middle c visible stage j v) := by
  apply (boundedEnergy_iff (x := base c) _ _).mpr
  intro m
  filter_upwards [middle_wave c visible stage j m v] with k hk hAbove
  rw [reached_prefix_energy_eq] at hAbove
  have hOut : Body.energy c k ∉ Icc (r j / 16) (16 * r j) := fun h =>
    hAbove.not_ge (mul_le_mul_of_nonneg_left h.2 (reached_prefix_mass_pos (c := c)).le)
  exact hk.trans (ite_eq_right fun h => hOut h.2)

/-- The finite visible sum absorbs the middle projection on both sides
when the selected visible carriers cover its range. -/
theorem middle_sum (c : Constants) (visible : ℕ) (stage : ℕ → ℕ) (j : ℕ)
    (hSelection : ∀ v : completedHilbert.E,
      let w := middle c visible stage j v
      ∑ i ∈ Finset.Icc (j - 7) (j + 4), outerVisibleCarrierProjection completedSectors c visible i stage w = w) :
    let M := middle c visible stage j
    let P := ∑ i ∈ Finset.Icc (j - 7) (j + 4), outerVisibleCarrierProjection completedSectors c visible i stage
    P * M = M ∧ M * P = M := by
  intro M P
  have hLeft : P * M = M := by
    apply ContinuousLinearMap.ext
    intro v
    simpa only [mul_apply_eq_comp, P, sum_apply] using hSelection v
  have hM : IsSelfAdjoint M := (middle_project c visible stage j).1
  have hP : IsSelfAdjoint P := isSelfAdjoint_sum _ fun i _ =>
    (spectral_projection ((outerVisibleCarrierObservable c visible i stage).spectral completedSectors)
      (measurableSet_singleton 1)).isSelfAdjoint
  exact ⟨hLeft, by simpa only [star_mul, hP.star_eq, hM.star_eq] using congrArg star hLeft⟩


end QG.Scalar.Integration.RegisteredSubtraction
