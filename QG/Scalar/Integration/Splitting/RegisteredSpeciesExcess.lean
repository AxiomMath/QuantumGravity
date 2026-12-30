import QG.Scalar.Integration.Splitting.RegisteredSpeciesBlocks
import QG.Scalar.Integration.Placement.RegisteredJointNumber

/-! On a column with count exceeding the fourth power of its energy,
the exterior energy multipliers and the interior conversion gate have
disjoint support. This pays both number graphs of the installed group. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open RegisteredConversionGate RegisteredConversionWindow RegisteredConversionRow
open Scattering.RadialRegistration (base)
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private row_zero_of_rightGate from QG.Scalar.Integration.Splitting.RegisteredConversionRow

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {c : Constants} {v : completedHilbert.E}

theorem ExcessCount.energyProjection {m : ℕ} {K : ℝ} (hv : ExcessCount (base c) m K v)
    {A : Set ℝ} (hA : MeasurableSet A) :
    ExcessCount (base c) m K ((base c).F.energy.P A v) := by
  intro n
  filter_upwards [hv n, energy_wave (base c) hA n v] with k hk hp σ hσ
  apply hk σ
  intro hz
  apply hσ
  rw [hp]
  split
  · exact hz
  · rfl

private theorem low_of_excess {n : ℕ} {e : ℝ} {j : ℕ}
    (hCount : (n : ℝ) ≤ r j ^ (4 : ℕ))
    (hExcess : (4 / c.mass) ^ (4 : ℕ) * (1 + e) ^ (4 : ℕ) < n) :
    e < c.mass * r j / 4 := by
  by_contra! h
  have hm := mass_pos c
  have hr : 0 ≤ r j := by unfold r; positivity
  have hs : r j ≤ 4 / c.mass * (1 + e) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith only [h, mul_comm c.mass (r j)]
  rw [← mul_pow] at hExcess
  exact (hExcess.trans_le hCount).not_ge (pow_le_pow_left₀ hr hs _)

private theorem gate_zero_excess (hv : ExcessCount (base c) 4 ((4 / c.mass)^4) v)
    (j : ℕ) (price : ℝ) {g : ℝ → ℂ} (hg : IsBoundedBorel g)
    (low : ∀ e < c.mass * r j / 4, g e = 0) :
    gate c (r j) price ((base c).F.energy.bounded g v) = 0 := by
  apply completedSectors.ext
  intro n
  filter_upwards [gate_wave c (r j) price n ((base c).F.energy.bounded g v),
    fock_energy_bounded_wave (base c).F hg n v, hv n, wave_zero completedSectors n]
    with k hP hgk hk hzero
  change completedSectors.wave n 0 k = (0 : Spins n → ℂ) at hzero
  rw [hP, hzero]
  split
  · rename_i h
    refine hgk.trans ?_
    funext σ
    change g (freeTotal c.hbar k).1 • (base c).F.wave n v k σ = 0
    by_cases hσ : (base c).F.wave n v k σ = 0
    · rw [hσ, smul_zero]
    rw [low _ (low_of_excess h.2.1 (hk σ hσ)), zero_smul]
  · rfl

theorem RegisteredConversionRow.row_zero_of_excess (s : Schedule) (stage : ℕ → ℕ)
    (j : ℕ) (L K : Op completedHilbert)
    (hv : ExcessCount (base c) 4 ((4 / c.mass)^4) v) :
    row c s stage j L K v = 0 := by
  have h := floor_of_le (c := c) (j := j) le_rfl s
  apply row_zero_of_rightGate
  · exact gate_zero_excess hv j _ (wide_borel c j) (fun e he => (h e he).2)
  · exact gate_zero_excess hv j _ (bbMul (narrow_borel c s j) (narrow_borel c s j))
      (fun e he => by rw [(h e he).1, zero_mul])

namespace RegisteredSpeciesCompression

/-- The estimate holds for any finite truncation and any interval.
The two diagonal pieces can therefore be tested at the full cutoff. -/
theorem compression_zero_of_excess (D : PairDyads) (s : Schedule) (stage : ℕ → ℕ)
    {a : ℝ} (ha : 0 < a) (L : ℕ → Op completedHilbert)
    {A : Set ℝ} (hA : MeasurableSet A) (first stop : ℕ)
    (hv : ExcessCount (base c) 4 ((4 / c.mass)^4) v) :
    compression D c s stage ha L A first stop v = 0 := by
  rw [compression_apply, Finset.sum_eq_zero, map_zero]
  exact fun j _ => row_zero_of_excess s stage j (L j) _ (hv.energyProjection hA)

end RegisteredSpeciesCompression

end QG.Scalar.Integration
