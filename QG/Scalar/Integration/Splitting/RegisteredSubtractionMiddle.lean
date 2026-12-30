import QG.Scalar.Integration.Operations.RegisteredSubtractionWindow
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterPhysicalFloor
import QG.Scalar.Scattering.RadialRegistration

/-! The middle guard of the signed subtraction is supported on the
twelve allowed visible dyads, on the original completed sectors. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredSubtraction

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Scattering.RadialRegistration (base)
open private radialDyad_strictMono from QG.Scalar.Integration.Operations.DyadicStageSelection
open private outerVisibleCarrierObservable outerVisibleCarrier_mem
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier
open private outerSubtractionObservable outerSubtraction_mem
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard
open private reached_prefix_energy_eq reached_prefix_mass_pos
  from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate

set_option autoImplicit false
set_option maxHeartbeats 750000

/-- Laboratory interval for the body energies from B/16 to 16B. -/
def band (c : Constants) (k : ℕ) : Set ℝ :=
  Icc (c.mass * (r k / 16)) (c.mass * (16 * r k))

/-- The factor immediately adjacent to the difference of generators. -/
def middle (c : Constants) (first : ℕ) (stage : ℕ → ℕ) (k : ℕ) : Op completedHilbert :=
  let E : Spectrum completedHilbert := (base c).F.energy
  outerSubtractionProjection completedSectors c first (r k) ((stage k : ℝ)^(-3/4 : ℝ)) *
    E.P (band c k)

theorem middle_wave (c : Constants) (first : ℕ) (stage : ℕ → ℕ) (k n : ℕ)
    (v : completedHilbert.E) :
    ∀ᵐ u ∂volume, completedSectors.wave n (middle c first stage k v) u =
      if outerSubtractionEligible c first (r k) ((stage k : ℝ)^(-3/4 : ℝ)) u ∧
          Body.energy c u ∈ Icc (r k / 16) (16 * r k) then
        completedSectors.wave n v u else 0 := by
  let A := outerSubtractionObservable c first (r k) ((stage k : ℝ)^(-3/4 : ℝ))
  let w := (base c).F.energy.P (band c k) v
  have hm : 0 < c.mass := reached_prefix_mass_pos
  filter_upwards [A.spectral_event completedSectors {1} (measurableSet_singleton 1) n w,
    energy_wave (base c) (show MeasurableSet (band c k) from measurableSet_Icc) n v] with u h₁ h₂
  have he : completedSectors.wave n w u =
      if (freeTotal c.hbar u).1 ∈ band c k then completedSectors.wave n v u else 0 := h₂
  refine h₁.trans ?_
  rw [he, reached_prefix_energy_eq]
  simp only [A, outerSubtraction_mem, band, mem_Icc, mul_le_mul_iff_right₀ hm]
  by_cases h : outerSubtractionEligible c first (r k) ((stage k : ℝ)^(-3/4 : ℝ)) u <;>
    simp [h]

private theorem index_le {k j : ℕ} (h : r j ≤ 16 * r k) : j ≤ k + 4 := by
  apply radialDyad_strictMono.le_iff_le.mp
  simpa only [r, pow_add, show (2 : ℝ)^4 = 16 by norm_num, mul_comm] using h

private theorem unique {c : Constants} {first i j n : ℕ} {stage : ℕ → ℕ} {u : Shell n}
    (hi : outerVisibleCarrier c first i stage u)
    (hj : outerVisibleCarrier c first j stage u) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (hi.1.2 j h hj.1.1).elim
  · exact h
  · exact (hj.1.2 i h hi.1.1).elim

/-- The selected dyad on each shell lies in the common finite list.
Thus the finite sum of physical projections acts as the identity on
the middle guard, with all spins and all spectator counts included. -/
theorem middle_visible (c : Constants) (first : ℕ) (stage : ℕ → ℕ) (k : ℕ)
    (visible : ∀ (n : ℕ) (u : Shell n),
      outerSubtractionEligible c first (r k) ((stage k : ℝ)^(-3/4 : ℝ)) u →
      Body.energy c u ≤ 16 * r k →
      ∃ j, outerVisibleCarrier c first j stage u ∧ r k / 128 ≤ r j ∧ r j ≤ 16 * r k)
    (v : completedHilbert.E) :
    let w := middle c first stage k v
    ∑ j ∈ Finset.Icc (k - 7) (k + 4),
      outerVisibleCarrierProjection completedSectors c first j stage w = w := by
  intro w
  let I := Finset.Icc (k - 7) (k + 4)
  let vj (j : ℕ) := outerVisibleCarrierProjection completedSectors c first j stage w
  apply completedSectors.ext
  intro n
  have read : ∀ᵐ u ∂volume, ∀ j,
      completedSectors.wave n (vj j) u =
        if outerVisibleCarrier c first j stage u then completedSectors.wave n w u else 0 := by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [(outerVisibleCarrierObservable c first j stage).spectral_event completedSectors
      {1} (measurableSet_singleton 1) n w] with u hu
    exact hu.trans (by rw [outerVisibleCarrier_mem])
  filter_upwards [Fields.wave_sum completedSectors I vj n, read, middle_wave c first stage k n v]
    with u hSum hRead hW
  refine hSum.trans ?_
  rw [Finset.sum_apply]
  by_cases h : completedSectors.wave n w u = 0
  · exact (Finset.sum_eq_zero fun j _ => by rw [hRead, h, ite_self]).trans h.symm
  have hu := of_not_not fun ht => h (hW.trans (ite_eq_right ht))
  obtain ⟨j, hj, hl, hr⟩ := visible n u hu.1 hu.2.2
  have hjI : j ∈ I :=
    Finset.mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr (subtraction_index_le_add hl), index_le hr⟩
  rw [Finset.sum_eq_single_of_mem j hjI]
  · exact (hRead j).trans (ite_eq_left hj)
  · intro i _ hij
    exact (hRead i).trans (ite_eq_right fun hi => hij (unique hi hj))

end QG.Scalar.Integration.RegisteredSubtraction
