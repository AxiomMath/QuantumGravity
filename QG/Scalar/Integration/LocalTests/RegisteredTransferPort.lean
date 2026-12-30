import QG.Scalar.Integration.LocalTests.RegisteredNearbyPattern
import QG.Scalar.Integration.LocalTests.RegisteredBandTests

/-! Energy support and active-count control of the labelled nearby port. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical FourierTransform

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel ScalarModel.BH Boson Scattering Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open RegisteredSplitting.ColourSeries (nearBand nearBand_measurable)
open Fields (freeTotal_div_mass)

open private toShell toShell_preserving from QG.Canonical.RadialDelay
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem nearBand_count_le (c : Constants) (j : ℕ) {p q : ℕ}
    (k : Shell (p + q)) (hPattern : k ∈ trialActivePattern (nearBand c j)
      (trialAnnularPattern p q)) (hCap : (freeTotal c.hbar k).1 ≤ 64 * (c.mass * r j)) :
    p ≤ ⌈64 * r j ^ 4⌉₊ := by
  have hFreq : (∑ i : Fin (p + q), frequency c (k i)) ≤ 64 * r j := by
    have h := (div_le_iff₀ (mass_pos c)).mpr (calc
      (freeTotal c.hbar k).1 ≤ 64 * (c.mass * r j) := hCap
      _ = (64 * r j) * c.mass := by ring)
    rw [freeTotal_div_mass] at h
    exact h
  have hBand (i : Fin (p + q)) (hi : i ∈ trialAnnularPattern p q) :
      (r j ^ 3)⁻¹ ≤ frequency c (k i) := by
    change trialActiveLegs (nearBand c j) k = trialAnnularPattern p q at hPattern
    rw [← hPattern] at hi
    have hMem : k i ∈ nearBand c j := (Finset.mem_filter.mp hi).2
    exact hMem.1
  have hp : (p : ℝ) / r j ^ 3 ≤ 64 * r j := calc
    _ = ∑ _i ∈ trialAnnularPattern p q, (r j ^ 3)⁻¹ := by
      rw [Finset.sum_const, card_trialAnnularPattern, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ ∑ i ∈ trialAnnularPattern p q, frequency c (k i) := Finset.sum_le_sum hBand
    _ ≤ ∑ i : Fin (p + q), frequency c (k i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (k i))
    _ ≤ _ := hFreq
  have hr : 0 < r j ^ 3 := by unfold r; positivity
  have hp' : (p : ℝ) ≤ 64 * r j ^ 4 := by
    exact ((div_le_iff₀ hr).mp hp).trans_eq (by ring)
  exact Nat.cast_le.mp (hp'.trans (Nat.le_ceil _))

/-- The binomially normalized port preserves free-energy support under the
two spectral cuts. Only the number of active annular legs is bounded. -/
theorem nearPort_support (c : Constants) (j : ℕ) :
    let X := base c
    let E := X.F.energy
    let Q := E.P (Icc 0 (64 * (c.mass * r j)))
    ∃ m : ℕ, ∀ (p q : ℕ) (s : Spins (p + q)) {t : Set ℝ}, MeasurableSet t →
      ∀ v : completedHilbert.E, ∀ᵐ z ∂volume,
        (𝓕 (nearbyPort X (nearBand_measurable c j) p q s (Q (E.P t v))) :
          Lp ℂ 2 (volume : Measure (Position (p + q)))) z ≠ 0 →
        (freeTotal c.hbar (toShell z)).1 ∈ t ∧ p ≤ m := by
  let X := base c
  let E := X.F.energy
  let cap : Set ℝ := Icc 0 (64 * (c.mass * r j))
  let Q := E.P cap
  refine ⟨⌈64 * r j ^ 4⌉₊, ?_⟩
  intro p q s t ht v
  let u := Q (E.P t v)
  have hu : u = X.F.energy.P (cap ∩ t) v :=
    (DFunLike.congr_fun (E.inter cap t measurableSet_Icc ht) v).symm
  have hWave : ∀ᵐ k ∂volume, X.F.wave (p + q) u k =
      if (freeTotal c.hbar k).1 ∈ cap ∩ t then X.F.wave (p + q) v k else 0 := by
    rw [hu]
    refine (energy_wave X (E := cap ∩ t) (measurableSet_Icc.inter ht) (p + q) v).mono fun k hk => ?_
    by_cases h : (freeTotal c.hbar k).1 ∈ cap ∩ t <;> simpa only [h, ite_true, ite_false] using hk
  filter_upwards [nearbyPort_ae X (nearBand_measurable c j) p q s u,
    (toShell_preserving (p + q)).quasiMeasurePreserving.ae hWave] with z hz hw
  intro hNonzero
  have hPattern : toShell z ∈ trialActivePattern (nearBand c j) (trialAnnularPattern p q) := by
    by_contra hNot
    apply hNonzero
    rw [hz, indicator_of_notMem hNot, mul_zero]
  have hCuts : (freeTotal c.hbar (toShell z)).1 ∈ cap ∩ t := by
    by_contra hNot
    apply hNonzero
    change X.F.wave (p + q) u (toShell z) = _ at hw
    rw [hz, indicator_of_mem hPattern, hw, ite_eq_right hNot, Pi.zero_apply, mul_zero]
  exact ⟨hCuts.2, nearBand_count_le c j (toShell z) hPattern hCuts.1.2⟩

end QG.Scalar.Integration.RegisteredNearby
