import QG.Scalar.Integration.LocalTests.RegisteredBandTests
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayGuard
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCount

/-! Near-band occupation on a soft Newton column and both rows tested against it. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_wave)
open Scattering.RadialRegistration (base)
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- Every nonzero wave has an allowed number of legs in the physical near band. -/
def NewtonHitSupport (c : Constants) (j : ℕ) (v : completedHilbert.E) : Prop :=
  ∀ n, ∀ᵐ u ∂volume, completedSectors.wave n v u ≠ 0 →
    16 ≤ (trialActiveLegs (nearBand c j) u).card ∧
      (trialActiveLegs (nearBand c j) u).card ≤ ⌊(r j)^5⌋₊

private theorem hit_shell_count (c : Constants) (j : ℕ) {A : ℝ}
    (hLarge : 512 ≤ r j) (hA : A ≤ r j) {n : ℕ} (u : Shell n)
    (hn : (n : ℝ) ≤ A * (r j)^2) (he : r j / 16 ≤ Body.energy c u)
    (hSoft : ∀ i, frequency c (u i) ≤ (Real.sqrt (r j))⁻¹) :
    16 ≤ (trialActiveLegs (nearBand c j) u).card ∧
      (trialActiveLegs (nearBand c j) u).card ≤ ⌊(r j)^5⌋₊ := by
  classical
  let I := trialActiveLegs (nearBand c j) u
  have hr : 0 < r j := radialDyad_pos j
  have hOne : 1 ≤ r j := by linarith only [hLarge]
  have hSmall : (Real.sqrt (r j))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hOne)
  have hTotal : (n : ℝ) ≤ (r j)^3 := hn.trans
    ((mul_le_mul_of_nonneg_right hA (sq_nonneg (r j))).trans_eq (by ring))
  have hLoss : (n : ℝ) * ((r j)^3)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one (pow_pos hr 3)).mpr hTotal
  have hLeg (i : Fin n) : frequency c (u i) ≤
      (if u i ∈ nearBand c j then (1:ℝ) else 0) + ((r j)^3)⁻¹ := by
    by_cases hi : u i ∈ nearBand c j
    · rw [ite_eq_left hi]
      exact ((hSoft i).trans hSmall).trans (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right hi, zero_add]
      exact le_of_not_ge fun h => hi ⟨h, hSoft i⟩
  have hEnergy : Body.energy c u ≤ (I.card : ℝ) + 1 := by
    unfold Body.energy
    calc
      _ ≤ ∑ i : Fin n, ((if u i ∈ nearBand c j then (1:ℝ) else 0) + ((r j)^3)⁻¹) :=
        Finset.sum_le_sum fun i _ => hLeg i
      _ = (I.card : ℝ) + (n:ℝ) * ((r j)^3)⁻¹ := by
        simp only [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, I, trialActiveLegs]
      _ ≤ _ := add_le_add le_rfl hLoss
  have hCard : I.card ≤ n := by unfold I trialActiveLegs; exact Finset.card_filter_le _ _ |>.trans_eq (by simp)
  constructor
  · exact_mod_cast (show (16 : ℝ) ≤ (I.card : ℝ) by linarith only [hEnergy, he, hLarge])
  · exact hCard.trans (Nat.le_floor (hTotal.trans (pow_le_pow_right₀ hOne (by decide))))

private theorem hit_support_of_middle (c : Constants) (visible : ℕ) (stage : ℕ → ℕ)
    {B : ℝ} (hB : 0 < B) :
    ∀ᶠ d : ℝ in atTop, ∀ j : ℕ, d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d →
      ∀ {N : ℕ} {v : completedHilbert.E}, (N:ℝ) ≤ B*d^2 → finiteCount (base c) N v →
        middle c visible stage j v = v →
        (∀ n, ∀ᵐ u ∂volume, completedSectors.wave n v u ≠ 0 →
          ∀ i, frequency c (u i) ≤ (Real.sqrt (8*d/c.mass))⁻¹) → NewtonHitSupport c j v := by
  have hm : 0 < c.mass := reached_prefix_mass_pos
  let A := B * (8*c.mass)^2
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (8 * (c.mass * 512)),
    eventually_ge_atTop (8 * (c.mass * A))] with d hd hLarge hCap
  intro j hj N v hN hv hMiddle hSoft n
  have hr : 512 ≤ r j := (mul_le_mul_iff_right₀ hm).mp (by linarith only [hLarge, hj.1])
  have hA : A ≤ r j := (mul_le_mul_iff_right₀ hm).mp (by linarith only [hCap, hj.1])
  have hFreq : (Real.sqrt (8*d/c.mass))⁻¹ ≤ (Real.sqrt (r j))⁻¹ := by
    apply inv_anti₀ (Real.sqrt_pos.2 (radialDyad_pos j))
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hm).mpr (by simpa only [mul_comm] using hj.2))
  by_cases hn : n ≤ N
  · have hCount : (n:ℝ) ≤ A * (r j)^2 := calc
      _ ≤ (N:ℝ) := by exact_mod_cast hn
      _ ≤ B*d^2 := hN
      _ ≤ B*((8*c.mass)*r j)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans hd) (by linarith only [hj.1]) 2) hB.le
      _ = _ := by simp only [A, mul_pow, mul_assoc]
    have hWave := middle_wave c visible stage j n v
    rw [hMiddle] at hWave
    filter_upwards [hWave, hSoft n] with u hWave hu
    intro hNonzero
    have he : outerSubtractionEligible c visible (r j) ((stage j:ℝ)^(-3/4:ℝ)) u ∧
        Body.energy c u ∈ Icc (r j / 16) (16*r j) := by
      by_contra h
      exact hNonzero (hWave.trans (ite_eq_right h))
    exact hit_shell_count c j hr hA u hCount he.2.1 (fun i => (hu hNonzero i).trans hFreq)
  · filter_upwards [(finiteCount_iff (x := base c) N v).mp hv n (Nat.lt_of_not_ge hn)]
      with u hu hNonzero
    exact (hNonzero hu).elim

/-- A soft column on the quadratic count and the band-ten energy window has
between sixteen and the prescribed number of near-band legs at every comparable dyad. -/
theorem newton_hit_support (c : Constants) (visible : ℕ) {stage : ℕ → ℕ}
    (growth : Tendsto stage atTop atTop) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ d : ℝ in atTop, ∀ j : ℕ, d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d →
      ∀ {N : ℕ} {v : completedHilbert.E}, (N:ℝ) ≤ B*d^2 → finiteCount (base c) N v →
        (base c).F.energy.P (newtonColourBand d 10) v = v →
        (∀ n, ∀ᵐ u ∂volume, completedSectors.wave n v u ≠ 0 →
          ∀ i, frequency c (u i) ≤ (Real.sqrt (8*d/c.mass))⁻¹) → NewtonHitSupport c j v := by
  filter_upwards [newton_ray_guard c visible growth hB, hit_support_of_middle c visible stage hB]
    with d hGuard hSupport
  intro j hj N v hN hv hBand hSoft
  exact hSupport j hj hN hv (hGuard j hj hN hv hBand hSoft).2 hSoft

/-- A sum supported in the same number range stays in that range. -/
theorem newton_hit_support_sum {c : Constants} {j : ℕ} (I : Finset ℕ)
    (v : ℕ → completedHilbert.E) (h : ∀ i ∈ I, NewtonHitSupport c j (v i)) :
    NewtonHitSupport c j (∑ i ∈ I, v i) := by
  intro n
  have hAll := (ae_ball_iff I.countable_toSet).mpr fun i hi => h i hi n
  filter_upwards [Fields.wave_sum completedSectors I v n, hAll] with u hWave hu hNonzero
  by_contra hFail
  apply hNonzero
  rw [hWave, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => Classical.byContradiction fun hne => hFail (hu i hi hne)

end QG.Scalar.Laboratory
