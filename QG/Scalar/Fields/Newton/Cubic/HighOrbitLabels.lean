import QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryLabels
import QG.Scalar.Dynamics.Radiation.Shares.BroadShareStage

/-! Bounded arc labels along cofinal sequences of stages and arbitrary dates. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Radiation
open QG.Scalar.Dynamics.Einstein (OrbitLabels orbit_entry_labels)
open QG.Canonical.RadialDelay (Windows legEnergy)
open QG.Scalar.Geometry (xNorm_eq_of_ae xNorm_nonneg)
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

/-- A bound valid eventually along every date sequence is eventually uniform in the date. -/
private theorem high_uniform_date {P : ℕ → ℝ → Prop}
    (h : ∀ s : ℕ → ℝ, ∀ᶠ n in atTop, P n (s n)) : ∀ᶠ n in atTop, ∀ s, P n s := by
  classical
  let s (n : ℕ) : ℝ := if bad : ∃ t, ¬ P n t then bad.choose else 0
  filter_upwards [h s] with n hn
  intro t
  by_contra ht
  have bad : ∃ u, ¬ P n u := ⟨t, ht⟩
  exact bad.choose_spec (by simpa only [s, dite_eq_left bad] using hn)

/-- Each stage has only finitely many visits along a cofinal sequence.
Choose a date maximizing the specified price over those visits. -/
private theorem high_cofinal_date {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (s : ℕ → ℝ) (P : ℕ → ℝ → ℝ) :
    ∃ d : ℕ → ℝ, ∀ n, P (φ n) (s n) ≤ P (φ n) (d (φ n)) := by
  classical
  have hPick (j : ℕ) : ∃ d : ℝ, ∀ n, φ n = j → P j (s n) ≤ P j d := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hφ.eventually_gt_atTop j)
    let B : Set ℕ := {n | φ n = j}
    have hFinite : B.Finite := (finite_Iio N).subset fun n hn =>
      lt_of_not_ge fun h => (ne_of_gt (hN n h)) hn
    by_cases hB : B.Nonempty
    · obtain ⟨i, _, hMax⟩ := exists_max_image B (fun n => P j (s n)) hFinite hB
      exact ⟨s i, fun n hn => hMax n hn⟩
    · exact ⟨0, fun n hn => (hB ⟨n, hn⟩).elim⟩
  choose d hd using hPick
  exact ⟨d, fun n => hd (φ n) n rfl⟩

/-- A signed entry whose strength is eventually at most one is a unit-strength entry. -/
theorem high_orbit_entry {c : Constants} {L b : ℕ → ℝ} {x : ℕ → Amp}
    (hb : ∀ᶠ n in atTop, |b n| ≤ 1) (hx : BroadEntry c L b x) :
    BroadEntry c L (fun _ => 1) x := by
  refine ⟨⟨hx.input.valid, hx.input.weighted, ?_⟩, hx.intervals⟩
  intro p
  obtain ⟨D, hD, hSize⟩ := hx.input.size p
  refine ⟨D, hD, ?_⟩
  filter_upwards [hb, hSize] with n hbn hn
  simpa only [abs_one, mul_one] using hn.trans (mul_le_mul_of_nonneg_left hbn hD)

/-- The moving stage radius eventually bounds each fixed weighted label order
uniformly over all dates. -/
theorem high_orbit_weight {c : Constants} {L b : ℕ → ℝ} {y : ℕ → ℝ → Amp}
    (hL : Tendsto L atTop atTop) (hb : ∀ᶠ n in atTop, |b n| ≤ 1)
    (hEntry : ∀ s : ℕ → ℝ, BroadEntry c L b (fun n => toAmp c (y n (s n))))
    (W : Windows) (p : ℕ) :
    ∀ᶠ n in atTop, ∀ s,
      normAmp (weightAmp (labelWeight p) (toAmp c (y n s))) ≤ broadShareStage W (L n) + 1 := by
  apply high_uniform_date
  intro d
  obtain ⟨D, _, hSize⟩ := (high_orbit_entry hb (hEntry d)).input.size p
  filter_upwards [hSize, ((broad_share_stage_top W).comp hL).eventually_ge_atTop D]
    with n hn hStage
  exact (hn.trans (by simpa only [abs_one, mul_one, Function.comp_apply] using hStage)).trans
    (le_add_of_nonneg_right zero_le_one)

/-- Entry data for every full date sequence give bounded orbit labels and
the same interval bounds on every cofinal sequence of stages and dates. -/
theorem high_orbit_labels {c : Constants} {L b : ℕ → ℝ} {y : ℕ → ℝ → Amp}
    (hL : Tendsto L atTop atTop) (hb : ∀ᶠ n in atTop, |b n| ≤ 1)
    (hEntry : ∀ s : ℕ → ℝ, BroadEntry c L b (fun n => toAmp c (y n (s n))))
    (hy : ∀ᶠ n in atTop, ∀ s, SmoothEnergy (y n s) ∧ Amplitude (toAmp c (y n s)))
    (W : Windows) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (s : ℕ → ℝ) :
    OrbitLabels c (L ∘ φ) (fun n => y (φ n) (s n)) ∧
      BroadIntervals c W (L ∘ φ) (fun n => y (φ n) (s n)) := by
  have hMoment (m : ℕ) :
      IsBoundedUnder (· ≤ ·) atTop (fun n => xNorm m (y (φ n) (s n))) := by
    obtain ⟨d, hd⟩ := high_cofinal_date hφ s (fun n t => xNorm m (y n t))
    obtain ⟨_, hOrbit, _⟩ := orbit_entry_labels W hL (high_orbit_entry hb (hEntry d))
    obtain ⟨M, _, hM⟩ := hOrbit.bounded
    refine ⟨M m, ?_⟩
    change ∀ᶠ n in atTop, xNorm m (y (φ n) (s n)) ≤ M m
    filter_upwards [hφ.eventually hM] with n hn
    have hEq := xNorm_eq_of_ae m (toEnergy_toAmp c (y (φ n) (d (φ n))))
    exact (hd n).trans (hEq.symm.trans_le (hn m))
  choose M hM using fun m => (hMoment m).bddAbove_range
  have hBound (n m : ℕ) : xNorm m (y (φ n) (s n)) ≤ M m := hM m (mem_range_self n)
  have hUniform : ∀ᶠ n in atTop, ∀ d,
      normAmp (toAmp c (y n d)) ≤ L n^(1/20000:ℝ) ∧
      ∀ lo hi : ℝ, 0 ≤ lo → lo ≤ hi → hi ≤ L n^(1/100:ℝ) → hi-lo ≤ L n^(-1/3:ℝ) →
        normAmp (((legEnergy c) ⁻¹' Icc lo hi).indicator (y n d)) ≤ 1/(1+(W.stage (L n):ℝ))^4 := by
    apply high_uniform_date
    intro d
    obtain ⟨_, hLabels, hIntervals⟩ := orbit_entry_labels W hL (high_orbit_entry hb (hEntry d))
    filter_upwards [hLabels.size, hIntervals] with n hSize hInterval
    refine ⟨(normAmp_congr (toAmp_toEnergy c (toAmp c (y n (d n))))).symm.trans_le hSize, ?_⟩
    intro lo hi hlo hle hhi hWidth
    let U := (legEnergy c) ⁻¹' Icc lo hi
    have hAe : U.indicator (toEnergy c (toAmp c (y n (d n)))) =ᵐ[volume]
        U.indicator (y n (d n)) := by
      filter_upwards [toEnergy_toAmp c (y n (d n))] with k hk
      by_cases hU : k ∈ U
      · simpa only [Set.indicator_of_mem hU] using hk
      · simp only [Set.indicator_of_notMem hU]
    exact (normAmp_congr hAe).symm.trans_le (hInterval lo hi hlo hle hhi hWidth)
  have hSelected := (hφ.eventually hUniform).mono fun n hn => hn (s n)
  refine ⟨⟨(hφ.eventually hy).mono (fun n hn => hn (s n)), ?_,
    hSelected.mono (fun _ hn => hn.1)⟩, hSelected.mono (fun _ hn => hn.2)⟩
  exact ⟨M, fun m => (xNorm_nonneg m _).trans (hBound 0 m), .of_forall hBound⟩

end QG.Scalar.Fields
