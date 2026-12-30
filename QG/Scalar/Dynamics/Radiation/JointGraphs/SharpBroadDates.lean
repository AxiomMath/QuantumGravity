import QG.Scalar.Dynamics.Einstein.Fluctuations.JointColumns
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadCompression
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCutTailEnergy
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform dates and smooth incident columns for projected evolution. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open private softFlight_high_tail from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

/-- If a property eventually holds along every choice of dates in the
segment, it eventually holds at every date simultaneously. -/
theorem broad_dates_all {t : ℝ} {p : ℕ → ℝ → Prop}
    (h : ∀ q : ℕ → ℝ, (∀ n, q n ∈ uIcc 0 t) → ∀ᶠ n in atTop, p n (q n)) :
    ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t, p n q := by
  classical
  have hPick (n : ℕ) : ∃ q ∈ uIcc 0 t, (∃ a ∈ uIcc 0 t, ¬p n a) → ¬p n q := by
    by_cases hBad : ∃ a ∈ uIcc 0 t, ¬p n a
    · obtain ⟨a,ha,hp⟩ := hBad
      exact ⟨a,ha,fun _ => hp⟩
    · exact ⟨0,left_mem_uIcc,fun h => (hBad h).elim⟩
  choose q hq hBad using hPick
  filter_upwards [h q hq] with n hn
  intro a ha
  by_contra hp
  exact hBad n ⟨a,ha,hp⟩ hn

/-- The projected derivative bound controls the displacement between any
two dates in the signed interval. -/
theorem broad_dates_bound {H : Hilbert} {t : ℝ} {r s : ℕ → ℝ}
    (hr : ∀ n, r n ∈ uIcc 0 t) (hs : ∀ n, s n ∈ uIcc 0 t)
    {f g : ℕ → ℝ → H.E}
    (hd : ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t, HasDerivAt (f n) (g n q) q)
    (P : ℕ → Op H) {M : ℕ → ℝ}
    (hb : ∀ q : ℕ → ℝ, (∀ n, q n ∈ uIcc 0 t) → ∀ᶠ n in atTop, ‖P n (g n (q n))‖ ≤ M n) :
    ∀ᶠ n in atTop, ‖P n (f n (s n)) - P n (f n (r n))‖ ≤ |t| * M n := by
  have hAll := broad_dates_all (t := t) (p := fun n q => ‖P n (g n q)‖ ≤ M n) hb
  filter_upwards [hd,hAll] with n hD hB
  have hDeriv (q : ℝ) (hq : q ∈ uIcc 0 t) :
      HasDerivWithinAt (fun a => P n (f n a)) (P n (g n q)) (uIcc 0 t) q :=
    (((P n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt q (hD q hq)).hasDerivWithinAt
  have hMean := (convex_uIcc (𝕜 := ℝ) 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    hDeriv hB (hr n) (hs n)
  have hSpan : ‖s n - r n‖ ≤ |t| := by
    simpa only [Real.dist_eq, Real.norm_eq_abs, zero_sub, abs_neg] using
      Real.dist_le_of_mem_uIcc (hs n) (hr n)
  have hM : 0 ≤ M n := (norm_nonneg _).trans (hB 0 left_mem_uIcc)
  exact hMean.trans ((mul_le_mul_of_nonneg_left hSpan hM).trans_eq (mul_comm _ _))

/-- The energy cap at `⌈L⌉₊` preserves all the existing graph bounds and
approximates a joint column at every inverse power of `L`. -/
theorem broad_column_core {H : Hilbert} {J : Spectrum H} (hJ : J.nonnegative)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {v : ℕ → H.E}
    (hv : Einstein.JointColumn J L v) :
    ∃ w : ℕ → movingEnergyCore J, Einstein.JointColumn J L (fun n => (w n).1) ∧
      ∀ p > (0:ℝ), ∀ᶠ n in atTop, ‖v n - (w n).1‖ ≤ L n^(-p) := by
  let cap (n : ℕ) := ⌈L n⌉₊
  let w (n : ℕ) := broadCutCore hJ (cap n) (v n)
  have hw (n : ℕ) : (w n).1 = J.P (Iic (cap n:ℝ)) (v n) := rfl
  refine ⟨w,?_,?_⟩
  · intro m p hp
    obtain ⟨C,hC,hBound⟩ := hv m p hp
    refine ⟨C,hC,?_⟩
    filter_upwards [hBound] with n hn
    obtain ⟨z,hz,hnorm⟩ := hn
    rw [hw]
    exact ⟨J.P (Iic (cap n:ℝ)) z,projectionGraph measurableSet_Iic (powerMeas m) hz,
      ((fromSpectral J).contract measurableSet_Iic z).trans hnorm⟩
  · intro p hp
    obtain ⟨m,hm⟩ := exists_nat_gt (p+2)
    obtain ⟨C,_,hBound⟩ := hv m 1 zero_lt_one
    filter_upwards [hBound,hL.eventually_ge_atTop (max 1 C)] with n hn hLarge
    obtain ⟨z,hz,hNorm⟩ := hn
    have hL₁ := (le_max_left 1 C).trans hLarge
    have hL₀ := zero_lt_one.trans_le hL₁
    have hCeil : L n ≤ 1 + (cap n:ℝ) :=
      (Nat.le_ceil (L n)).trans (le_add_of_nonneg_left zero_le_one)
    have hTailPrice := Real.rpow_le_rpow_of_nonpos hL₀ hCeil (neg_nonpos.mpr (Nat.cast_nonneg m))
    have hVector : ‖z‖ ≤ L n ^ (2:ℝ) := by
      calc
        _ ≤ C * L n ^ (1:ℝ) := hNorm
        _ ≤ L n * L n := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_right ((le_max_right 1 C).trans hLarge) hL₀.le
        _ = _ := by rw [Real.rpow_two,pow_two]
    have hDiff : v n - (w n).1 = J.P (Ioi (cap n:ℝ)) (v n) := by
      rw [hw,sub_eq_iff_eq_add]
      exact (idealColourCut_energy_split J (cap n) (v n)).symm.trans (add_comm _ _)
    rw [hDiff]
    calc
      _ ≤ (1 + (cap n:ℝ))^(-(m:ℝ)) * ‖z‖ :=
        softFlight_high_tail J (Nat.cast_nonneg m) (Nat.cast_nonneg _) hz
      _ ≤ L n^(-(m:ℝ)) * L n^(2:ℝ) :=
        mul_le_mul hTailPrice hVector (norm_nonneg _) (Real.rpow_nonneg hL₀.le _)
      _ = L n^(-(m:ℝ)+2) := (Real.rpow_add hL₀ _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL₁ (by linarith only [hm])

end QG.Scalar.Dynamics.Radiation
