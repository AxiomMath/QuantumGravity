import QG.Scalar.Integration.Operations.RegisteredBaseClock
import QG.Scalar.Geometry.CalibrationNative.NeighbouringActivation

/-! The high-clock threshold is chosen from the two continuation tails
at the installed heights. All adjacent activation intervals use one list. -/

noncomputable section
open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Integration
open ScalarModel ScalarModel.BH Canonical.ClockMargins
open QG.Scalar.Geometry.NeighbouringActivation
open private height_mono height_pos from QG.Scalar.Geometry.CalibrationNative.NeighbouringActivation

variable {J : ℝ} (a : Canonical.BH.Pair J) (s : Schedule)

private def throatReady (j n : ℕ) : Prop :=
  ∀ (i : Bool) (u : ℝ), s.h (j - 6) / 32 ≤ u →
    64 * ((n : ℝ) + 1) ≤ e₀ (referencePath a i u)

private theorem throatReady_eventually (n : ℕ) :
    ∀ᶠ j in atTop, throatReady a s j n := by
  have hHeight : Tendsto (fun j => s.h (j - 6)) atTop atTop := by
    refine (s.slow s.h (by simp)).1.comp (tendsto_atTop.mpr fun b => ?_)
    filter_upwards [eventually_ge_atTop (b + 6)] with j hj
    change b ≤ j - 6
    omega
  apply eventually_all.mpr
  intro i
  let A := (a.ref i).evolution
  obtain ⟨t, ht⟩ := eventually_atTop.mp (A.throat.eventually_ge_atTop (64 * ((n : ℝ) + 1)))
  filter_upwards [hHeight.eventually_ge_atTop (32 * (t - A.launch 8))] with j hj u hu
  exact ht (A.launch 8 + u) (by linarith only [hj, hu])

private def throatIndex (j : ℕ) := Nat.findGreatest (throatReady a s j) j

/-- One common monotone, subpower trigger level for the two actual
launches. The six-dyad enlargement covers the two adjacent lists. -/
def registeredThroatThreshold (j : ℕ) : ℝ := (throatIndex a s j : ℝ) + 1

theorem registeredThroatThreshold_monotone : Monotone (registeredThroatThreshold a s) := by
  intro j k hjk
  have hm : throatIndex a s j ≤ throatIndex a s k := by
    apply Nat.findGreatest_mono _ hjk
    intro n h i u hu
    exact h i u ((div_le_div_of_nonneg_right
      (height_mono s (Nat.sub_le_sub_right hjk 6)) (by norm_num : (0 : ℝ) ≤ 32)).trans hu)
  exact add_le_add_left (Nat.cast_le.mpr hm) _

theorem registeredThroatThreshold_slow :
    Tendsto (registeredThroatThreshold a s) atTop atTop ∧
      subpower atTop r (registeredThroatThreshold a s) 0 ∧
      ∀ j, 0 < registeredThroatThreshold a s j := by
  have hp (j : ℕ) : 0 < registeredThroatThreshold a s j := by
    unfold registeredThroatThreshold
    positivity
  refine ⟨tendsto_atTop.mpr fun b => ?_, fun ε hε => ?_, hp⟩
  · obtain ⟨n, hn⟩ := exists_nat_ge b
    filter_upwards [eventually_ge_atTop n, throatReady_eventually a s n] with j hj h
    have hle : n ≤ throatIndex a s j := Nat.le_findGreatest hj h
    exact (hn.trans (Nat.cast_le.mpr hle)).trans (le_add_of_nonneg_right zero_le_one)
  · filter_upwards [registeredClockGrowth_slow.2.1 ε hε] with j hj
    rw [abs_of_pos (hp j)]
    apply le_trans _ ((le_abs_self _).trans hj)
    have hm : throatIndex a s j ≤ j := Nat.findGreatest_le _
    unfold registeredThroatThreshold registeredClockGrowth
    linarith only [Nat.cast_le (α := ℝ) |>.mpr hm]

/-- Set the trigger after the height is known. Band, clock depth, speed,
gate table and the calibration tests are all taken from the same schedule. -/
def withThroatThreshold : Schedule where
  __ := s
  Λ := registeredThroatThreshold a s
  slow := by
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact s.slow s.h (by simp)
    · exact registeredThroatThreshold_slow a s
    · exact s.slow s.band (by simp)
    · exact s.slow _ (by simp)

/-- Every reported date above the common lower edge has the same strict
reserve for both reference paths. -/
theorem registeredThroatThreshold_margin :
    ∀ᶠ j in atTop, ∀ i u, s.h (j - 6) / 32 ≤ u →
      64 * registeredThroatThreshold a s j ≤ e₀ (referencePath a i u) := by
  filter_upwards [throatReady_eventually a s 0] with j hj
  exact Nat.findGreatest_spec (P := throatReady a s j) (Nat.zero_le j) hj

private theorem adjacent_end_lower {R : ℝ} {j m : ℕ}
    (hj : neighbouring 1 R j) (hm : neighbouring 1 R m) :
    s.h (m - 6) / 32 * R ≤ Canonical.BH.endpoint s j := by
  have hlo := (neighbouring_radius hj).1
  have hhi := (neighbouring_radius hm).2
  norm_num [r] at hlo hhi
  have hmj : m ≤ j + 6 := by
    apply (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
    rw [pow_add]
    linarith only [hlo, hhi]
  have hh := height_mono s (show m - 6 ≤ j by omega)
  have hprod := mul_le_mul hlo hh (height_pos s _).le
    (show (0 : ℝ) ≤ 2 ^ j by positivity)
  unfold Canonical.BH.endpoint r
  linarith only [hprod]

/-- Both endpoint orderings and the late part of each active block lie
above the date used to pick the common threshold on any meeting block. -/
theorem adjacent_plateau_lower {R : ℝ} (hR : 0 < R) {j k m : ℕ}
    (hj : neighbouring 1 R j) (hk : neighbouring 1 R k) (hm : neighbouring 1 R m)
    {t : ℝ} (ht : t ∈ plateauTimes s j k) :
    s.h (m - 6) / 32 ≤ t / R := by
  apply (le_div_iff₀ hR).mpr
  have h₁ := adjacent_end_lower s hj hm
  have h₂ := adjacent_end_lower s hk hm
  exact ht.elim (fun h => (le_min h₁ h₂).trans h.1) (fun h => h₁.trans h.1)

end QG.Scalar.Integration
