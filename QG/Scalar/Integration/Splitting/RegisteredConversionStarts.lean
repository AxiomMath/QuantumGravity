import QG.Scalar.Integration.Splitting.RegisteredConversionAngle
import QG.Scalar.Integration.Splitting.RegisteredSubtractionMiddle
import QG.Scalar.Integration.Operations.RegisteredWindowClock

/-! The outer colours and one-to-many conversion use the radial stage
j(B). The later opening uses the slower clock depth and the same
energy profiles wherever both prescriptions are active. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Boson Fields Canonical.RadialDelay
open RegisteredSubtraction RegisteredConversionWindow
open RegisteredContinuation (WindowTests)
open private radialDyad_tendsto radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option maxHeartbeats 650000

/-- Choose the visible start and splitting threshold before the first
conversion window. The common slab edge can be fixed below the visible
floor, independently of every later opening and sector count. -/
theorem registeredConversionStarts (c : Constants) (W : Windows)
    (step : ∀ R, W.stage (2 * R) ≤ W.stage R + 1) (visible j₀ : ℕ) :
    let stage := fun k => W.stage (r k)
    ∀ᶠ first : ℕ in atTop, ∀ k ≥ first,
      r visible < r k / 128 ∧ j₀ + 2 ≤ stage k ∧
      c.mass * r visible < c.mass * r k / 4 ∧
      (∀ (s : Schedule) e, e < c.mass * r visible →
        narrow c s k e = 0 ∧ wide c k e = 0) ∧
      ∀ v, let w := middle c visible stage k v
           ∑ j ∈ Finset.Icc (k - 7) (k + 4),
             outerVisibleCarrierProjection completedSectors c visible j stage w = w := by
  intro stage
  obtain ⟨k₀, h₀⟩ := eventually_atTop.mp
    (((radialDyad_tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 128)).eventually_gt_atTop
      (r visible)).and (((W.unbounded.comp radialDyad_tendsto).eventually_ge_atTop (j₀ + 2)).and
        (subtractionWindow W step)))
  filter_upwards [eventually_ge_atTop k₀] with first hfirst k hk
  obtain ⟨hB, hn, hVisible⟩ := h₀ k (hfirst.trans hk)
  have hPrice : c.mass * r visible < c.mass * r k / 4 := by
    rw [div_eq_mul_one_div, mul_assoc]
    exact mul_lt_mul_of_pos_left (by linarith only [hB, radialDyad_pos k]) (mass_pos c)
  exact ⟨hB, hn, hPrice, floor_of_le hPrice.le,
    middle_visible c visible stage k (hVisible c visible)⟩

namespace RegisteredClockStarts

variable {J : ℝ} {a : Canonical.BH.Pair J} {A : ScheduleInputs}
    {extra : StageSchedule A → ScheduleInputs}

/-- The colour and conversion windows may be fixed at floor zero.
Above the opening floor the selected clock has exactly these values. -/
theorem conversionGate (D : RegisteredClockStarts a A extra) (c : Constants)
    {N k : ℕ} (hk : N ≤ k) :
    narrow c (D.schedule N) k = narrow c (D.schedule 0) k := by
  obtain ⟨hN, _, _, _, _, hχ, _⟩ := D.timing N
  obtain ⟨h₀, _, _, _, _, hψ, _⟩ := D.timing 0
  funext e
  simp only [narrow, hχ, hψ, hN, h₀, dyadicGate, ite_eq_left hk, ite_eq_left (Nat.zero_le k)]

private theorem narrow_active {c : Constants} {s : Schedule} {e : ℝ} {j : ℕ}
    (h : narrow c s j e ≠ 0) : active (e / c.mass) j := by
  have hj : s.χ j (e / c.mass) ≠ 0 := by simpa [narrow] using h
  obtain ⟨h₁, h₂⟩ := (s.support j).2.1 (subset_tsupport _ (Function.mem_support.mpr hj))
  exact ⟨by linarith [radialDyad_pos j], by linarith [radialDyad_pos j]⟩

private theorem wide_active {c : Constants} {e : ℝ} {j : ℕ}
    (h : wide c j e ≠ 0) : active (e / c.mass) j := by
  have hw : e / (c.mass * r j) ∈ Ioo (1/4 : ℝ) 4 :=
    of_not_not fun h₀ => h (wide_zero_outside h₀)
  rw [← div_div] at hw
  have h₁ := (lt_div_iff₀ (radialDyad_pos j)).mp hw.1
  have h₂ := (div_lt_iff₀ (radialDyad_pos j)).mp hw.2
  exact ⟨by linarith, by linarith⟩

/-- For every pair of meeting narrow and wide windows the actual
radial stage pays both adjoining tests and dominates the slower
clock. The conversion windows were fixed before choosing N. -/
theorem conversionOverlap {menu : ℕ → Finset Wave} {W : Windows} {trial : ℕ}
    {E : ScheduleInputs} {cost : ℕ → ℝ}
    (D : RegisteredClockStarts a A
      (fun S => ((extra S).afterWindows W trial).withPrompt menu))
    (c : Constants) (N : ℕ) (tests : WindowTests E cost W trial) :
    ∀ᶠ e : ℝ in atTop, ∀ j, narrow c (D.schedule 0) j e ≠ 0 →
      ∀ k, wide c k e ≠ 0 →
      let n := W.stage (r k)
      N ≤ j ∧ N ≤ k ∧ narrow c (D.schedule N) j e = narrow c (D.schedule 0) j e ∧
        (D.schedule N).m j + 1 ≤ n ∧ cost n ≤ r k ∧
        E.stage n (r j) ∧ E.stage (n+1) (r j) := by
  have ht := (tendsto_id.atTop_div_const (mass_pos c) :
    Tendsto (fun e : ℝ => e / c.mass) atTop atTop)
  have hmono : StrictMono r := pow_right_strictMono₀ (by norm_num)
  filter_upwards [ht.eventually (D.window_neighbours N tests),
    ht.eventually_ge_atTop (4 * r N)] with e h hE j hj k hk
  have h₁ := narrow_active hj
  have h₂ := wide_active hk
  have hj' := hmono.le_iff_le.mp (show r N ≤ r j by linarith only [hE, h₁.1])
  have hk' := hmono.le_iff_le.mp (show r N ≤ r k by linarith only [hE, h₂.1])
  obtain ⟨_, hn, hc, hA, hB, _⟩ := h j h₁ k h₂
  exact ⟨hj', hk', congrFun (D.conversionGate c hj') e, hn, hc, hA, hB⟩

end RegisteredClockStarts
end QG.Scalar.Integration
