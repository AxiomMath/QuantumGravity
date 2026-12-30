import QG.Scalar.Fields.Newton.Angular.HighConeCentre
import QG.Scalar.Fields.Newton.Angular.HighConeWindow
import QG.Scalar.Dynamics.Radiation.Counting.StationaryCone

/-! A width floor for the first edge, chosen before the mass and the
window tests of the registered installation. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.BH.RegularFlow
open Canonical.CellRegion (trialProfiles)
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The same floor works for every later choice of a positive block
parameter. At stage j pay the tolerances for the first j+1 members
of a countable sequence tending to zero. -/
theorem high_cone_width (c : Constants) :
    ∃ r > 0, ∃ w : ℕ → ℝ, Tendsto w atTop atTop ∧
      ∀ a > (0:ℝ), ∀ᶠ j : ℕ in atTop, ∀ (hj : 3 ≤ j) (A : ℝ) (hA : 1 ≤ A),
        w j ≤ A → ∀ {y : Amp} (hy : X 2 y), xNorm 2 y ≤ r →
          -((normAmp y ^ 2) ^ 2 * trialOrderedPhysicalDefect y) ≤
            trialEinsteinCenterMass
              (newtonEdgeOperators c trialProfiles j hj (q := 1) le_rfl A (zero_lt_one.trans_le hA))
              c (j ^ 4 - 2) (trialOrderedStageBeta a j) (trialStrongPoint hy) := by
  obtain ⟨ρ,hρ,hStationary⟩ := QG.Scalar.Dynamics.Radiation.stationary_cone c
  obtain ⟨r,hr,hCentre⟩ := high_cone_centre c
    ⟨ρ,hρ,fun {_ _} _ hz _ => hStationary hz⟩
  let α (m : ℕ) := 1 / ((m:ℝ)+1)
  have hα : Tendsto α atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let good (m j : ℕ) (A : ℝ) :=
    ∀ (hj : 3 ≤ j) (hA : 1 ≤ A) {y : Amp} (hy : X 2 y), xNorm 2 y ≤ r → ∀ a ≥ α m,
      -((normAmp y ^ 2) ^ 2 * trialOrderedPhysicalDefect y) ≤
        trialEinsteinCenterMass
          (newtonEdgeOperators c trialProfiles j hj (q := 1) le_rfl A (zero_lt_one.trans_le hA))
          c (j ^ 4 - 2) (trialOrderedStageBeta a j) (trialStrongPoint hy)
  have hLate (m : ℕ) : ∀ᶠ j in atTop, ∀ᶠ A in atTop, good m j A := by
    filter_upwards [eventually_ge_atTop (3:ℕ),hCentre (α m) (by unfold α; positivity)]
      with j hj hStage
    obtain ⟨ε,hε,hUse⟩ := hStage
    filter_upwards [high_cone_window c hj hr.le hε] with A hWindow
    intro _ hA y hy hSmall a ha
    exact hUse hj A hA hy hSmall a ha (hWindow hy ((amplitude_norm_of_X hy).2.trans hSmall))
  choose! cost hCost using fun m j (h : ∀ᶠ A in atTop, good m j A) => eventually_atTop.mp h
  let w (j : ℕ) := (j:ℝ) + ∑ m ∈ Finset.range (j+1), |cost m j|
  have hw : Tendsto w atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)) tendsto_natCast_atTop_atTop
  refine ⟨r,hr,w,hw,?_⟩
  intro a ha
  obtain ⟨m,hm⟩ := (hα.eventually_le_const ha).exists
  filter_upwards [eventually_ge_atTop m,hLate m] with j hmj hGood
  intro hj A hA hWide y hy hSmall
  have hCost' : cost m j ≤ w j := calc
    _ ≤ |cost m j| := le_abs_self _
    _ ≤ ∑ n ∈ Finset.range (j+1), |cost n j| :=
      Finset.single_le_sum (f := fun n => |cost n j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hmj))
    _ ≤ _ := le_add_of_nonneg_left (Nat.cast_nonneg _)
  exact hCost m j hGood A (hCost'.trans hWide) hj hA hy hSmall a hm

/-- Choose the cap before the bank and the two signed flights. -/
def highConeCap (c : Constants) : ℝ :=
  min 1 (((high_cone_width c).choose / 3)^2 / c.mass)

/-- A single width requirement for the incident and all moving tests. -/
def highConeFloor (c : Constants) (j : ℕ) : ℝ :=
  max ((high_cone_width c).choose_spec.2.choose j) ((j:ℝ)^3)

theorem high_cone_cap (c : Constants) : 0 < highConeCap c ∧ highConeCap c ≤ 1 := by
  have hr := (high_cone_width c).choose_spec.1
  have hm : 0 < c.mass := planck_pos c
  unfold highConeCap
  exact ⟨by positivity,min_le_left _ _⟩

theorem high_cone_floor (c : Constants) : Tendsto (highConeFloor c) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_max_left _ _) (high_cone_width c).choose_spec.2.choose_spec.1

/-- The same widths pay the largest dilation allowed by the
lambda plateau at any subsequently fixed block size. -/
theorem high_cone_dilation (c : Constants) (K : ℝ) :
    ∀ᶠ j : ℕ in atTop, K * (j:ℝ)^2 ≤ highConeFloor c j := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop K] with j hj
  exact (mul_le_mul_of_nonneg_right hj (sq_nonneg _)).trans
    ((show (j:ℝ) * (j:ℝ)^2 = (j:ℝ)^3 by ring).trans_le (le_max_right _ _))

theorem high_cone_size {c : Constants} {a : ℝ} (ha : a ≤ highConeCap c) :
    3 * Real.sqrt (c.mass * a) ≤ (high_cone_width c).choose := by
  have hr := (high_cone_width c).choose_spec.1
  have hm : 0 < c.mass := planck_pos c
  have hMass := (le_div_iff₀' hm).mp (le_min_iff.mp ha).2
  exact (le_div_iff₀' (by norm_num : (0:ℝ) < 3)).mp
    (Real.sqrt_le_iff.mpr ⟨by positivity,hMass⟩)

end QG.Scalar.Fields
