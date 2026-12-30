import QG.Scalar.Integration.Placement.RegisteredClockBand
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterRegistration

/-! The two physical energy windows used on the right of the outer conversion rows. -/

noncomputable section

open Filter Set
open scoped ContDiff

namespace QG.Scalar.Integration.RegisteredConversionWindow

open ScalarModel ScalarModel.BH Fields Recognition Scattering
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false

/-- The existing schedule window evaluated at energy in mass units. -/
def narrow (c : Constants) (s : Schedule) (j : ℕ) (e : ℝ) : ℂ :=
  (s.χ j (e / c.mass) : ℂ)

/-- A fixed smooth plateau evaluated at energy in dyadic mass units. -/
def wide (c : Constants) (j : ℕ) (e : ℝ) : ℂ :=
  let t := e / (c.mass * r j)
  (Real.smoothTransition (12 * (t - 1 / 4)) * Real.smoothTransition (4 - t) : ℝ)

theorem narrow_borel (c : Constants) (s : Schedule) (j : ℕ) : IsBoundedBorel (narrow c s j) := by
  obtain ⟨hMeas, C, hC⟩ := clockWindow_borel s j
  exact ⟨hMeas.comp (measurable_id.div_const c.mass), C, fun e => hC (e / c.mass)⟩

theorem wide_smooth (c : Constants) (j : ℕ) : ContDiff ℝ ∞ (wide c j) := by
  have ht : ContDiff ℝ ∞ (fun e : ℝ => e / (c.mass * r j)) :=
    contDiff_id.div_const _
  exact Complex.ofRealCLM.contDiff.comp
    ((Real.smoothTransition.contDiff.comp (contDiff_const.mul (ht.sub contDiff_const))).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub ht)))

theorem wide_borel (c : Constants) (j : ℕ) : IsBoundedBorel (wide c j) := by
  refine ⟨(wide_smooth c j).continuous.measurable, 1, fun e => ?_⟩
  rw [wide, Complex.norm_real, Real.norm_of_nonneg
    (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))]
  apply (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _)).trans
  rw [one_mul]
  exact Real.smoothTransition.le_one _

theorem wide_plateau {c : Constants} {j : ℕ} {e : ℝ}
    (h : e / (c.mass * r j) ∈ Icc (1 / 3 : ℝ) 3) : wide c j e = 1 := by
  have h₁ : 1 ≤ 12 * (e / (c.mass * r j) - 1 / 4) := by linarith only [h.1]
  have h₂ : 1 ≤ 4 - e / (c.mass * r j) := by linarith only [h.2]
  simp only [wide, Real.smoothTransition.one_of_one_le h₁, Real.smoothTransition.one_of_one_le h₂,
    one_mul, Complex.ofReal_one]

theorem wide_zero_outside {c : Constants} {j : ℕ} {e : ℝ}
    (h : e / (c.mass * r j) ∉ Ioo (1 / 4 : ℝ) 4) : wide c j e = 0 := by
  rcases not_and_or.mp h with hLower | hUpper
  · have h₁ : 12 * (e / (c.mass * r j) - 1 / 4) ≤ 0 := by
      linarith only [le_of_not_gt hLower]
    simp only [wide, Real.smoothTransition.zero_of_nonpos h₁, zero_mul, Complex.ofReal_zero]
  · have h₂ : 4 - e / (c.mass * r j) ≤ 0 := sub_nonpos.mpr (le_of_not_gt hUpper)
    simp only [wide, Real.smoothTransition.zero_of_nonpos h₂, mul_zero, Complex.ofReal_zero]

/-- The wide window's lower edge is a lower floor for both windows. -/
theorem floor_of_le {c : Constants} {j : ℕ} {a : ℝ}
    (ha : a ≤ c.mass * r j / 4) (s : Schedule) :
    ∀ e < a, narrow c s j e = 0 ∧ wide c j e = 0 := by
  intro e he
  have hr : 0 < r j := by unfold r; positivity
  have hScale := mul_pos (mass_pos c) hr
  have hLow : e < c.mass * r j / 4 := he.trans_le ha
  have hNarrow : e / c.mass < r j / 2 :=
    (div_lt_iff₀ (mass_pos c)).2 (by linarith only [hLow, hScale, mul_comm c.mass (r j / 2)])
  have hZero : s.χ j (e / c.mass) = 0 := by
    by_contra h
    exact hNarrow.not_ge ((s.support j).2.1 (subset_tsupport _ (Function.mem_support.mpr h))).1
  have hWide : e / (c.mass * r j) < 1 / 4 :=
    (div_lt_iff₀ hScale).2 (by simpa only [div_eq_mul_inv, one_mul, mul_comm] using hLow)
  exact ⟨by simp [narrow, hZero], wide_zero_outside (fun h => hWide.not_gt h.1)⟩

/-- One tail works at the specified energy floor, uniformly in the schedule. -/
theorem eventually_floor (c : Constants) (a : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ s : Schedule, ∀ e < a, narrow c s j e = 0 ∧ wide c j e = 0 := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hr.eventually_ge_atTop (4 * a / c.mass)] with j hj
  have h := (div_le_iff₀ (mass_pos c)).1 hj
  exact floor_of_le (by linarith only [h, mul_comm (r j) c.mass])

/-- The exact floor premise for the subtracted rows in the closed-kernel registration. -/
theorem rowsFloor (c : Constants) (s : Schedule) (subtracted : ℕ → Finset ℕ) {a : ℝ}
    (hStart : ∀ n j, j ∈ subtracted n → a ≤ c.mass * r j / 4) :
    ∀ n j, j ∈ subtracted n → ∀ u < a, narrow c s j u = 0 ∧ wide c j u = 0 :=
  fun n j hj => floor_of_le (hStart n j hj) s

/-- Both original orientations of the symmetrized conversion vanish on the
actual energy column, on one tail for any prescribed strict floor above it. -/
theorem eventually_conversionKernel {c : Constants} (x : Realized c) {d a : ℝ} (hda : d < a) :
    ∀ᶠ j : ℕ in atTop, ∀ (s : Schedule) (T : Op x.H) (v : x.H.E), boundedEnergy x d v →
      let E := x.F.energy
      E.bounded (fun e => narrow c s j e * narrow c s j e) (T (E.bounded (wide c j) v)) +
        E.bounded (wide c j) (T (E.bounded (fun e => narrow c s j e * narrow c s j e) v)) = 0 := by
  filter_upwards [eventually_floor c a] with j hj s T v hv
  exact rareReturn_outer_conversion_kernel x.F.energy (narrow_borel c s j) (wide_borel c j) T
    hda (fun e he => (hj s e he).1) (fun e he => (hj s e he).2) hv

end QG.Scalar.Integration.RegisteredConversionWindow
