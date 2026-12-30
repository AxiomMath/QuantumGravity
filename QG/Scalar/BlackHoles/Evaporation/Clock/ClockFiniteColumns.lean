import QG.Scalar.BlackHoles.Evaporation.Clock.ClockEntangledMean
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockPathLevels

/-! Form the seven complete clock tests from one finite physical
contact list and one coherent reference on each test. -/

noncomputable section

open MeasureTheory
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Evaporation.ClockFiniteColumns

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (terminalMeasure)
open QG.Scalar.Microscopic StrictMixerPath
open ClockEntangledMean (GridWord gridContact)

variable {s : IdleLaw.Setting} {d : Mesh s} (D : Allocation d) (F : Barrier)
  {J : Finset ℕ} {start : J}
  {ι : ClockTest → J → Type*} [∀ j t, Fintype (ι j t)]
  {E : ClockTest → J → Type*} [∀ j t, NormedAddCommGroup (E j t)]
  [∀ j t, InnerProductSpace ℂ (E j t)]

abbrev BodyDim (d : Mesh s) {J : Finset ℕ} (t : J) := dimension d t.val

abbrev BodyClock (d : Mesh s) {J : Finset ℕ} (E : J → Type*) :=
  PiLp 2 (fun t : J => PiLp 2 (fun _ : Fin (BodyDim d t) => E t))

variable (path : ∀ j t, ι j t → StrictMixerPath GridWord start t)

variable (e : ∀ j t, ι j t → Fin (BodyDim d start) → E j t)

/-- Sum the history columns inside each retained physical charge sector. -/
def column (j : ClockTest) (U : MixerTuple (BodyDim d (J := J))) : BodyClock d (E j) :=
  WithLp.toLp 2 fun t => ∑ i, ClockEntangledMean.column (gridContact D F) (path j t) (e j t) i U

theorem column_continuous (j : ClockTest) : Continuous (column D F path e j) := by
  unfold column
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun t => continuous_finsetSum _ fun i _ =>
    ClockEntangledMean.column_continuous (gridContact D F) (path j t) (e j t) i

theorem column_sub (f : ∀ j t, ι j t → Fin (BodyDim d start) → E j t)
    (j : ClockTest) (U : MixerTuple (BodyDim d (J := J))) :
    column D F path e j U - column D F path f j U =
      column D F path (fun j t i a => e j t i a - f j t i a) j U := by
  apply PiLp.ext
  intro t
  simp only [column, PiLp.sub_apply, PiLp.toLp_apply]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply PiLp.ext
  intro k
  simp only [ClockEntangledMean.column, PiLp.sub_apply, PiLp.toLp_apply, smul_sub,
    Finset.sum_sub_distrib]

/-- The coherent norm has the sum of numerical path weights on the
original finite contact grid, with each incident component paid once. -/
theorem integral_norm_sq (hp : ∀ j t, Function.Injective (path j t)) (j : ClockTest) :
    (∫ U, ‖column D F path e j U‖ ^ 2 ∂mixerTupleHaar (BodyDim d (J := J))) =
      ∑ t, ∑ i, (numericalWeight (gridContact D F) (path j t i)).re *
        ∑ a, ‖e j t i a‖ ^ 2 := by
  have hnorm (U : MixerTuple (BodyDim d (J := J))) : ‖column D F path e j U‖ ^ 2 =
      ∑ t, ‖∑ i, ClockEntangledMean.column (gridContact D F) (path j t) (e j t) i U‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rfl
  simp_rw [hnorm]
  rw [integral_finsetSum _]
  · exact Finset.sum_congr rfl fun t _ => ClockEntangledMean.integral_gridContact_loss D F
      (path j t) (hp j t) (e j t)
  · intro t _
    exact ((continuous_finsetSum _ fun i _ =>
      ClockEntangledMean.column_continuous (gridContact D F) (path j t) (e j t) i).norm.pow
      2).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The physical scalar test at each retained final charge. The body is
traced out while the tested operator keeps the spectator data on the
original input. -/
def expectation (j : ClockTest) (B : ∀ t, E j t →L[ℂ] E j t)
    (U : MixerTuple (BodyDim d (J := J))) : ℂ :=
  ∑ t, ⟪∑ i, ClockEntangledMean.column (gridContact D F) (path j t) (e j t) i U,
    ∑ i, ClockEntangledMean.column (gridContact D F) (path j t) (fun i a => B t (e j t i a)) i U⟫_ℂ

/-- The original numerical path probabilities multiply the unchanged
spectator entries for a scalar test of the retained output. -/
theorem integral_expectation (hp : ∀ j t, Function.Injective (path j t))
    (j : ClockTest) (B : ∀ t, E j t →L[ℂ] E j t) :
    (∫ U, expectation D F path e j B U ∂mixerTupleHaar (BodyDim d (J := J))) =
      ∑ t, ∑ i, numericalWeight (gridContact D F) (path j t i) *
        ∑ a, ⟪e j t i a, B t (e j t i a)⟫_ℂ := by
  unfold expectation
  rw [integral_finsetSum _]
  · apply Finset.sum_congr rfl
    intro t _
    exact ClockEntangledMean.integral_coherent_pair (gridContact D F) (path j t)
      (hp j t) (ClockEntangledMean.gridContact_crossTrace_zero D F) _ _
  · intro t _
    exact ((continuous_finsetSum _ fun i _ =>
      ClockEntangledMean.column_continuous (gridContact D F) (path j t) (e j t) i).inner
      (continuous_finsetSum _ fun i _ =>
        ClockEntangledMean.column_continuous (gridContact D F) (path j t) (fun i a => B t (e j t i a)) i)).integrable_of_hasCompactSupport (.of_compactSpace _)

variable {μ : Measure Mat3} {fibre : ClockTest → Hilbert}
  (place : ∀ j, BodyClock d (E j) →ₗᵢ[ℂ] Lp (fibre j).E 2 (terminalMeasure μ))
  (f : ∀ j t, ι j t → Fin (BodyDim d start) → E j t)
  (omitted : ∀ j, MixerTuple (BodyDim d (J := J)) → Lp (fibre j).E 2 (terminalMeasure μ))
  (hcontinue : ∀ j, Continuous (omitted j))

/-- The sign, launch and calibration setting are fixed before evaluating
this family. The omitted components remain in the actual output space. -/
def tests : ClockTests (MixerTuple (BodyDim d (J := J))) μ fibre where
  actual j U := place j (column D F path e j U) + omitted j U
  ideal j U := place j (column D F path f j U)
  actual_measurable j :=
    (((place j).continuous.comp (column_continuous D F path e j)).add
      (hcontinue j)).stronglyMeasurable
  ideal_measurable j := ((place j).continuous.comp (column_continuous D F path f j)).stronglyMeasurable

theorem tests_loss_continuous (j : ClockTest) :
    Continuous ((tests D F path e place f omitted hcontinue).loss j) :=
  ((((place j).continuous.comp (column_continuous D F path e j)).add (hcontinue j)).sub
    ((place j).continuous.comp (column_continuous D F path f j))).norm.pow 2

theorem tests_loss_le (hp : ∀ j t, Function.Injective (path j t)) (j : ClockTest) :
    let ν := mixerTupleHaar (BodyDim d (J := J))
    (∫⁻ U, ENNReal.ofReal ((tests D F path e place f omitted hcontinue).loss j U) ∂ν) ≤
      ENNReal.ofReal (2 * (∑ t, ∑ i, (numericalWeight (gridContact D F) (path j t i)).re *
        ∑ a, ‖e j t i a - f j t i a‖ ^ 2) + 2 * (∫ U, ‖omitted j U‖ ^ 2 ∂ν)) := by
  let ν := mixerTupleHaar (BodyDim d (J := J))
  let g (U : MixerTuple (BodyDim d (J := J))) :=
    ‖column D F path (fun j t i a => e j t i a - f j t i a) j U‖
  let r (U : MixerTuple (BodyDim d (J := J))) := ‖omitted j U‖
  have hg : Integrable (fun U => g U ^ 2) ν :=
    ((column_continuous D F path _ j).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hr : Integrable (fun U => r U ^ 2) ν :=
    ((hcontinue j).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsum : Integrable (fun U => 2 * g U ^ 2 + 2 * r U ^ 2) ν :=
    (hg.const_mul _).add (hr.const_mul _)
  calc
    _ ≤ ∫⁻ U, ENNReal.ofReal (2 * g U ^ 2 + 2 * r U ^ 2) ∂ν := by
      apply lintegral_mono
      intro U
      apply ENNReal.ofReal_le_ofReal
      change ‖place j (column D F path e j U) + omitted j U -
        place j (column D F path f j U)‖ ^ 2 ≤ _
      rw [add_sub_right_comm, ← map_sub, column_sub]
      have hb : ‖place j (column D F path (fun j t i a => e j t i a - f j t i a) j U) +
          omitted j U‖ ≤ g U + r U := by
        exact (norm_add_le _ _).trans_eq (by rw [(place j).norm_map])
      exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans (by
        nlinarith only [sq_nonneg (g U - r U)])
    _ = ENNReal.ofReal (∫ U, (2 * g U ^ 2 + 2 * r U ^ 2) ∂ν) := by
      symm
      exact ofReal_integral_eq_lintegral_ofReal hsum (Filter.Eventually.of_forall fun _ => by positivity)
    _ = _ := by
      rw [integral_add (hg.const_mul _) (hr.const_mul _), integral_const_mul, integral_const_mul]
      dsimp only [g, r]
      rw [integral_norm_sq D F path _ hp j]

/-- The physical real bound for each of the seven preselection queries
supplies the clock-moment premise of the common stationary selection. -/
theorem tests_selection_bound (hp : ∀ j t, Function.Injective (path j t))
    (j : ClockTest) (δ r : ℝ) (hr : 0 < r) (C k : ℕ)
    (hbudget :
      (2 * (∑ t, ∑ i, (numericalWeight (gridContact D F) (path j t i)).re *
          ∑ a, ‖e j t i a - f j t i a‖ ^ 2) +
        2 * (∫ U, ‖omitted j U‖ ^ 2 ∂mixerTupleHaar (BodyDim d (J := J)))) *
        r ^ (C + k + 2) ≤ δ ^ 2) :
    (∫⁻ U, ENNReal.ofReal ((tests D F path e place f omitted hcontinue).loss j U)
      ∂mixerTupleHaar (BodyDim d (J := J))) ≤
      ENNReal.ofReal (δ ^ 2) * selectionAllowance (ENNReal.ofReal r) C k :=
  (tests_loss_le D F path e place f omitted hcontinue hp j).trans
    (ClockPathMean.ofReal_le_selectionAllowance hr C k hbudget)

end QG.Scalar.Evaporation.ClockFiniteColumns
