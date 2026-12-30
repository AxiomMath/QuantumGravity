import QG.Scalar.Scattering.AnnularFrames.CellAnnularDyadic

/-! Smooth, disjoint, normalized annuli with arbitrarily prescribed outer bounds. -/

noncomputable section
open MeasureTheory
open scoped Classical ENNReal Topology
namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical.CellFrame

private def density (u : Space3) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (1 + ‖u‖ ^ 2))⁻¹

private theorem velocityMeasure_le_volume : velocityMeasure ≤ volume := by
  change volume.withDensity density ≤ volume
  refine (withDensity_mono (μ := (volume : Measure Space3)) (g := 1) ?_).trans_eq
    (withDensity_one)
  refine Filter.Eventually.of_forall fun u => ?_
  change ENNReal.ofReal (Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ ≤ 1
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have hs : 1 ≤ Real.sqrt (1 + ‖u‖ ^ 2) := by
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + ‖u‖ ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  exact inv_le_one_of_one_le₀ hs

private theorem volume_ac_velocityMeasure : (volume : Measure Space3) ≪ velocityMeasure := by
  change volume ≪ volume.withDensity density
  refine withDensity_absolutelyContinuous' ?_ (Filter.Eventually.of_forall fun u => ?_)
  · unfold density
    fun_prop
  · exact ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr (Real.sqrt_pos.2 (by positivity))))

private theorem velocityMeasure_openPos : velocityMeasure.IsOpenPosMeasure :=
  ⟨fun _ hU hne h0 => hU.measure_ne_zero volume hne (volume_ac_velocityMeasure h0)⟩

private def outerRadius (ε : ℕ → ℝ) : ℕ → ℝ
  | 0 => min (ε 0) (Real.exp (-(2 : ℝ)^0)) / 2
  | i + 1 => min (min (ε (i + 1)) (Real.exp (-(2 : ℝ)^(i + 1))))
      (outerRadius ε i / 4) / 2

private theorem outerRadius_pos (ε : ℕ → ℝ) (hε : ∀ i, 0 < ε i) (i : ℕ) :
    0 < outerRadius ε i := by
  induction i with
  | zero =>
    rw [outerRadius]
    exact half_pos (lt_min (hε 0) (Real.exp_pos _))
  | succ i ih =>
    rw [outerRadius]
    exact half_pos (lt_min (lt_min (hε _) (Real.exp_pos _)) (by positivity))

private theorem outerRadius_bounds (ε : ℕ → ℝ) (hε : ∀ i, 0 < ε i) (i : ℕ) :
    outerRadius ε i < ε i ∧ outerRadius ε i < Real.exp (-(2 : ℝ)^i) := by
  cases i with
  | zero =>
    rw [outerRadius]
    exact ⟨lt_of_le_of_lt (by gcongr; exact min_le_left _ _) (half_lt_self (hε _)),
      lt_of_le_of_lt (by gcongr; exact min_le_right _ _) (half_lt_self (Real.exp_pos _))⟩
  | succ i =>
    rw [outerRadius]
    exact ⟨lt_of_le_of_lt (by gcongr; exact (min_le_left _ _).trans (min_le_left _ _))
        (half_lt_self (hε _)),
      lt_of_le_of_lt (by gcongr; exact (min_le_left _ _).trans (min_le_right _ _))
        (half_lt_self (Real.exp_pos _))⟩

private theorem outerRadius_succ (ε : ℕ → ℝ) (hε : ∀ i, 0 < ε i) (i : ℕ) :
    outerRadius ε (i + 1) < outerRadius ε i / 2 := by
  rw [outerRadius]
  have h := min_le_right (min (ε (i + 1)) (Real.exp (-(2 : ℝ)^(i + 1))))
    (outerRadius ε i / 4)
  linarith [outerRadius_pos ε hε i]

private theorem annuli_disjoint (ε : ℕ → ℝ) (hε : ∀ i, 0 < ε i) :
    Pairwise fun i j => Disjoint
      (Set.Ioo (outerRadius ε i / 2) (outerRadius ε i))
      (Set.Ioo (outerRadius ε j / 2) (outerRadius ε j)) := by
  have hmono : Antitone (outerRadius ε) := antitone_nat_of_succ_le fun i =>
    (outerRadius_succ ε hε i).le.trans (by linarith [outerRadius_pos ε hε i])
  have hleft (i j : ℕ) (hij : i < j) :
      Disjoint (Set.Ioo (outerRadius ε i / 2) (outerRadius ε i))
        (Set.Ioo (outerRadius ε j / 2) (outerRadius ε j)) := by
    refine Set.disjoint_left.mpr fun _ hu hv => ?_
    exact (not_lt_of_ge ((hmono (Nat.succ_le_of_lt hij)).trans
      (outerRadius_succ ε hε i).le)) (hu.1.trans hv.2)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hleft _ _ h
  · exact (hleft _ _ h).symm

private def bump (a b : ℝ) (u : Space3) : ℝ :=
  Real.smoothTransition (‖u‖ ^ 2 - a ^ 2) *
    Real.smoothTransition (b ^ 2 - ‖u‖ ^ 2)

private theorem bump_smooth (a b : ℝ) (d : ℕ) : ContDiff ℝ d (bump a b) := by
  have hn : ContDiff ℝ d (fun u : Space3 => ‖u‖ ^ 2) := contDiff_norm_sq ℝ
  exact (Real.smoothTransition.contDiff.comp (hn.sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub hn))

private theorem bump_mem {a b : ℝ} (ha : 0 < a) (hab : a < b) {u : Space3}
    (hu : bump a b u ≠ 0) : ‖u‖ ∈ Set.Ioo a b := by
  obtain ⟨hl, hr⟩ := mul_ne_zero_iff.mp hu
  have hp (z : ℝ) (hz : Real.smoothTransition z ≠ 0) : 0 < z :=
    lt_of_not_ge fun h => hz (Real.smoothTransition.zero_of_nonpos h)
  exact ⟨lt_of_not_ge fun h => (not_lt_of_ge (pow_le_pow_left₀ (norm_nonneg _) h 2))
      (sub_pos.mp (hp _ hl)), lt_of_not_ge fun h =>
        (not_lt_of_ge (pow_le_pow_left₀ (ha.trans hab).le h 2)) (sub_pos.mp (hp _ hr))⟩

private theorem bump_compact {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    HasCompactSupport (bump a b) := by
  refine (isCompact_closedBall (0 : Space3) b).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ Metric.isClosed_closedBall)
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (bump_mem ha hab hu).2.le

private theorem bump_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ u, 0 < bump a b u := by
  let r := (a + b) / 2
  have har : a < r := by dsimp [r]; linarith
  have hrb : r < b := by dsimp [r]; linarith
  let u : Space3 := r • axis 0
  have hnu : ‖u‖ = r := by
    simp [u, norm_smul, Real.norm_of_nonneg (ha.trans har).le, axis, PiLp.norm_single]
  refine ⟨u, ?_⟩
  rw [bump, hnu]
  exact mul_pos
    (Real.smoothTransition.pos_of_pos (sub_pos.mpr (pow_lt_pow_left₀ har ha.le (by decide))))
    (Real.smoothTransition.pos_of_pos
      (sub_pos.mpr (pow_lt_pow_left₀ hrb (ha.trans har).le (by decide))))

private def normalized (a b : ℝ) (u : Space3) : ℝ :=
  (Real.sqrt (∫ q, bump a b q ^ 2 ∂velocityMeasure))⁻¹ * bump a b u

private theorem normalized_smooth (a b : ℝ) (d : ℕ) : ContDiff ℝ d (normalized a b) :=
  contDiff_const.mul (bump_smooth a b d)

private theorem normalized_compact {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    HasCompactSupport (normalized a b) :=
  (bump_compact ha hab).mul_left

private theorem normalized_unit {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫ u, normalized a b u ^ 2 ∂velocityMeasure) = 1 := by
  let g := bump a b
  let N := ∫ u, g u ^ 2 ∂velocityMeasure
  let := velocityMeasure_openPos
  have hg := (bump_smooth a b 0).continuous.pow 2
  have hC : HasCompactSupport (fun u => g u ^ 2) := by
    simp only [pow_two]
    change HasCompactSupport (bump a b * bump a b)
    exact (bump_compact ha hab).mul_right
  obtain ⟨u, hu⟩ := bump_pos ha hab
  have hN : 0 < N := integral_pos_of_integrable_nonneg_nonzero hg
    ((hg.integrable_of_hasCompactSupport hC).mono_measure velocityMeasure_le_volume)
    (fun _ => sq_nonneg _) (pow_ne_zero _ (ne_of_gt hu))
  change (∫ u, ((Real.sqrt N)⁻¹ * g u)^2 ∂velocityMeasure) = 1
  simp only [mul_pow, integral_const_mul]
  change (Real.sqrt N)⁻¹ ^ 2 * N = 1
  rw [inv_pow, Real.sq_sqrt hN.le, inv_mul_cancel₀ hN.ne']

/-- A literal annular profile with any positive initial layer and arbitrarily small
prescribed upper radii. The real radial functions are normalized in the velocity
measure and smooth in all velocity coordinates. -/
def profile (first : ℕ) (hfirst : 0 < first) (ε : ℕ → ℝ) (hε : ∀ i, 0 < ε i) :
    AnnularProfile where
  χ := chi
  smooth := chi_smooth
  dyadicSupport := chi_support
  firstLayer := first
  firstLayer_pos := hfirst
  squares := dyadic_squares first
  lower i := outerRadius ε i / 2
  upper := outerRadius ε
  annular i := ⟨half_pos (outerRadius_pos ε hε i), half_lt_self (outerRadius_pos ε hε i),
    (outerRadius_bounds ε hε i).2⟩
  disjoint := annuli_disjoint ε hε
  wave i := normalized (outerRadius ε i / 2) (outerRadius ε i)
  regular i := by
    have hi := outerRadius_pos ε hε i
    exact (((normalized_smooth _ _ 0).continuous).memLp_of_hasCompactSupport
      (normalized_compact (half_pos hi) (half_lt_self hi))).mono_measure velocityMeasure_le_volume
  unit i := by
    have hi := outerRadius_pos ε hε i
    exact normalized_unit (half_pos hi) (half_lt_self hi)
  radial _ _ _ h := by simp only [normalized, bump, h]
  support i _ hu := by
    have hi := outerRadius_pos ε hε i
    exact bump_mem (half_pos hi) (half_lt_self hi) (mul_ne_zero_iff.mp hu).2

theorem profile_radius_lt (first : ℕ) (hfirst : 0 < first) (ε : ℕ → ℝ)
    (hε : ∀ i, 0 < ε i) (i : ℕ) : (profile first hfirst ε hε).upper i < ε i :=
  (outerRadius_bounds ε hε i).1

theorem profile_wave_smooth (first : ℕ) (hfirst : 0 < first) (ε : ℕ → ℝ)
    (hε : ∀ i, 0 < ε i) (i d : ℕ) : ContDiff ℝ d ((profile first hfirst ε hε).wave i) :=
  normalized_smooth _ _ d

end QG.Scalar.Scattering.AnnularFrame
