import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHardQuotient
import Mathlib.Topology.MetricSpace.Thickening

/-! Quantitative mass on a compact regular patch of the physical hard shape reference. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open scoped Classical ENNReal NNReal Topology

namespace QG.Scalar.Binding.PressureHardShapeMass

open MovingHardQuotient HardFibreDensity
open private Patch.mass Patch.mass_lt_top from QG.Scalar.BlackHoles.Binding.MovingFibres.HardFibreDensity
open private vacancyRestAtEnergy_measurable vacancyRestAtEnergy_hits vacancyRestRate_continuous
  vacancyRestRate_lower vacancyRestClose_smul coareaEnergy_eq coareaLength_pos
  from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea
open private radialShape orbitLength vacancyRestShape_radial radialShape_normalized from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit

private def angularShape (n : ℕ) (u : VacancyDirection n) : Shell (n + 1) :=
  radialShape (vacancyRestClose u.val)

private theorem angularShape_eq (c : Constants) (n : ℕ) (u : VacancyDirection n) :
    shape (vacancyRestAtEnergy c 1 u) = angularShape n u := by
  change shape (vacancyRestClose ((1 / vacancyRestRate c u) • u.val)) = _
  rw [vacancyRestShape_radial, vacancyRestClose_smul]
  have ht := div_pos (by norm_num : (0 : ℝ) < 1) (vacancyRestRate_pos c u)
  have he (q : Shell (n + 1)) (t : ℝ) (ht : 0 < t) :
      orbitLength (t • q) = t * orbitLength q := by
    simp only [orbitLength, Pi.smul_apply, norm_smul, Real.norm_of_nonneg ht.le, Finset.mul_sum]
  have hL : 0 < orbitLength (vacancyRestClose u.val) := by
    have hp := vacancyRestRate_pos c u
    change 0 < BH.Body.energy c (vacancyRestClose u.val) at hp
    rw [coareaEnergy_eq] at hp
    exact (mul_pos_iff_of_pos_left (coareaLength_pos c)).mp hp
  unfold angularShape radialShape
  rw [he _ _ ht]
  funext i
  rw [Pi.smul_apply, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

private theorem angular_length_ge_one {n : ℕ} (c : Constants) (u : VacancyDirection n) :
    1 ≤ orbitLength (vacancyRestClose u.val) := by
  have h := vacancyRestRate_lower c u
  rw [vacancyRestRate, coareaEnergy_eq] at h
  exact (le_mul_iff_one_le_right (coareaLength_pos c)).mp h

private theorem norm_le_length {n : ℕ} (y : Shell n) : ‖y‖ ≤ orbitLength y := by
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg (y i))).2
  intro i
  exact Finset.single_le_sum (fun j _ => norm_nonneg (y j)) (Finset.mem_univ i)

private theorem close_diff_bound {n : ℕ} (u v : Shell n) :
    ‖vacancyRestClose u - vacancyRestClose v‖ ≤ (n + 1 : ℝ) * ‖u - v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Pi.sub_apply, vacancyRestClose, Fin.snoc_last]
    rw [neg_sub_neg, ← neg_sub, norm_neg, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin n, ‖u - v‖ := Finset.sum_le_sum fun j _ => norm_le_pi_norm (u - v) j
      _ ≤ _ := by simp; nlinarith [Nat.cast_nonneg (α := ℝ) n, norm_nonneg (u - v)]
  · simp only [Pi.sub_apply, vacancyRestClose, Fin.snoc_castSucc]
    exact (norm_le_pi_norm (u - v) j).trans (le_mul_of_one_le_left (norm_nonneg _) (show 1 ≤ (n : ℝ) + 1 by exact le_add_of_nonneg_left (Nat.cast_nonneg _)))

/-- Angular shape coordinates are uniformly Lipschitz on the unit free-leg sphere. -/
theorem angularShape_lipschitz (c : Constants) (n : ℕ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ u v : VacancyDirection n,
      dist (angularShape n u) (angularShape n v) ≤ L * dist u v := by
  refine ⟨(n + 2 : ℝ) * (n + 1), one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (le_add_of_nonneg_left (Nat.cast_nonneg n)), ?_⟩
  intro u v
  let x := vacancyRestClose u.val
  let y := vacancyRestClose v.val
  let a := orbitLength x
  let b := orbitLength y
  have ha : 1 ≤ a := angular_length_ge_one c u
  have hb : 1 ≤ b := angular_length_ge_one c v
  have ha₀ := zero_lt_one.trans_le ha
  have hb₀ := zero_lt_one.trans_le hb
  have hB : ‖y‖ ≤ b := norm_le_length y
  have hL : |b - a| ≤ (n + 1 : ℝ) * ‖x - y‖ := by
    dsimp only [a, b, orbitLength]
    rw [← Finset.sum_sub_distrib, ← Real.norm_eq_abs]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin (n + 1), ‖x - y‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs]
        exact (abs_norm_sub_norm_le (y i) (x i)).trans
          (by rw [norm_sub_rev]; exact norm_le_pi_norm (x - y) i)
      _ = _ := by simp [Nat.cast_succ]
  have hEq : a⁻¹ • x - b⁻¹ • y =
      a⁻¹ • (x - y) + ((b - a) / a) • (b⁻¹ • y) := by
    have hc : ((b - a) / a) * b⁻¹ = a⁻¹ - b⁻¹ := by
      field_simp [ha₀.ne', hb₀.ne']
    rw [smul_smul, hc, sub_smul, smul_sub]
    abel
  have hInv : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
  have hYn : ‖b⁻¹ • y‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb₀.le)]
    exact (mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr hb₀.le)).trans_eq (inv_mul_cancel₀ hb₀.ne')
  change ‖a⁻¹ • x - b⁻¹ • y‖ ≤ _ * dist u.val v.val
  rw [hEq, dist_eq_norm]
  refine (norm_add_le _ _).trans ?_
  have hX : ‖a⁻¹ • (x - y)‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha₀.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) hInv
  have hXY : ‖((b - a) / a) • (b⁻¹ • y)‖ ≤ (n + 1 : ℝ) * ‖x - y‖ := by
    rw [norm_smul, norm_div, Real.norm_eq_abs (b - a), Real.norm_of_nonneg ha₀.le]
    refine (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) ha₀.le) hYn).trans ?_
    exact (div_le_self (abs_nonneg _) ha).trans hL
  calc
    _ ≤ ‖x - y‖ + (n + 1 : ℝ) * ‖x - y‖ := add_le_add hX hXY
    _ = (n + 2 : ℝ) * ‖x - y‖ := by ring
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (close_diff_bound u.val v.val) (by positivity)

private theorem angularShape_mem (c : Constants) {n : ℕ} (u : VacancyDirection n) :
    angularShape n u ∈ normalizedShapeSpace (n + 1) :=
  radialShape_normalized (vacancyRestClose_sum u.val) (zero_lt_one.trans_le (angular_length_ge_one c u))

private theorem angularShape_surj (c : Constants) {n : ℕ} {y : Shell (n + 1)}
    (hy : y ∈ normalizedShapeSpace (n + 1)) : ∃ u : VacancyDirection n, angularShape n u = y := by
  obtain ⟨u, hu⟩ := vacancyRestAtEnergy_hits c 1 hy
  refine ⟨u, ?_⟩
  rw [← angularShape_eq c, hu]
  have hrep : (fun i => (1 / c.length) • y i) = vacancyMoved c 0 (1 / c.length) y := by
    funext i
    simp only [vacancyMoved, vacancyCentre, smul_zero, zero_add]
  rw [hrep, vacancyMoved_shape c 0 (div_pos one_pos (coareaLength_pos c)) hy]

private theorem density_lower_bound (c : Constants) (n : ℕ) :
    ∃ D : ℝ≥0∞, 0 < D ∧ D < ⊤ ∧ ∀ u : VacancyDirection n, D ≤ vacancyRestDensity c 1 u := by
  let : CompactSpace (VacancyDirection n) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Shell n) 1)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (vacancyRestRate_continuous c n).continuousOn
  let B := max M 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  let P := 3 * n - 1
  let D := (B⁻¹ ^ P) / B
  have hD : 0 < D := div_pos (pow_pos (inv_pos.mpr hB) _) hB
  refine ⟨ENNReal.ofReal D, ENNReal.ofReal_pos.mpr hD, ENNReal.ofReal_lt_top, ?_⟩
  intro u
  have hu := vacancyRestRate_pos c u
  have hle : vacancyRestRate c u ≤ B :=
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM u (mem_univ u))).trans (le_max_left _ _)
  simp only [vacancyRestDensity, vacancyRadialPower_eq, one_div]
  apply ENNReal.ofReal_le_ofReal
  exact div_le_div₀ (pow_nonneg (inv_nonneg.mpr hu.le) _)
    (pow_le_pow_left₀ (inv_nonneg.mpr hB.le) (inv_anti₀ hu hle) _) hu hle

private theorem conical_lower (n : ℕ) (hDim : 0 < n) :
    ∃ A : ℝ≥0∞, 0 < A ∧ A < ⊤ ∧ ∀ (u : VacancyDirection n) {r : ℝ},
      0 < r → r ≤ 1 → A * ENNReal.ofReal r ^ (Module.finrank ℝ (Shell n)) ≤
        vacancyDirectionMeasure n (Metric.ball u r) := by
  let d := Module.finrank ℝ (Shell n)
  have hd : d ≠ 0 := by
    dsimp [d, Shell]
    rw [Module.finrank_pi_fintype]
    simp
    omega
  let μ : Measure (Shell n) := volume
  let A : ℝ≥0∞ := (d : ℝ≥0∞) * ENNReal.ofReal ((1 / 4 : ℝ) ^ d) * μ (Metric.ball 0 1)
  have hVol : 0 < μ (Metric.ball 0 1) := (Metric.isOpen_ball.measure_pos μ)
    ⟨0, Metric.mem_ball_self one_pos⟩
  refine ⟨A, ?_, ?_, ?_⟩
  · exact ENNReal.mul_pos (ENNReal.mul_pos (by exact_mod_cast hd)
      (ENNReal.ofReal_pos.mpr (by positivity)).ne').ne' hVol.ne'
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top)
      measure_ball_lt_top
  intro u r hr hr₁
  have h := Measure.toSphereBallBound_mul_measure_unitBall_le_toSphere_ball μ hr u
  have hmin : min (Real.toNNReal r) 2 = Real.toNNReal r :=
    min_eq_left (by
      exact_mod_cast (show (r.toNNReal : ℝ) ≤ 2 by
        rw [Real.coe_toNNReal _ hr.le]
        linarith))
  change (Measure.toSphereBallBound d r : ℝ≥0∞) * μ (Metric.ball 0 1) ≤ _ at h
  have hBound : Measure.toSphereBallBound d r = d * (r.toNNReal / 4) ^ d := by
    unfold Measure.toSphereBallBound
    split
    · rw [hmin]
    · rename_i hBad
      exact (hBad ⟨hd, hr⟩).elim
  rw [hBound] at h
  rw [← ENNReal.ofNNReal_toNNReal r]
  change A * ((Real.toNNReal r : ℝ≥0) : ℝ≥0∞) ^ d ≤ _
  refine le_trans ?_ h
  dsimp [A]
  rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  push_cast
  have hc : ENNReal.ofReal (1 / 4) = 4⁻¹ := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  rw [hc, div_eq_mul_inv (↑r.toNNReal : ℝ≥0∞), mul_pow]
  ac_nf

/-- In the physical normalized hard-shape reference, a ball around a point
of any fixed compact band has mass at least a fixed positive constant times
its radius raised to the free Cartesian real dimension. The estimate is
uniform over all centres in that compact set and all sufficiently small radii. -/
theorem reference_ball_lower (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    {F : Bands (m + 2)} {q : ℕ} {K : Set (Shell (m + 2))}
    (hK : IsCompact K) (hKF : K ⊆ F.sets q) :
    ∃ A : ℝ≥0∞, 0 < A ∧ A < ⊤ ∧ ∃ r₀ > (0 : ℝ),
      ∀ y ∈ K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
        A * ENNReal.ofReal r ^ (Module.finrank ℝ (Shell (m + 1))) ≤
          reference c hn (Metric.ball y r) := by
  let n := m + 1
  let d := Module.finrank ℝ (Shell n)
  obtain ⟨U, hU, hF⟩ := F.relativeOpen q
  have hKU : K ⊆ U := fun y hy => (hF.subset (hKF hy)).2
  obtain ⟨r₁, hr₁, hThick⟩ := hK.exists_thickening_subset_open hU hKU
  let r₀ := min r₁ 1
  have hr₀ : 0 < r₀ := lt_min hr₁ one_pos
  obtain ⟨L, hL, hLip⟩ := angularShape_lipschitz c n
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨D, hD, hDt, hDensity⟩ := density_lower_bound c n
  obtain ⟨A₀, hA₀, hA₀t, hCone⟩ := conical_lower n (by dsimp [n]; omega)
  let P := MovingHardGeometry.densityPatch c (n := n) hn
  have hMassPos : 0 < Patch.mass P := P.mass_pos
  have hMassFin : Patch.mass P < ⊤ := Patch.mass_lt_top P
  let M := (Patch.mass P)⁻¹ * D
  have hM : 0 < M := ENNReal.mul_pos (by simpa using hMassFin.ne) hD.ne'
  have hMt : M < ⊤ := ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hMassPos) hDt
  let A := (M * A₀) * ENNReal.ofReal L⁻¹ ^ d
  have hFct : 0 < ENNReal.ofReal L⁻¹ ^ d := pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (inv_pos.mpr hL₀)).ne')
  have hFctt : ENNReal.ofReal L⁻¹ ^ d < ⊤ := ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  refine ⟨A, ENNReal.mul_pos (ENNReal.mul_pos hM.ne' hA₀.ne').ne' hFct.ne',
    ENNReal.mul_lt_top (ENNReal.mul_lt_top hMt hA₀t) hFctt, r₀, hr₀, ?_⟩
  intro y hy r hr hrle
  have hyF : y ∈ F.sets q := hKF hy
  have hyN : y ∈ normalizedShapeSpace (m + 2) := (F.subset q hyF).1
  obtain ⟨u, hu⟩ := angularShape_surj c hyN
  let S := normalizedShapeSpace (m + 2) ∩ Metric.ball y r
  have hS : MeasurableSet S :=
    (normalizedShapeSpace_closed _).measurableSet.inter Metric.isOpen_ball.measurableSet
  have hSub : S ⊆ F.sets q := by
    intro z hz
    rw [hF]
    exact ⟨hz.1, hThick (Metric.mem_thickening_iff.mpr ⟨y, hy, hz.2.trans_le
      (hrle.trans (min_le_left _ _))⟩)⟩
  let s := r / L
  have hs : 0 < s := div_pos hr hL₀
  have hs₁ : s ≤ 1 := (div_le_self hr.le hL).trans (hrle.trans (min_le_right _ _))
  let E := vacancyRestAtEnergy c 1 ⁻¹' (shape ⁻¹' S)
  have hE : MeasurableSet E := hS.preimage ((vacancyShape_measurable _).comp
    (vacancyRestAtEnergy_measurable c n 1))
  have hSmall : Metric.ball u s ⊆ E := by
    intro v hv
    change shape (vacancyRestAtEnergy c 1 v) ∈ S
    rw [angularShape_eq c]
    refine ⟨angularShape_mem c v, ?_⟩
    change dist (angularShape n v) y < r
    rw [← hu]
    exact (hLip v u).trans_lt (by
      have hdv : dist v u < s := hv
      exact (mul_lt_mul_of_pos_left hdv hL₀).trans_eq (by dsimp [s]; field_simp))
  have hRest : D * vacancyDirectionMeasure n (Metric.ball u s) ≤ vacancyRestFibre c 1 (shape ⁻¹' S) := by
    rw [vacancyRestFibre, Measure.map_apply (vacancyRestAtEnergy_measurable c n 1)
      (hS.preimage (vacancyShape_measurable _)), withDensity_apply _ hE]
    refine (mul_le_mul_right (measure_mono hSmall) D).trans ?_
    rw [← Measure.restrict_apply_univ E, ← lintegral_const]
    exact lintegral_mono hDensity
  have hRref := reference_apply_of_subset c hn hS (hSub.trans (F.subset q))
  have hMass : M * vacancyDirectionMeasure n (Metric.ball u s) ≤ reference c hn S := by
    rw [hRref, mul_assoc]
    exact mul_le_mul_right hRest _
  have hRad : ENNReal.ofReal s = ENNReal.ofReal L⁻¹ * ENNReal.ofReal r := by
    dsimp [s]
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hL₀.le)]
  calc
    _ = M * (A₀ * ENNReal.ofReal s ^ d) := by rw [hRad, mul_pow]; dsimp [A]; ac_rfl
    _ ≤ M * vacancyDirectionMeasure n (Metric.ball u s) := mul_le_mul_right (hCone u hs hs₁) M
    _ ≤ reference c hn S := hMass
    _ ≤ _ := measure_mono inter_subset_right

end QG.Scalar.Binding.PressureHardShapeMass
