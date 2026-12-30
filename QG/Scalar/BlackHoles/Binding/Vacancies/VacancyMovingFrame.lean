import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameHaar

/-! Comparison of the physical moving and rest frame marginals at fixed energy. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open scoped ENNReal BigOperators InnerProductSpace Classical

namespace QG.Scalar.Binding

private theorem movingFrame_energy_eq {n : ℕ} (c : Constants) (k : Shell n) :
    BH.Body.energy c k = c.length * ∑ i, ‖k i‖ := by
  simp only [BH.Body.energy, BH.frequency, Finset.mul_sum]

private theorem movingFrame_length_pos (c : Constants) : 0 < c.length :=
  Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)

/-- The exact positive inverse radius lies between the two triangle bounds. -/
theorem vacancyMovingRadius_frame_bounds {n : ℕ} (c : Constants) {d : ℝ} {p : Space3}
    (h : ‖p‖ < d) (u : VacancyDirection n) :
    (d - ‖p‖) / vacancyRestRate c u ≤ vacancyMovingRadius c (d, p) u ∧
      vacancyMovingRadius c (d, p) u ≤ (d + ‖p‖) / vacancyRestRate c u := by
  obtain ⟨hr, he⟩ := vacancyMovingRadius_spec c (z := (d, p)) h u
  have hb := abs_le.mp (vacancyMovingEnergy_bounds c p (vacancyRestClose u.val) hr.le)
  rw [he] at hb
  change -‖p‖ ≤ d - vacancyMovingRadius c (d, p) u * vacancyRestRate c u ∧
    d - vacancyMovingRadius c (d, p) u * vacancyRestRate c u ≤ ‖p‖ at hb
  refine ⟨(div_le_iff₀ (vacancyRestRate_pos c u)).2 ?_,
    (le_div_iff₀ (vacancyRestRate_pos c u)).2 ?_⟩ <;> linarith [hb.1, hb.2]

private theorem movingFrame_restClose_smul {n : ℕ} (r : ℝ) (q : Shell n) :
    vacancyRestClose (r • q) = r • vacancyRestClose q := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [vacancyRestClose, Fin.snoc_last, Pi.smul_apply, Finset.smul_sum, smul_neg]
  · simp only [vacancyRestClose, Fin.snoc_castSucc, Pi.smul_apply]

private theorem movingFrame_direction_shape {n : ℕ} (c : Constants) {z : ℝ × Space3}
    (hz : ‖z.2‖ < z.1) (u : VacancyDirection n) :
    ∃ y ∈ normalizedShapeSpace (n + 1), ∃ t > 0,
      vacancyMovingAtTotals c z u = vacancyMoved c z.2 t y ∧
      shape (vacancyRestAtEnergy c z.1 u) = y := by
  let Y := vacancyRestClose u.val
  let l := ∑ i, ‖Y i‖
  have hl : 0 < l := by
    have h := vacancyRestRate_pos c u
    change 0 < BH.Body.energy c Y at h
    rw [movingFrame_energy_eq] at h
    exact pos_of_mul_pos_right h (movingFrame_length_pos c).le
  let y : Shell (n + 1) := l⁻¹ • Y
  have hy : y ∈ normalizedShapeSpace (n + 1) := by
    constructor
    · change (∑ i, l⁻¹ • Y i) = 0
      rw [← Finset.smul_sum, vacancyRestClose_sum, smul_zero]
    · change (∑ i, ‖l⁻¹ • Y i‖) = 1
      simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hl.le), ← Finset.mul_sum]
      exact inv_mul_cancel₀ hl.ne'
  let s := (z.1 / vacancyRestRate c u) * l
  let t := vacancyMovingRadius c z u * l
  have hs : 0 < s := mul_pos (div_pos ((norm_nonneg _).trans_lt hz) (vacancyRestRate_pos c u)) hl
  have ht : 0 < t := mul_pos (vacancyMovingRadius_spec c hz u).1 hl
  have hscale (r : ℝ) : (r * l) • y = r • Y := by
    dsimp only [y]
    rw [smul_smul, mul_inv_cancel_right₀ hl.ne']
  refine ⟨y, hy, t, ht, ?_, ?_⟩
  · funext i
    change vacancyCentre c z.2 n + (vacancyMovingRadius c z u • Y) i =
      vacancyCentre c z.2 n + (t • y) i
    dsimp only [t]
    rw [hscale]
  · have hrest : vacancyRestAtEnergy c z.1 u = vacancyMoved c 0 s y := by
      rw [vacancyRestAtEnergy, movingFrame_restClose_smul]
      funext i
      change ((z.1 / vacancyRestRate c u) • Y) i =
        vacancyCentre c 0 n + (s • y) i
      dsimp only [s]
      rw [hscale, vacancyCentre, smul_zero, zero_add]
    rw [hrest, vacancyMoved_shape c 0 hs hy]

/-- Exact tangential recoil leaves the normalized centered shape unchanged. -/
theorem vacancyMovingAtTotals_frame_shape {n : ℕ} (c : Constants) {z : ℝ × Space3}
    (hz : ‖z.2‖ < z.1) (u : VacancyDirection n) :
    shape (vacancyMovingAtTotals c z u) = shape (vacancyRestAtEnergy c z.1 u) := by
  obtain ⟨y, hy, t, ht, hmove, hrest⟩ := movingFrame_direction_shape c hz u
  rw [hmove, hrest, vacancyMoved_shape c z.2 ht hy]

private theorem movingFrame_timelike {d : ℝ} {p : Space3} (h : ‖p‖ < d / 10) :
    ‖p‖ < d := by linarith [norm_nonneg p]

private theorem movingFrame_legs {n : ℕ} (c : Constants) {d : ℝ} {p : Space3}
    (h : ‖p‖ < d / 10) (u : VacancyDirection n)
    (hy : VacancyRegular (shape (vacancyRestAtEnergy c d u))) :
    ∀ i, vacancyMovingAtTotals c (d, p) u i ≠ 0 := by
  obtain ⟨y, hY, t, ht, hmove, hrest⟩ :=
    movingFrame_direction_shape c (z := (d, p)) (movingFrame_timelike h) u
  have he := congrArg Prod.fst (vacancyMovingAtTotals_eq c (z := (d, p)) (movingFrame_timelike h) u)
  change BH.Body.energy c (vacancyMovingAtTotals c (d, p) u) = d at he
  rw [hmove] at he ⊢
  rw [hrest] at hy
  exact fun i => vacancyMoved_leg_ne_zero c p ht hY hy (by rwa [vacancyMovingEnergy, he]) i

private theorem movingFrame_centre_total {n : ℕ} (c : Constants) (p : Space3) :
    c.length * ∑ _ : Fin (n + 1), ‖vacancyCentre c p n‖ = ‖p‖ := by
  have hc := movingFrame_length_pos c
  have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  simp only [vacancyCentre, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg hn.le hc.le)),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private theorem movingFrame_slope_bounds {n : ℕ} (c : Constants) (p : Space3) (y : Shell (n + 1))
    {r : ℝ} (hr : 0 < r) (hk : ∀ i, vacancyMoved c p r y i ≠ 0) :
    (vacancyMovingEnergy c p y r - ‖p‖) / r ≤
      c.length * ∑ i, ⟪vacancyMoved c p r y i, y i⟫_ℝ / ‖vacancyMoved c p r y i‖ ∧
    c.length * ∑ i, ⟪vacancyMoved c p r y i, y i⟫_ℝ / ‖vacancyMoved c p r y i‖ ≤
      BH.Body.energy c y := by
  let k := vacancyMoved c p r y
  let M := vacancyCentre c p n
  have hc := movingFrame_length_pos c
  have hn (i : Fin (n + 1)) : 0 < ‖k i‖ := norm_pos_iff.mpr (hk i)
  change (BH.Body.energy c k - ‖p‖) / r ≤ c.length * ∑ i, ⟪k i, y i⟫_ℝ / ‖k i‖ ∧ _
  rw [movingFrame_energy_eq c k, movingFrame_energy_eq c y]
  constructor
  · apply (div_le_iff₀ hr).2
    rw [← movingFrame_centre_total (n := n) c p, ← mul_sub, mul_assoc, ← Finset.sum_sub_distrib,
      Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply Finset.sum_le_sum
    intro i _
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (hn i)).2
    rw [mul_comm ⟪k i, y i⟫_ℝ r, ← real_inner_smul_right]
    have hsub : r • y i = k i - M := by
      change r • y i = M + r • y i - M
      rw [add_sub_cancel_left]
    rw [hsub, inner_sub_right, real_inner_self_eq_norm_sq]
    have h := real_inner_le_norm (k i) M
    nlinarith only [h]
  · apply mul_le_mul_of_nonneg_left _ hc.le
    apply Finset.sum_le_sum
    intro i _
    exact (div_le_iff₀ (hn i)).2 (by simpa only [mul_comm] using real_inner_le_norm (k i) (y i))

/-- Lower distortion of the radial Jacobian. The index counts free legs. -/
def vacancyMovingFrameLower (n : ℕ) (d : ℝ) (p : Space3) : ℝ≥0∞ :=
  ENNReal.ofReal (((d - ‖p‖) / d) ^ (3 * n - 1))

/-- Upper distortion of the radial Jacobian. The index counts free legs. -/
def vacancyMovingFrameUpper (n : ℕ) (d : ℝ) (p : Space3) : ℝ≥0∞ :=
  ENNReal.ofReal (((d + ‖p‖) / d) ^ ((3 * n - 1) + 1) / ((d - ‖p‖) / d))

theorem vacancyMovingFrameLower_pos (n : ℕ) {d : ℝ} {p : Space3} (h : ‖p‖ < d) :
    0 < vacancyMovingFrameLower n d p :=
  ENNReal.ofReal_pos.mpr (pow_pos (div_pos (sub_pos.mpr h) ((norm_nonneg p).trans_lt h)) _)

private theorem movingFrame_density_bounds {n : ℕ} (c : Constants) {d : ℝ} {p : Space3}
    (h : ‖p‖ < d / 10) (u : VacancyDirection n)
    (hy : VacancyRegular (shape (vacancyRestAtEnergy c d u))) :
    vacancyMovingFrameLower n d p * vacancyRestDensity c d u ≤ vacancyMovingDensity c (d, p) u ∧
      vacancyMovingDensity c (d, p) u ≤ vacancyMovingFrameUpper n d p * vacancyRestDensity c d u := by
  let N := 3 * n - 1
  let a := (d - ‖p‖) / d
  let b := (d + ‖p‖) / d
  let L := vacancyRestRate c u
  let q := d / L
  let r := vacancyMovingRadius c (d, p) u
  let y := vacancyRestClose u.val
  let k := vacancyMoved c p r y
  let D := c.length * ∑ i, ⟪k i, y i⟫_ℝ / ‖k i‖
  have hz := movingFrame_timelike h
  have hd : 0 < d := (norm_nonneg p).trans_lt hz
  have ha : 0 < a := div_pos (sub_pos.mpr hz) hd
  have hb : 0 < b := div_pos (add_pos_of_pos_of_nonneg hd (norm_nonneg p)) hd
  have hL : 0 < L := vacancyRestRate_pos c u
  have hq : 0 < q := div_pos hd hL
  have hqa : L * q = d := mul_div_cancel₀ _ hL.ne'
  have hda : d * a = d - ‖p‖ := mul_div_cancel₀ _ hd.ne'
  have hdb : d * b = d + ‖p‖ := mul_div_cancel₀ _ hd.ne'
  have hag : a * q = (d - ‖p‖) / L := by
    rw [← hda, mul_comm d a, mul_div_assoc]
  have hbg : b * q = (d + ‖p‖) / L := by
    rw [← hdb, mul_comm d b, mul_div_assoc]
  have hrad := vacancyMovingRadius_frame_bounds c hz u
  have hrlo : a * q ≤ r := hag ▸ hrad.1
  have hrhi : r ≤ b * q := hbg ▸ hrad.2
  obtain ⟨hr, he⟩ := vacancyMovingRadius_spec c (z := (d, p)) hz u
  have hk := movingFrame_legs c h u hy
  have hD := movingFrame_slope_bounds c p y hr hk
  change (vacancyMovingEnergy c p y r - ‖p‖) / r ≤ D ∧ D ≤ L at hD
  rw [he] at hD
  have hsec : 0 < (d - ‖p‖) / r := div_pos (sub_pos.mpr hz) hr
  have hDpos := hsec.trans_le hD.1
  unfold vacancyMovingDensity vacancyRestDensity vacancyMovingFrameLower vacancyMovingFrameUpper
  rw [ite_eq_left ⟨hz, hk⟩, vacancyRadialPower_eq]
  change ENNReal.ofReal (a ^ N) * ENNReal.ofReal (q ^ N / L) ≤ ENNReal.ofReal (r ^ N / D) ∧
    ENNReal.ofReal (r ^ N / D) ≤ ENNReal.ofReal (b ^ (N + 1) / a) * ENNReal.ofReal (q ^ N / L)
  rw [← ENNReal.ofReal_mul (pow_nonneg ha.le _), ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hb.le _) ha.le)]
  constructor <;> apply ENNReal.ofReal_le_ofReal
  · calc
      _ = (a * q) ^ N / L := by rw [mul_pow, mul_div_assoc]
      _ ≤ r ^ N / L := div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg ha.le hq.le) hrlo _) hL.le
      _ ≤ r ^ N / D := div_le_div_of_nonneg_left (pow_nonneg hr.le _) hDpos hD.2
  · calc
      _ ≤ r ^ N / ((d - ‖p‖) / r) := div_le_div_of_nonneg_left (pow_nonneg hr.le _) hsec hD.1
      _ = r ^ (N + 1) / (d - ‖p‖) := by rw [div_div_eq_mul_div, pow_succ]
      _ ≤ (b * q) ^ (N + 1) / (d - ‖p‖) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hr.le hrhi _) (sub_nonneg.mpr hz.le)
      _ = _ := by
        rw [mul_pow, pow_succ q, ← hda, ← hqa]
        field_simp

private theorem movingFrame_eq_of_shape_eq {m : ℕ} {k l : Shell (m + 2)}
    (h : shape k = shape l) : vacancyShellFrameMatrix k = vacancyShellFrameMatrix l := by
  by_cases hk : k ∈ vacancyPhysicalFrameCarrier m
  · have hl : l ∈ vacancyPhysicalFrameCarrier m := by rwa [vacancyPhysicalFrameCarrier, mem_preimage, ← h]
    simp only [vacancyShellFrameMatrix, dite_eq_left hk, dite_eq_left hl, vacancyPhysicalFrameMatrix]
    exact congrArg vacancyRotationFrameMatrix (Subtype.ext h)
  · have hl : l ∉ vacancyPhysicalFrameCarrier m := by rwa [vacancyPhysicalFrameCarrier, mem_preimage, ← h]
    simp only [vacancyShellFrameMatrix, dite_eq_right hk, dite_eq_right hl]

private theorem movingFrame_restMap_measurable (c : Constants) (n : ℕ) (d : ℝ) :
    Measurable (vacancyRestAtEnergy c (n := n) d) := by
  have hL : Measurable (vacancyRestRate c (n := n)) := by
    unfold vacancyRestRate BH.Body.energy BH.frequency
    exact (continuous_finsetSum _ fun i _ => continuous_const.mul
      (((continuous_apply i).comp ((vacancyRestClose_continuous n).comp continuous_subtype_val)).norm)).measurable
  exact (vacancyRestClose_continuous n).measurable.comp
    ((measurable_const.div hL).smul measurable_subtype_coe)

/-- On a regular shape patch the physical recoil frame marginal is bounded by
multiples of the Cartesian rest marginal including the physical momentum Jacobian. -/
theorem vacancyFrameMarginal_moving_bounds {m : ℕ} (c : Constants) {d : ℝ} {p : Space3}
    (hp : ‖p‖ < d / 10) {S : Set (Shell (m + 2))} (hS : MeasurableSet S)
    (hreg : ∀ y ∈ S, VacancyRegular y) :
    let T := shape ⁻¹' S
    let R := ENNReal.ofReal ((c.length ^ 3)⁻¹) •
      vacancyFrameMarginal (vacancyRestFibre c (n := m + 1) d) T
    let M := vacancyFrameMarginal (vacancyMovingFibre c (n := m + 1) (d, p)) T
    vacancyMovingFrameLower (m + 1) d p • R ≤ M ∧
      M ≤ vacancyMovingFrameUpper (m + 1) d p • R := by
  let n := m + 1
  let L := vacancyMovingFrameLower n d p
  let U := vacancyMovingFrameUpper n d p
  let J := ENNReal.ofReal ((c.length ^ 3)⁻¹)
  let T := shape ⁻¹' S
  let At := vacancyMovingAtTotals c (n := n) (d, p)
  let Rest := vacancyRestAtEnergy c (n := n) d
  let F := vacancyShellFrameMatrix (m := m)
  have hF := vacancyShellFrameMatrix_measurable m
  have hAt : Measurable At := (vacancyMovingAtTotals_measurable c n).comp
    (measurable_const.prodMk measurable_id)
  have hRest : Measurable Rest := movingFrame_restMap_measurable c n d
  have hT : MeasurableSet T := vacancyShape_measurable _ hS
  have hs (u : VacancyDirection n) : shape (At u) = shape (Rest u) :=
    vacancyMovingAtTotals_frame_shape c (z := (d, p)) (movingFrame_timelike hp) u
  have htest (A : Set VacancySO3) (hA : MeasurableSet A) :
      L * (J * vacancyFrameMarginal (vacancyRestFibre c (n := n) d) T A) ≤
          vacancyFrameMarginal (vacancyMovingFibre c (n := n) (d, p)) T A ∧
        vacancyFrameMarginal (vacancyMovingFibre c (n := n) (d, p)) T A ≤
          U * (J * vacancyFrameMarginal (vacancyRestFibre c (n := n) d) T A) := by
    let G := F ⁻¹' A ∩ T
    let E := Rest ⁻¹' G
    have hG : MeasurableSet G := (hF hA).inter hT
    have hE : MeasurableSet E := hRest hG
    have hE' : At ⁻¹' G = E := by
      ext u
      change (F (At u) ∈ A ∧ shape (At u) ∈ S) ↔
        (F (Rest u) ∈ A ∧ shape (Rest u) ∈ S)
      have hf : F (At u) = F (Rest u) := movingFrame_eq_of_shape_eq (hs u)
      rw [hs u, hf]
    have hMR : vacancyFrameMarginal (vacancyRestFibre c (n := n) d) T A =
        ∫⁻ u in E, vacancyRestDensity c d u ∂vacancyDirectionMeasure n := by
      rw [vacancyFrameMarginal, Measure.map_apply hF hA, Measure.restrict_apply (hF hA),
        vacancyRestFibre, Measure.map_apply hRest hG, withDensity_apply _ hE]
    have hMM : vacancyFrameMarginal (vacancyMovingFibre c (n := n) (d, p)) T A =
        J * ∫⁻ u in E, vacancyMovingDensity c (d, p) u ∂vacancyDirectionMeasure n := by
      rw [vacancyFrameMarginal, Measure.map_apply hF hA, Measure.restrict_apply (hF hA),
        vacancyMovingFibre, Measure.smul_apply, smul_eq_mul, Measure.map_apply hAt hG,
        hE', withDensity_apply _ hE]
    rw [hMR, hMM, mul_left_comm L J, mul_left_comm U J]
    refine ⟨mul_le_mul_right ?_ J, mul_le_mul_right ?_ J⟩
    · rw [← lintegral_const_mul' L _ ENNReal.ofReal_ne_top]
      apply setLIntegral_mono' hE
      intro u hu
      exact (movingFrame_density_bounds c hp u (hreg _ hu.2)).1
    · rw [← lintegral_const_mul' U _ ENNReal.ofReal_ne_top]
      apply setLIntegral_mono' hE
      intro u hu
      exact (movingFrame_density_bounds c hp u (hreg _ hu.2)).2
  exact ⟨Measure.le_iff.2 (fun A hA => (htest A hA).1),
    Measure.le_iff.2 (fun A hA => (htest A hA).2)⟩

/-- The Cartesian and canonical zero-momentum frame marginals differ by
the constant physical momentum Jacobian on each regular shape patch. -/
theorem vacancyFrameMarginal_physical_zero {m : ℕ} (c : Constants) {d : ℝ} (hd : 0 < d)
    {S : Set (Shell (m + 2))} (hS : MeasurableSet S) (hreg : ∀ y ∈ S, VacancyRegular y) :
    let T := shape ⁻¹' S
    vacancyFrameMarginal ((vacancyPhysicalDisintegration c (m + 1)).atTotals (d, 0)) T =
      ENNReal.ofReal ((c.length ^ 3)⁻¹) •
        vacancyFrameMarginal (vacancyRestFibre c (n := m + 1) d) T := by
  have hzero : ‖(0 : Space3)‖ < d / 10 := by simpa only [norm_zero] using div_pos hd (by norm_num : (0 : ℝ) < 10)
  have h := vacancyFrameMarginal_moving_bounds c hzero hS hreg
  simp only [vacancyMovingFrameLower, vacancyMovingFrameUpper, norm_zero, sub_zero, add_zero,
    div_self hd.ne', one_pow, div_one, ENNReal.ofReal_one, one_smul] at h
  exact le_antisymm h.2 h.1

/-- The comparison with the same-energy slice of the canonical kernel
uses the exact physical momentum Jacobian on both sides. -/
theorem vacancyFrameMarginal_physical_moving_bounds {m : ℕ} (c : Constants) {d : ℝ} {p : Space3}
    (hp : ‖p‖ < d / 10) {S : Set (Shell (m + 2))} (hS : MeasurableSet S)
    (hreg : ∀ y ∈ S, VacancyRegular y) :
    let T := shape ⁻¹' S
    let R := vacancyFrameMarginal ((vacancyPhysicalDisintegration c (m + 1)).atTotals (d, 0)) T
    let M := vacancyFrameMarginal ((vacancyPhysicalDisintegration c (m + 1)).atTotals (d, p)) T
    vacancyMovingFrameLower (m + 1) d p • R ≤ M ∧
      M ≤ vacancyMovingFrameUpper (m + 1) d p • R := by
  have hd : 0 < d := (norm_nonneg p).trans_lt (movingFrame_timelike hp)
  dsimp only
  rw [vacancyFrameMarginal_physical_zero c hd hS hreg]
  exact vacancyFrameMarginal_moving_bounds c hp hS hreg

/-- At any exact recoil in the cone, the two physical frame marginals are
bounded above and below by explicit multiples of their own rest Haar measures. -/
theorem VacancyFrameFamily.physicalMovingFrameHaarBounds {m : ℕ} (F : VacancyFrameFamily m)
    (j : ℕ) (c : Constants) {d : ℝ} {p : Space3} (hp : ‖p‖ < d / 10) :
    let P := F.toVacancyOrbitFamily.insertSupport j
    let μ₀ := (vacancyPhysicalDisintegration c (m + 1)).atTotals (d, 0)
    let μ := (vacancyPhysicalDisintegration c (m + 1)).atTotals (d, p)
    let L := vacancyMovingFrameLower (m + 1) d p
    let U := vacancyMovingFrameUpper (m + 1) d p
    (L * μ₀ P.side) • vacancySO3Haar ≤ vacancyFrameMarginal μ P.side ∧
      vacancyFrameMarginal μ P.side ≤ (U * μ₀ P.side) • vacancySO3Haar ∧
      (L * μ₀ P.mate) • vacancySO3Haar ≤ vacancyFrameMarginal μ P.mate ∧
      vacancyFrameMarginal μ P.mate ≤ (U * μ₀ P.mate) • vacancySO3Haar := by
  let O := F.toVacancyOrbitFamily
  let S := (O.patch j).side
  let T := (fun y : Shell (m + 2) => -y) '' S
  have hT : MeasurableSet T := by
    obtain ⟨V, hV, h⟩ := O.mate_relativeOpen j
    rw [show T = normalizedShapeSpace (m + 2) ∩ V from h]
    exact (normalizedShapeSpace_closed _).measurableSet.inter hV.measurableSet
  have hs := vacancyFrameMarginal_physical_moving_bounds c hp (O.patch j).measurable (O.regular j)
  have ht := vacancyFrameMarginal_physical_moving_bounds c hp hT (O.mate_regular j)
  obtain ⟨hRs, hRt⟩ := F.physicalRestFrameMarginal j c d
  have hSRest : vacancyFrameMarginal ((vacancyPhysicalDisintegration c (m + 1)).atTotals (d, 0))
      (shape ⁻¹' S) = _ := hRs
  have hTRest : vacancyFrameMarginal ((vacancyPhysicalDisintegration c (m + 1)).atTotals (d, 0))
      (shape ⁻¹' T) = _ := hRt
  dsimp only at hs ht
  rw [hSRest, smul_smul, smul_smul] at hs
  rw [hTRest, smul_smul, smul_smul] at ht
  exact ⟨hs.1, hs.2, ht.1, ht.2⟩

/-- Both coefficients of the lower Haar comparison are strictly positive. -/
theorem VacancyFrameFamily.physicalMovingFrameHaarLower_pos {m : ℕ} (F : VacancyFrameFamily m)
    (j : ℕ) (c : Constants) {d : ℝ} {p : Space3} (hp : ‖p‖ < d / 10) :
    let P := F.toVacancyOrbitFamily.insertSupport j
    let μ₀ := (vacancyPhysicalDisintegration c (m + 1)).atTotals (d, 0)
    let L := vacancyMovingFrameLower (m + 1) d p
    0 < L * μ₀ P.side ∧ 0 < L * μ₀ P.mate := by
  let O := F.toVacancyOrbitFamily
  have hz := movingFrame_timelike hp
  have hd : 0 < d := (norm_nonneg p).trans_lt hz
  have hzero : ‖(0 : Space3)‖ < d / 10 := by
    simpa only [norm_zero] using div_pos hd (by norm_num : (0 : ℝ) < 10)
  have hL := vacancyMovingFrameLower_pos (m + 1) hz
  have hs := vacancyMovingFibre_shape_pos c (n := m + 1) (z := (d, 0))
    hzero (O.relativeOpen j) (O.nonempty j) (O.regular j)
  have ht := vacancyMovingFibre_shape_pos c (n := m + 1) (z := (d, 0))
    hzero (O.mate_relativeOpen j) (O.mate_nonempty j) (O.mate_regular j)
  change 0 < vacancyMovingFrameLower (m + 1) d p *
      vacancyMovingFibre c (n := m + 1) (d, 0) (shape ⁻¹' (O.patch j).side) ∧
    0 < vacancyMovingFrameLower (m + 1) d p *
      vacancyMovingFibre c (n := m + 1) (d, 0)
        (shape ⁻¹' ((fun y : Shell (m + 2) => -y) '' (O.patch j).side))
  exact ⟨ENNReal.mul_pos hL.ne' hs.ne', ENNReal.mul_pos hL.ne' ht.ne'⟩

end QG.Scalar.Binding
