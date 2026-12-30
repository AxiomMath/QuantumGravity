import QG.Scalar.Scattering.Collision.Angular.ChargeFixedPoint
import QG.Scalar.Scattering.Collision.Angular.AngularDeflectionBound

/-! Uniform charge dependence of the exact unadjusted ordered mixed kernel. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

private theorem hStar_pos_kernel : 0 < hStar :=
  mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))

private theorem trialCharge_nonneg' {g z : ℝ} (hg : 0 < g) (hz : 0 ≤ z) :
    0 ≤ trialCharge g z :=
  div_nonneg (mul_nonneg hz hg.le) (add_nonneg hz hg.le)

private theorem trialCharge_le_fixed' {g z : ℝ} (hg : 0 < g) (hz : 0 ≤ z) :
    trialCharge g z ≤ g := by
  unfold trialCharge
  exact (div_le_iff₀ (add_pos_of_nonneg_of_pos hz hg)).2 (by nlinarith only [sq_nonneg g])

private theorem trialCharge_ratio_le_one' {g z : ℝ} (hg : 0 < g) (hz : 0 ≤ z) :
    trialCharge g z / z ≤ 1 := by
  rcases hz.eq_or_lt with hz | hz
  · simp [← hz]
  rw [show trialCharge g z / z = g / (z + g) by
    unfold trialCharge
    field_simp [hz.ne', (add_pos hz hg).ne']]
  exact (div_le_one (add_pos hz hg)).2 (le_add_of_nonneg_left hz.le)

theorem chargeValue_diff_le {g z : ℝ} (hg : 0 < g) (hz : 0 ≤ z) (r s : ChargeTrial) :
    |chargeValue g r z - chargeValue g s z| ≤ trialCharge g z * dist r s := by
  unfold chargeValue
  rw [← mul_sub, abs_mul, abs_of_nonneg (trialCharge_nonneg' hg hz)]
  apply mul_le_mul_of_nonneg_left _ (trialCharge_nonneg' hg hz)
  rw [← Real.dist_eq]
  exact ContinuousMap.dist_apply_le_dist _

theorem chargeValue_ratio_diff_le {g z : ℝ} (hg : 0 < g) (hz : 0 ≤ z) (r s : ChargeTrial) :
    |chargeValue g r z / z - chargeValue g s z / z| ≤ (trialCharge g z / z) * dist r s := by
  rw [← sub_div, abs_div, abs_of_nonneg hz]
  exact (div_le_div_of_nonneg_right (chargeValue_diff_le hg hz r s) hz).trans_eq (by ring)

theorem chargeValue_ratio_abs_le {g z : ℝ} (hg : 0 < g) (hz : 0 ≤ z) (r : ChargeTrial) :
    |chargeValue g r z / z| ≤ trialCharge g z / z := by
  rcases hz.eq_or_lt with hz | hz
  · simp [← hz]
  have hp := (chargeValue_spec g hg r).1 z hz
  rw [abs_of_nonneg (div_nonneg hp.1.le hz.le)]
  exact div_le_div_of_nonneg_right hp.2 hz.le

/-- Sum of absolute values of the low and high scalar charge multipliers.
The signed angular cut is kept unchanged. -/
def trialMixedWeightEnvelope (A : CollisionData) (t b : ℝ) : ℝ :=
  let r := (1 - b) / 2
  let d := r * (1 - r)
  let w := t * Real.sqrt (1 - d)
  let v := d / (1 - d) ^ (3 / 2 : ℝ)
  let z := 4 * w / v
  let y := hStar * w
  let α := A.zeta (w / A.edge)
  let Q := if w ≤ A.edge then edgeQ A.χ w v else 0
  |α * Q| * (trialCharge A.fixedPoint y / y) +
    |1 - α| * (trialCharge A.fixedPoint z / z)

private theorem weight_arguments_nonneg {t b : ℝ} (ht : 0 ≤ t) (hb : |b| ≤ 1) :
    let r := (1 - b) / 2
    let d := r * (1 - r)
    let w := t * Real.sqrt (1 - d)
    let v := d / (1 - d) ^ (3 / 2 : ℝ)
    0 ≤ hStar * w ∧ 0 ≤ 4 * w / v := by
  intro r d w v
  have h := abs_le.mp hb
  have hr : 0 ≤ r ∧ r ≤ 1 := by dsimp [r]; constructor <;> linarith [h.1, h.2]
  have hd : 0 ≤ d := mul_nonneg hr.1 (sub_nonneg.mpr hr.2)
  have hd₁ : d ≤ 1 := (mul_le_of_le_one_right hr.1 (sub_le_self 1 hr.1)).trans hr.2
  have hv : 0 ≤ v := div_nonneg hd (Real.rpow_nonneg (sub_nonneg.mpr hd₁) _)
  exact ⟨mul_nonneg hStar_pos_kernel.le (mul_nonneg ht (Real.sqrt_nonneg _)),
    div_nonneg (mul_nonneg (by norm_num) (mul_nonneg ht (Real.sqrt_nonneg _))) hv⟩

/-- The exact ordered mixed tree factor is unchanged across all charge trials. -/
def trialMixedTreeNorm (c : Constants) (t : ℝ) (v u : Angle) (i j : Hel) : ℝ :=
  let m := c.mass * Real.sqrt t
  ‖treeEntry c (opposite m u.val) (opposite m v.val) ![sc, .inl j] ![sc, .inl i]‖

/-- The pointwise Lipschitz bound uses the actual ordered kernel and the two
charge arguments of the canonical prescription. -/
theorem orderedSG_trial_diff_le (c : Constants) (A : CollisionData) (r s : ChargeTrial)
    {t : ℝ} (ht : 0 < t) (v u : Angle) (i j : Hel) :
    ‖orderedSG c (withTrialCharge A r) t v u i j -
      orderedSG c (withTrialCharge A s) t v u i j‖ ≤
      (trialMixedTreeNorm c t v u i j * trialMixedWeightEnvelope A t ⟪u.val, v.val⟫_ℝ) *
        dist r s := by
  rw [orderedSG_reduction c (withTrialCharge A r) t ht,
    orderedSG_reduction c (withTrialCharge A s) t ht]
  let b := ⟪u.val, v.val⟫_ℝ
  let d := ((1 - b) / 2) * (1 - (1 - b) / 2)
  let w := t * Real.sqrt (1 - d)
  let p := d / (1 - d) ^ (3 / 2 : ℝ)
  let y := hStar * w
  let z := 4 * w / p
  let a := A.zeta (w / A.edge)
  let q := if w ≤ A.edge then edgeQ A.χ w p else 0
  let g := A.fixedPoint
  let m := c.mass * Real.sqrt t
  let T := treeEntry c (opposite m u.val) (opposite m v.val) ![sc, .inl j] ![sc, .inl i]
  let L := a * q * (chargeValue g r y / y) + (1 - a) * (chargeValue g r z / z)
  let R := a * q * (chargeValue g s y / y) + (1 - a) * (chargeValue g s z / z)
  change ‖T * (L : ℂ) - T * (R : ℂ)‖ ≤
    (‖T‖ * (|a*q| * (trialCharge g y / y) + |1-a| * (trialCharge g z / z))) * dist r s
  rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have ⟨hy, hz⟩ : 0 ≤ y ∧ 0 ≤ z := weight_arguments_nonneg ht.le (angle_fraction u v).1
  have hL : L - R =
      (a*q) * (chargeValue g r y / y - chargeValue g s y / y) +
      (1-a) * (chargeValue g r z / z - chargeValue g s z / z) := by
    dsimp only [L, R]
    ring
  rw [Real.norm_eq_abs, hL]
  calc
    _ ≤ |a*q| * |chargeValue g r y / y - chargeValue g s y / y| +
        |1-a| * |chargeValue g r z / z - chargeValue g s z / z| := by
      simpa only [abs_mul] using abs_add_le
        ((a*q) * (chargeValue g r y / y - chargeValue g s y / y))
        ((1-a) * (chargeValue g r z / z - chargeValue g s z / z))
    _ ≤ |a*q| * ((trialCharge g y / y) * dist r s) +
        |1-a| * ((trialCharge g z / z) * dist r s) :=
      add_le_add (mul_le_mul_of_nonneg_left (chargeValue_ratio_diff_le A.positive.1 hy r s) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (chargeValue_ratio_diff_le A.positive.1 hz r s) (abs_nonneg _))
    _ = _ := by ring

theorem orderedSG_trial_norm_le (c : Constants) (A : CollisionData) (r : ChargeTrial)
    {t : ℝ} (ht : 0 < t) (v u : Angle) (i j : Hel) :
    ‖orderedSG c (withTrialCharge A r) t v u i j‖ ≤
      trialMixedTreeNorm c t v u i j * trialMixedWeightEnvelope A t ⟪u.val, v.val⟫_ℝ := by
  rw [orderedSG_reduction c (withTrialCharge A r) t ht]
  let b := ⟪u.val, v.val⟫_ℝ
  let d := ((1 - b) / 2) * (1 - (1 - b) / 2)
  let w := t * Real.sqrt (1 - d)
  let p := d / (1 - d) ^ (3 / 2 : ℝ)
  let y := hStar * w
  let z := 4 * w / p
  let a := A.zeta (w / A.edge)
  let q := if w ≤ A.edge then edgeQ A.χ w p else 0
  let g := A.fixedPoint
  let m := c.mass * Real.sqrt t
  let T := treeEntry c (opposite m u.val) (opposite m v.val) ![sc, .inl j] ![sc, .inl i]
  change ‖T * ((a * q * (chargeValue g r y / y) + (1 - a) * (chargeValue g r z / z) : ℝ) : ℂ)‖
    ≤ ‖T‖ * (|a*q| * (trialCharge g y / y) + |1-a| * (trialCharge g z / z))
  rw [norm_mul, Complex.norm_real]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have ⟨hy, hz⟩ : 0 ≤ y ∧ 0 ≤ z := weight_arguments_nonneg ht.le (angle_fraction u v).1
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (a * q), abs_mul (1 - a)]
  exact add_le_add (mul_le_mul_of_nonneg_left (chargeValue_ratio_abs_le A.positive.1 hy r) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (chargeValue_ratio_abs_le A.positive.1 hz r) (abs_nonneg _))

private theorem trial_weight_away_zero (A : CollisionData) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ a, ∀ b : ℝ, |b| ≤ 1 →
      let r := (1 - b) / 2
      let d := r * (1 - r)
      let w := t * Real.sqrt (1 - d)
      let v₀ := d / (1 - d) ^ (3 / 2 : ℝ)
      let _z := 4 * w / v₀
      let _y := hStar * w
      let _α := A.zeta (w / A.edge)
      let _Q := if w ≤ A.edge then edgeQ A.χ w v₀ else 0
      trialMixedWeightEnvelope A t b ≤ (C / t) * d := by
  let B := A.fixedPoint
  have hB : 0 < B := A.positive.1
  obtain ⟨η, hη, hη_le⟩ := edgeShort_lower A (half_pos ha) (le_max_left (a / 2) A.edge)
  let q : ℝ := (3 / 4 : ℝ) ^ (3 / 2 : ℝ)
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  let P := 2 * B / hStar
  let R := B / 2
  have hP : 0 ≤ P := div_nonneg (mul_nonneg (by norm_num) hB.le) hStar_pos_kernel.le
  have hR : 0 ≤ R := div_nonneg hB.le (by norm_num)
  refine ⟨(P / η + R) / q, by positivity, ?_⟩
  intro t hat b hb r d w v₀ z y α Q
  have ht := ha.trans_le hat
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  have hr : 0 ≤ r ∧ r ≤ 1 := by dsimp [r]; constructor <;> linarith
  have hd : 0 ≤ d := mul_nonneg hr.1 (sub_nonneg.mpr hr.2)
  have hd₁ : d ≤ 1 / 4 := by dsimp [d]; nlinarith [sq_nonneg (r - 1 / 2)]
  have hw : t / 2 ≤ w := by
    have h₁ : (1 / 2 : ℝ) ≤ Real.sqrt (1 - d) := Real.le_sqrt_of_sq_le (by linarith)
    simpa only [w, div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left h₁ ht.le
  have hw_pos : 0 < w := (half_pos ht).trans_le hw
  have hv : 0 ≤ v₀ := div_nonneg hd (Real.rpow_nonneg (by linarith) _)
  have hv_le : v₀ ≤ d / q := by
    apply div_le_div_of_nonneg_left hd hq
    exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hy_le : hStar * (t / 2) ≤ y := mul_le_mul_of_nonneg_left hw hStar_pos_kernel.le
  have hy_pos : 0 < y := (mul_pos hStar_pos_kernel (half_pos ht)).trans_le hy_le
  have hy : trialCharge B y / y ≤ P / t := by
    calc
      _ ≤ B / y := div_le_div_of_nonneg_right (trialCharge_le_fixed' hB hy_pos.le) hy_pos.le
      _ ≤ B / (hStar * (t / 2)) := div_le_div_of_nonneg_left hB.le (mul_pos hStar_pos_kernel (half_pos ht)) hy_le
      _ = _ := by dsimp [P]; ring
  have hz : trialCharge B z / z ≤ (R / t) * v₀ := by
    by_cases hv₀ : v₀ = 0
    · simp [z, hv₀]
    have hz_pos : 0 < z := div_pos (by positivity) (lt_of_le_of_ne hv (Ne.symm hv₀))
    rw [show trialCharge B z / z = trialCharge B z * v₀ / (4 * w) from div_div_eq_mul_div _ _ _]
    calc
      _ ≤ (B * v₀) / (4 * w) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (trialCharge_le_fixed' hB hz_pos.le) hv) (by positivity)
      _ ≤ (B * v₀) / (4 * (t / 2)) :=
        div_le_div_of_nonneg_left (mul_nonneg hB.le hv) (by positivity)
          (mul_le_mul_of_nonneg_left hw (by norm_num))
      _ = _ := by dsimp [R]; ring
  have hχ : 0 ≤ A.χ (2 * (w / A.edge)) ∧ A.χ (2 * (w / A.edge)) ≤ 1 := by
    let s := 2 * (w / A.edge)
    exact ⟨(A.step.2.1 _ (min_le_left 1 s)).symm.trans_le (A.step.1 (min_le_right 1 s)),
      (A.step.1 (le_max_left s 2)).trans_eq (A.step.2.2 _ (le_max_right s 2))⟩
  have hα : 0 ≤ α ∧ α ≤ 1 := by dsimp [α, CollisionData.zeta]; constructor <;> linarith [hχ.1, hχ.2]
  have hQ : |Q| ≤ v₀ / η := by
    by_cases hwe : w ≤ A.edge
    · have hw' : w ∈ Ioc 0 A.edge := ⟨hw_pos, hwe⟩
      have hηw : η ≤ edgeShort A w := hη_le w
        ⟨(div_le_div_of_nonneg_right hat (by norm_num : (0 : ℝ) ≤ 2)).trans hw,
          hwe.trans (le_max_right _ _)⟩
      change |(if w ≤ A.edge then edgeQ A.χ w v₀ else 0)| ≤ v₀ / η
      rw [ite_eq_left hwe]
      by_cases hvη : v₀ ≤ η
      · rw [edgeQ_zero A hw' (hvη.trans hηw), abs_zero]
        exact div_nonneg hv hη.le
      exact (edgeQ_bound A hw' v₀).trans ((le_div_iff₀ hη).mpr (by linarith))
    simpa [Q, hwe] using (div_nonneg hv hη.le)
  change |α * Q| * (trialCharge B y / y) + |1 - α| * (trialCharge B z / z) ≤ _
  rw [abs_mul, abs_of_nonneg hα.1, abs_of_nonneg (sub_nonneg.mpr hα.2)]
  have he : α * |Q| ≤ v₀ / η :=
    (mul_le_of_le_one_left (abs_nonneg Q) hα.2).trans hQ
  have he' : 1 - α ≤ 1 := sub_le_self _ hα.1
  have hpos : 0 ≤ trialCharge B z / z :=
    div_nonneg (trialCharge_nonneg' hB (div_nonneg (by positivity) hv)) (div_nonneg (by positivity) hv)
  calc
    _ ≤ (v₀ / η) * (P / t) + 1 * ((R / t) * v₀) :=
      add_le_add (mul_le_mul he hy (div_nonneg (trialCharge_nonneg' hB hy_pos.le) hy_pos.le)
        (div_nonneg hv hη.le)) (mul_le_mul he' hz hpos zero_le_one)
    _ = ((P / η + R) / t) * v₀ := by ring
    _ ≤ _ := by
      rw [show (P / η + R) / q / t * d = (P / η + R) / t * (d / q) by ring]
      exact mul_le_mul_of_nonneg_left hv_le
        (div_nonneg (add_nonneg (div_nonneg hP hη.le) hR) ht.le)

/-- A single bound on the kernel envelope applies to every trial above any
fixed positive mass. It also bounds the Lipschitz constant of each entry. -/
theorem trialMixedEnvelope_bound_away_zero (c : Constants) (A : CollisionData)
    (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ a, ∀ v u i j,
      trialMixedTreeNorm c t v u i j * trialMixedWeightEnvelope A t ⟪u.val, v.val⟫_ℝ ≤ C := by
  obtain ⟨C, hC, htree⟩ := pair_tree_uniform c
  obtain ⟨D, hD, hweight⟩ := trial_weight_away_zero A a ha
  refine ⟨D * (c.mass ^ 2 * C), by positivity, ?_⟩
  intro t hat v u i j
  have ht := ha.trans_le hat
  let m := c.mass * Real.sqrt t
  have hm : 0 < m := mul_pos (planck_pos c) (Real.sqrt_pos.mpr ht)
  have hmsq : m ^ 2 = c.mass ^ 2 * t := by dsimp [m]; rw [mul_pow, Real.sq_sqrt ht.le]
  have hw := hweight t hat _ (angle_fraction u v).1
  have hT := htree m hm u v ![sc, .inl j] ![sc, .inl i]
  rw [hmsq] at hT
  unfold trialMixedTreeNorm
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  calc
    _ ≤ (D / t) * ((c.mass ^ 2 * t) * C) :=
      mul_le_mul_of_nonneg_left hT (div_nonneg hD ht.le)
    _ = _ := by field_simp [ht.ne']

/-- The constant one ratio is a normalized trial. -/
def envelopeChargeTrial : ChargeTrial :=
  ⟨1, ⟨rfl, rfl, fun _ => ⟨by norm_num, le_rfl⟩⟩⟩

private theorem envelopeChargeTrial_eval (g z : ℝ) :
    chargeValue g envelopeChargeTrial z = trialCharge g z := by
  unfold chargeValue
  change trialCharge g z * 1 = _
  exact mul_one _

private theorem trial_w_pos_le {t b : ℝ} (ht : 0 < t) (hb : |b| ≤ 1) :
    let r := (1 - b) / 2
    let d := r * (1 - r)
    let w := t * Real.sqrt (1 - d)
    0 < w ∧ w ≤ t := by
  intro r d w
  have h := abs_le.mp hb
  have hr : 0 ≤ r ∧ r ≤ 1 := by dsimp [r]; constructor <;> linarith [h.1, h.2]
  have hd : 0 ≤ d := mul_nonneg hr.1 (sub_nonneg.mpr hr.2)
  have hd' : d ≤ 1 / 4 := by dsimp [d]; nlinarith [sq_nonneg (r - 1 / 2)]
  change 0 < t * Real.sqrt (1 - d) ∧ t * Real.sqrt (1 - d) ≤ t
  exact ⟨mul_pos ht (Real.sqrt_pos.mpr (by linarith)),
    mul_le_of_le_one_right ht.le (Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩)⟩

private theorem small_zeta (A : CollisionData) {t w : ℝ}
    (hw : w ≤ t) (ht : t ≤ A.edge / 2) : A.zeta (w / A.edge) = 1 := by
  have h : 2 * (w / A.edge) ≤ 1 := by
    rw [← mul_div_assoc]
    exact (div_le_one A.small.2.1).2 (by linarith)
  rw [CollisionData.zeta, A.step.2.1 _ h, sub_zero]

/-- At small mass the interpolation is entirely on the signed cap term.
Its absolute envelope is exactly the kernel of the constant one trial. -/
theorem trialMixedEnvelope_small_eq (c : Constants) (A : CollisionData) {t : ℝ}
    (ht : 0 < t) (he : t ≤ A.edge / 2) (v u : Angle) (i j : Hel) :
    trialMixedTreeNorm c t v u i j * trialMixedWeightEnvelope A t ⟪u.val, v.val⟫_ℝ =
      ‖orderedSG c (withTrialCharge A envelopeChargeTrial) t v u i j‖ := by
  rw [orderedSG_reduction c _ t ht]
  let b := ⟪u.val, v.val⟫_ℝ
  let d := ((1 - b) / 2) * (1 - (1 - b) / 2)
  let w := t * Real.sqrt (1 - d)
  let p := d / (1 - d) ^ (3 / 2 : ℝ)
  let y := hStar * w
  let z := 4 * w / p
  let a := A.zeta (w / A.edge)
  let q := if w ≤ A.edge then edgeQ A.χ w p else 0
  let g := A.fixedPoint
  let m := c.mass * Real.sqrt t
  let T := treeEntry c (opposite m u.val) (opposite m v.val) ![sc, .inl j] ![sc, .inl i]
  change ‖T‖ * (|a*q| * (trialCharge g y / y) + |1-a| * (trialCharge g z / z)) =
    ‖T * ((a*q*(chargeValue g envelopeChargeTrial y / y) +
      (1-a)*(chargeValue g envelopeChargeTrial z / z) : ℝ) : ℂ)‖
  have hw : 0 < w ∧ w ≤ t := trial_w_pos_le ht (angle_fraction u v).1
  have hy : 0 < y := mul_pos hStar_pos_kernel hw.1
  have ha : a = 1 := small_zeta A hw.2 he
  rw [ha, envelopeChargeTrial_eval, norm_mul, Complex.norm_real]
  simp only [one_mul, sub_self, abs_zero, zero_mul, add_zero]
  rw [norm_mul, Real.norm_eq_abs q, Real.norm_of_nonneg
    (div_nonneg (trialCharge_nonneg' A.positive.1 hy.le) hy.le)]

/-- In the same small-mass region the charge multiplier has absolute
envelope at most one, including the negative part of the signed cap. -/
theorem trialMixedWeightEnvelope_small_le (A : CollisionData) {t b : ℝ}
    (ht : 0 < t) (hb : |b| ≤ 1) (he : t ≤ A.edge / 2) :
    trialMixedWeightEnvelope A t b ≤ 1 := by
  let d := ((1 - b) / 2) * (1 - (1 - b) / 2)
  let w := t * Real.sqrt (1 - d)
  let p := d / (1 - d) ^ (3 / 2 : ℝ)
  let y := hStar * w
  let z := 4 * w / p
  let a := A.zeta (w / A.edge)
  let q := if w ≤ A.edge then edgeQ A.χ w p else 0
  let g := A.fixedPoint
  change |a*q| * (trialCharge g y / y) + |1-a| * (trialCharge g z / z) ≤ 1
  have hw : 0 < w ∧ w ≤ t := trial_w_pos_le ht hb
  have hy : 0 < y := mul_pos hStar_pos_kernel hw.1
  have hwe : w ≤ A.edge := hw.2.trans (he.trans (half_le_self A.small.2.1.le))
  have ha : a = 1 := small_zeta A hw.2 he
  have hq : |q| ≤ 1 := by simpa [q, hwe] using edgeQ_bound A ⟨hw.1, hwe⟩ p
  rw [ha, one_mul, sub_self, abs_zero, zero_mul, add_zero]
  exact (mul_le_mul hq (trialCharge_ratio_le_one' A.positive.1 hy.le)
    (div_nonneg (trialCharge_nonneg' A.positive.1 hy.le) hy.le) zero_le_one).trans_eq (mul_one _)


end QG.Scalar.Scattering
