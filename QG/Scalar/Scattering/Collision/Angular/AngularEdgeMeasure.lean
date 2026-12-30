import QG.Scalar.Scattering.Collision.Angular.Edge

/-! Uniform measure bounds for the moving angular caps of the ordered pair. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Pointwise Topology

namespace QG.Scalar.Scattering
open ScalarModel

local instance angularEdgeFiniteMeasure : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem norm_angle (u : Angle) : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property

private theorem cone_subset_balls (u : Angle) {ε : ℝ} (hε : 0 < ε) :
    (Ioo (0 : ℝ) 1 • (Subtype.val '' ball u ε)) ⊆
      ⋃ k : Fin ⌈1 / ε⌉₊, ball (((k.val : ℝ) * ε) • u.val) (2 * ε) := by
  rintro _ ⟨r, hr, _, ⟨v, hv, rfl⟩, rfl⟩
  let k := ⌊r / ε⌋₊
  have hq : 0 ≤ r / ε := div_nonneg hr.1.le hε.le
  have hk : k < ⌈1 / ε⌉₊ := by
    exact (Nat.lt_ceil).2 ((Nat.floor_le hq).trans_lt (div_lt_div_of_pos_right hr.2 hε))
  have hk₀ : (k : ℝ) * ε ≤ r := (le_div_iff₀ hε).1 (Nat.floor_le hq)
  have hk₁ : r < ((k : ℝ) + 1) * ε := (div_lt_iff₀ hε).1 (Nat.lt_floor_add_one _)
  refine mem_iUnion.2 ⟨⟨k, hk⟩, mem_ball.2 ?_⟩
  change dist (r • v.val) (((k : ℝ) * ε) • u.val) < 2 * ε
  rw [dist_eq_norm]
  calc
    _ = ‖r • (v.val - u.val) + (r - (k : ℝ) * ε) • u.val‖ := by
      rw [smul_sub, sub_smul]
      abel_nf
    _ ≤ ‖r • (v.val - u.val)‖ + ‖(r - (k : ℝ) * ε) • u.val‖ := norm_add_le _ _
    _ < ε + ε := by
      apply add_lt_add
      · rw [norm_smul, Real.norm_of_nonneg hr.1.le]
        have hv' : ‖v.val - u.val‖ < ε := by
          simpa only [mem_ball, Subtype.dist_eq, dist_eq_norm] using hv
        exact (mul_le_of_le_one_left (norm_nonneg _) hr.2.le).trans_lt hv'
      · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hk₀), norm_angle, mul_one]
        linarith
    _ = 2 * ε := by ring

private theorem volume_cone_ball_le (u : Angle) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    (volume : Measure Space3) (Ioo (0 : ℝ) 1 • (Subtype.val '' ball u ε)) ≤
      ENNReal.ofReal (16 * ε ^ 2) * volume (ball (0 : Space3) 1) := by
  let N := ⌈1 / ε⌉₊
  have hn : (N : ℝ) * ε ≤ 2 := by
    have hc : (N : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    calc
      _ ≤ (1 / ε + 1) * ε := mul_le_mul_of_nonneg_right hc.le hε.le
      _ = 1 + ε := by field_simp
      _ ≤ _ := by linarith
  have hn' : (N : ℝ) * (2 * ε) ^ 3 ≤ 16 * ε ^ 2 := by
    calc
      _ = ((N : ℝ) * ε) * (8 * ε ^ 2) := by ring
      _ ≤ 2 * (8 * ε ^ 2) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = _ := by ring
  have hdim : Module.finrank ℝ Space3 = 3 := by simp [Space3]
  calc
    _ ≤ (volume : Measure Space3) (⋃ k : Fin N, ball (((k.val : ℝ) * ε) • u.val) (2 * ε)) :=
      measure_mono (cone_subset_balls u hε)
    _ ≤ ∑' k : Fin N, (volume : Measure Space3) (ball (((k.val : ℝ) * ε) • u.val) (2 * ε)) :=
      measure_iUnion_le _
    _ = ENNReal.ofReal ((N : ℝ) * (2 * ε) ^ 3) * volume (ball (0 : Space3) 1) := by
      simp only [Measure.addHaar_ball_of_pos _ _ (by positivity : 0 < 2 * ε), hdim,
        tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast, mul_assoc]
    _ ≤ _ := by gcongr

/-- The `phaseTwo` measure of a sphere ball is bounded by its squared chord radius,
uniformly in its center. -/
theorem phaseTwo_ball_le (u : Angle) {ε : ℝ} (hε : 0 < ε) :
    phaseTwo.real (ball u ε) ≤ 16 * ε ^ 2 * phaseTwo.real univ := by
  by_cases hε₁ : ε ≤ 1
  · have hc := volume_cone_ball_le u hε hε₁
    have h : phaseTwo (ball u ε) ≤ ENNReal.ofReal (16 * ε ^ 2) * phaseTwo univ := by
      simp only [phaseTwo, solid, Measure.smul_apply, smul_eq_mul,
        Measure.toSphere_apply' _ measurableSet_ball, Measure.toSphere_apply_univ]
      calc
        _ ≤ ENNReal.ofReal (32 * Real.pi ^ 2)⁻¹ * ((Module.finrank ℝ Space3 : ℝ≥0∞) *
            (ENNReal.ofReal (16 * ε ^ 2) * volume (ball (0 : Space3) 1))) := by gcongr
        _ = _ := by ac_rfl
    have ht := ENNReal.toReal_mono (by finiteness : ENNReal.ofReal (16 * ε ^ 2) * phaseTwo univ ≠ ⊤) h
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 16 * ε ^ 2)] using ht
  · calc
      _ ≤ phaseTwo.real univ := measureReal_mono (subset_univ _)
      _ ≤ 16 * ε ^ 2 * phaseTwo.real univ := by
        have he : 1 ≤ 16 * ε ^ 2 := by nlinarith [le_of_not_ge hε₁, sq_nonneg (ε - 1)]
        exact le_mul_of_one_le_left ENNReal.toReal_nonneg he

private def negAngle (u : Angle) : Angle :=
  ⟨-u.val, mem_sphere_zero_iff_norm.2 (by rw [norm_neg, norm_angle])⟩

private theorem angle_dist_sq (u v : Angle) : dist u v ^ 2 = 2 * (1 - ⟪u.val, v.val⟫_ℝ) := by
  rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, norm_angle, norm_angle]
  ring

/-- Both endpoint caps of the ordered pair have `phaseTwo` measure linear in
the cutoff on the angular fraction `r * (1 - r)`. -/
theorem phaseTwo_pair_caps_le (u : Angle) {ε : ℝ} (hε : 0 < ε) :
    phaseTwo.real {v : Angle | let r := (1 - ⟪u.val, v.val⟫_ℝ) / 2; r * (1 - r) ≤ ε} ≤
      288 * ε * phaseTwo.real univ := by
  let R := 3 * Real.sqrt ε
  have hR : 0 < R := by positivity
  have hR2 : R ^ 2 = 9 * ε := by dsimp [R]; rw [mul_pow, Real.sq_sqrt hε.le]; norm_num
  have hsub : {v : Angle | let r := (1 - ⟪u.val, v.val⟫_ℝ) / 2; r * (1 - r) ≤ ε} ⊆
      ball u R ∪ ball (negAngle u) R := by
    intro v hv
    let b := ⟪u.val, v.val⟫_ℝ
    let r := (1 - b) / 2
    change r * (1 - r) ≤ ε at hv
    have hb : |b| ≤ 1 := by
      simpa only [b, norm_angle, one_mul] using abs_real_inner_le_norm u.val v.val
    have hr₀ : 0 ≤ r := by dsimp [r]; linarith [(abs_le.mp hb).2]
    have hr₁ : r ≤ 1 := by dsimp [r]; linarith [(abs_le.mp hb).1]
    have hball {w : Angle} (hd : dist v w ^ 2 ≤ 8 * ε) : v ∈ ball w R := by
      apply mem_ball.2 ((sq_lt_sq₀ dist_nonneg hR.le).1 ?_)
      rw [hR2]
      linarith
    by_cases hm : r ≤ 1 / 2
    · left
      apply hball
      rw [dist_comm, angle_dist_sq]
      have he : r ≤ 2 * ε := by nlinarith [mul_nonneg hr₀ (sub_nonneg.mpr hm)]
      dsimp [r, b] at he
      linarith
    · right
      apply hball
      rw [dist_comm, angle_dist_sq]
      change 2 * (1 - ⟪-u.val, v.val⟫_ℝ) ≤ 8 * ε
      rw [inner_neg_left]
      have he : 1 - r ≤ 2 * ε := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hr₁) (sub_nonneg.mpr (le_of_not_ge hm))]
      dsimp [r, b] at he
      linarith
  calc
    _ ≤ phaseTwo.real (ball u R ∪ ball (negAngle u) R) := measureReal_mono hsub
    _ ≤ phaseTwo.real (ball u R) + phaseTwo.real (ball (negAngle u) R) := measureReal_union_le _ _
    _ ≤ 16 * R ^ 2 * phaseTwo.real univ + 16 * R ^ 2 * phaseTwo.real univ :=
      add_le_add (phaseTwo_ball_le u hR) (phaseTwo_ball_le (negAngle u) hR)
    _ = _ := by rw [hR2]; ring

private theorem edgeLong_le_edgeLong {w t : ℝ} (hw : 0 < w) (hwt : w ≤ t) (ht : t ≤ 1) :
    edgeLong w ≤ edgeLong t := by
  have ht₀ := hw.trans_le hwt
  have htlog : 0 ≤ Real.log (1 / t) := Real.log_nonneg ((one_le_div ht₀).2 ht)
  have hlog : Real.log (1 / t) ≤ Real.log (1 / w) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hw hwt)
  exact Real.exp_le_exp.2 (neg_le_neg (pow_le_pow_left₀ htlog hlog 2))

/-- Angular directions where the moving factor in `orderedSG` differs from its
interior value of one. -/
def movingEdgeDefect (A : CollisionData) (t : ℝ) (u : Angle) : Set Angle :=
  {v | let r := (1 - ⟪u.val, v.val⟫_ℝ) / 2
       let d := r * (1 - r)
       let w := t * Real.sqrt (1 - d)
       let s := d / (1 - d) ^ (3 / 2 : ℝ)
       (if w ≤ A.edge then edgeQ A.χ w s else 0) ≠ 1}

/-- At small positive mass the full moving-edge defect is confined to caps of
total measure bounded by the long edge length. -/
theorem phaseTwo_movingEdge_le (A : CollisionData) {t : ℝ} (ht : t ∈ Ioc 0 (min A.edge 1))
    (u : Angle) :
    phaseTwo.real (movingEdgeDefect A t u) ≤ 576 * edgeLong t * phaseTwo.real univ := by
  have hsub : movingEdgeDefect A t u ⊆
      {v : Angle | let r := (1 - ⟪u.val, v.val⟫_ℝ) / 2; r * (1 - r) ≤ 2 * edgeLong t} := by
    intro v hv
    let b := ⟪u.val, v.val⟫_ℝ
    let r := (1 - b) / 2
    let d := r * (1 - r)
    let w := t * Real.sqrt (1 - d)
    let s := d / (1 - d) ^ (3 / 2 : ℝ)
    change (if w ≤ A.edge then edgeQ A.χ w s else 0) ≠ 1 at hv
    change d ≤ 2 * edgeLong t
    have hb : |b| ≤ 1 := by
      simpa only [b, norm_angle, one_mul] using abs_real_inner_le_norm u.val v.val
    have hr₀ : 0 ≤ r := by dsimp [r]; linarith [(abs_le.mp hb).2]
    have hr₁ : r ≤ 1 := by dsimp [r]; linarith [(abs_le.mp hb).1]
    have hd₀ : 0 ≤ d := mul_nonneg hr₀ (sub_nonneg.mpr hr₁)
    have hd₁ : d ≤ 1 / 4 := by dsimp [d]; nlinarith [sq_nonneg (r - 1 / 2)]
    have hw₀ : 0 < w := mul_pos ht.1 (Real.sqrt_pos.mpr (by linarith))
    have hwt : w ≤ t :=
      mul_le_of_le_one_right ht.1.le (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
    have hwe : w ≤ A.edge := hwt.trans (ht.2.trans (min_le_left _ _))
    have hs : d ≤ s := by
      apply (le_div_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < 1 - d) _)).2
      apply mul_le_of_le_one_right hd₀
      exact Real.rpow_le_one (by linarith) (by linarith) (by norm_num)
    by_contra! hd
    apply hv
    rw [ite_eq_left hwe]
    apply edgeQ_one A ⟨hw₀, hwe⟩
    have hl := edgeLong_le_edgeLong hw₀ hwt (ht.2.trans (min_le_right _ _))
    linarith
  exact (measureReal_mono hsub).trans
    ((phaseTwo_pair_caps_le u (mul_pos (by norm_num) (edgeLong_pos t))).trans_eq (by ring))

private theorem edgeLong_le_pow (n : ℕ) {t : ℝ} (ht : 0 < t) (hs : t ≤ Real.exp (-(n : ℝ))) :
    edgeLong t ≤ t ^ n := by
  have hj : (n : ℝ) ≤ Real.log (1 / t) := by
    rw [one_div, Real.log_inv]
    have h := Real.log_le_log ht hs
    rw [Real.log_exp] at h
    linarith
  have h : -(Real.log (1 / t)) ^ 2 ≤ (n : ℝ) * Real.log t := by
    have he := mul_le_mul_of_nonneg_right hj (le_trans (Nat.cast_nonneg n) hj)
    rw [one_div, Real.log_inv] at he ⊢
    nlinarith
  exact (Real.exp_le_exp.2 h).trans_eq (by rw [Real.exp_nat_mul, Real.exp_log ht])

/-- The uniform moving-edge measure is at most a constant times every power of
the positive collision parameter near zero. -/
theorem phaseTwo_movingEdge_le_pow (A : CollisionData) (n : ℕ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ u : Angle,
      phaseTwo.real (movingEdgeDefect A t u) ≤ 576 * t ^ n * phaseTwo.real univ := by
  have hsmall : 0 < min A.edge 1 := lt_min A.small.2.1 one_pos
  filter_upwards [Ioc_mem_nhdsGT hsmall, Ioc_mem_nhdsGT (Real.exp_pos (-(n : ℝ)))] with t ht hs u
  exact (phaseTwo_movingEdge_le A ht u).trans (by gcongr; exact edgeLong_le_pow n hs.1 hs.2)


end QG.Scalar.Scattering
