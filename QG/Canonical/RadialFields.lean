import QG.Canonical.FirstOrder
import QG.Canonical.ConformalFlux

/-! Regularity of the conformal metric and momentum current on scalar-only data. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

namespace QG.Canonical.Energy
open QG.ScalarModel QG.Geometry

private theorem inverseReal_ae_zero {f : Space3 → ℂ} (hf : f =ᵐ[volume] 0) :
    inverseReal f = 0 := by
  funext x
  have h : (∫ k, cis ⟪k, x⟫_ℝ * f k) = ∫ _ : Space3, (0 : ℂ) :=
    integral_congr_ae (hf.mono fun k hk => by simp [hk])
  simp [inverseReal, h]

private theorem scalarOnly_tensor_fields {y : Amp} (hy : ScalarOnly y) (i j : Axis) :
    position y (tt i j) = 0 ∧ velocity y (tt i j) = 0 := by
  change ∀ᵐ k ∂volume, ∀ i j, y k (tt i j) = 0 at hy
  have hn : ∀ᵐ k ∂volume, ∀ i j, y (-k) (tt i j) = 0 :=
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hy
  constructor
  · apply inverseReal_ae_zero
    filter_upwards [hy, hn] with k hk hkneg
    simp [realMate, hk i j, hkneg i j]
  · apply inverseReal_ae_zero
    filter_upwards [hy, hn] with k hk hkneg
    simp [realMate, hk i j, hkneg i j]

theorem spatialMetric_conformal_of_scalarOnly {c : Constants} {y : Amp} {a : Aux}
    {ψ : Function3} (hy : ScalarOnly y) (hu : ∀ x, a.1.1 x = (ψ x)^4 - 1) :
    spatialMetric c y a = conformalMetric ψ := by
  funext x i j
  have hTT := congrFun (scalarOnly_tensor_fields hy i j).1 x
  simp only [spatialMetric, Matrix.of_apply, hTT, Pi.zero_apply, mul_zero, add_zero,
    conformalMetric, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, kr, hu]
  ring

private theorem conformal_bounds {ψ : Function3} (hc : Continuous ψ)
    (hp : ∀ x, 0 < ψ x) (he : Tendsto ψ (Bornology.cobounded _) (𝓝 1)) :
    ∃ l M : ℝ, 0 < l ∧ (∀ x, l ≤ ψ x) ∧ ∀ x, ψ x ≤ M := by
  have htail : ∀ᶠ x in Bornology.cobounded Space3, ψ x ∈ Set.Ioo (1 / 2 : ℝ) 2 :=
    he.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨R, _, hR⟩ := (atTop_basis_Ioi.cobounded_of_norm.eventually_iff).1 htail
  have hcompact := isCompact_closedBall (0 : Space3) (max R 0)
  have hnonempty : (Metric.closedBall (0 : Space3) (max R 0)).Nonempty :=
    Metric.nonempty_closedBall.mpr (le_max_right R 0)
  obtain ⟨xmin, _, hmin⟩ := hcompact.exists_isMinOn hnonempty hc.continuousOn
  obtain ⟨xmax, _, hmax⟩ := hcompact.exists_isMaxOn hnonempty hc.continuousOn
  refine ⟨min (ψ xmin) (1 / 2), max (ψ xmax) 2, lt_min (hp xmin) (by norm_num), ?_, ?_⟩
  · intro x
    by_cases hx : ‖x‖ ≤ max R 0
    · exact (min_le_left _ _).trans (hmin (by simpa only [Metric.mem_closedBall, dist_zero_right]))
    · have ht := hR ((le_max_left R 0).trans_lt (lt_of_not_ge hx))
      exact (min_le_right _ _).trans ht.1.le
  · intro x
    by_cases hx : ‖x‖ ≤ max R 0
    · exact (hmax (by simpa only [Metric.mem_closedBall, dist_zero_right])).trans (le_max_left _ _)
    · have ht := hR ((le_max_left R 0).trans_lt (lt_of_not_ge hx))
      exact ht.2.le.trans (le_max_right _ _)

private theorem conformal_gradient_lp {u ψ : Function3} (hu : ∀ x, u x = (ψ x)^4 - 1)
    (hψ : ContDiff ℝ 2 ψ) {l : ℝ} (hl : 0 < l) (hlo : ∀ x, l ≤ ψ x)
    (hdu : ∀ i, MemLp (partialD u i) 2 volume) (i : Axis) :
    MemLp (partialD ψ i) 2 volume := by
  have hp (x : Space3) : 0 < ψ x := hl.trans_le (hlo x)
  have hden (x : Space3) : 0 < 4 * (ψ x)^3 := mul_pos (by norm_num) (pow_pos (hp x) _)
  have hc : Continuous (fun x => (4 * (ψ x)^3)⁻¹) :=
    (continuous_const.mul (hψ.continuous.pow 3)).inv₀ fun x => (hden x).ne'
  have hb : MemLp (fun x => (4 * (ψ x)^3)⁻¹) ⊤ volume := by
    refine memLp_top_of_bound hc.aestronglyMeasurable (4 * l^3)⁻¹ (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hden x).le)]
    exact (inv_le_inv₀ (hden x) (by positivity)).2
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le (hlo x) 3) (by norm_num))
  have hformula : partialD ψ i = fun x => (4 * (ψ x)^3)⁻¹ * partialD u i x := by
    funext x
    have hderiv : partialD u i x = 4 * (ψ x)^3 * partialD ψ i x := by
      rw [show u = (fun y => (ψ y)^4 - 1) from funext hu]
      unfold partialD
      rw [fderiv_sub_const, ((hψ.differentiable (by decide) x).hasFDerivAt.pow 4).fderiv]
      norm_num [smul_eq_mul, nsmul_eq_mul]
    rw [hderiv, ← mul_assoc, inv_mul_cancel₀ (hden x).ne', one_mul]
  rw [hformula]
  exact hb.fun_mul (hdu i)

private theorem longitudinal_entries {c : Constants} {y : Amp} {a : Aux}
    (h : Stationary c y 0 a) (hy : ScalarOnly y) :
    ∀ i j, ContDiff ℝ 1 (fun x => spatialMomentum c y a x i j) ∧
      MemLp (fun x => spatialMomentum c y a x i j) 2 volume := by
  have hY (i : Axis) : a.1.2 i ∈ auxFields a := by
    simp only [auxFields, List.mem_append, List.mem_ofFn]
    exact Or.inl (Or.inr ⟨i, rfl⟩)
  have hs (i j : Axis) : ContDiff ℝ 1 (partialD (a.1.2 i) j) :=
    partialD_smooth (m := 1) ((h.regular _ (hY i)).1 2) j
  have hl (i j : Axis) : MemLp (partialD (a.1.2 i) j) 2 volume :=
    (h.regular _ (hY i)).2.2 j
  have hsc : ContDiff ℝ 1 (fun x => ∑ k, partialD (a.1.2 k) k x) :=
    ContDiff.sum fun k _ => hs k k
  have hlc : MemLp (fun x => ∑ k, partialD (a.1.2 k) k x) 2 volume :=
    memLp_finsetSum Finset.univ fun k _ => hl k k
  intro i j
  have hTT (x : Space3) : velocity y (tt i j) x = 0 :=
    congrFun (scalarOnly_tensor_fields hy i j).2 x
  simp only [spatialMomentum, Matrix.of_apply, hTT, zero_div, zero_add]
  exact ⟨((hs i j).add (hs j i)).sub (contDiff_const.mul hsc),
    ((hl i j).add (hl j i)).sub (hlc.const_mul _)⟩

theorem radial_fields {c : Constants} {y : Amp} {a : Aux} {ψ : Function3}
    (h : Stationary c y 0 a) (hy : ScalarOnly y) (hu : ∀ x, a.1.1 x = (ψ x)^4 - 1)
    (hn : ∀ x, 0 ≤ ψ x) (he : Tendsto ψ (Bornology.cobounded _) (𝓝 1)) :
    spatialMetric c y a = conformalMetric ψ ∧ (∀ x, 0 < ψ x) ∧ ContDiff ℝ 2 ψ ∧
      (∀ i, MemLp (partialD ψ i) 2 volume) ∧
      (Current (flux (spatialMetric c y a)) ∧ ∀ k, MemLp (flux (spatialMetric c y a) k) 2 volume) ∧
      ∀ i, Current (momentumVector ((data y).metric c (potentials a))
          ((data y).momentum c (potentials a)) i) ∧
        ∀ k, MemLp (momentumVector ((data y).metric c (potentials a))
          ((data y).momentum c (potentials a)) i k) 2 volume := by
  have hm := spatialMetric_conformal_of_scalarOnly (c := c) hy hu
  have hp (x : Space3) : 0 < ψ x := by
    have hdiag := (h.margins x).1.2 (x := Finsupp.single (0 : Axis) (1 : ℝ)) (by simp)
    have hpow : 0 < (ψ x)^4 := by
      simpa [hm, conformalMetric, Matrix.smul_apply] using hdiag
    exact lt_of_le_of_ne (hn x) (by rintro heq; simp [← heq] at hpow)
  have hreg := h.regular a.1.1 (by simp [auxFields])
  have hbase : ContDiff ℝ 2 (fun x => 1 + a.1.1 x) := contDiff_const.add (hreg.1 2)
  have hfour (x : Space3) : 1 + a.1.1 x = (ψ x)^4 := by rw [hu]; ring
  have hroot : (fun x => (1 + a.1.1 x) ^ ((4 : ℝ)⁻¹)) = ψ := by
    funext x
    rw [hfour]
    exact Real.pow_rpow_inv_natCast (hn x) (n := 4) (by decide)
  have hψ : ContDiff ℝ 2 ψ := by
    rw [← hroot]
    exact hbase.rpow_const_of_ne fun x => by rw [hfour]; exact pow_ne_zero 4 (hp x).ne'
  obtain ⟨l, M, hl, hlow, hupp⟩ := conformal_bounds hψ.continuous hp he
  have hgrad := conformal_gradient_lp hu hψ hl hlow hreg.2.2
  have hψtop : MemLp ψ ⊤ volume :=
    memLp_top_of_bound hψ.continuous.aestronglyMeasurable M (Eventually.of_forall fun x => by
      simpa only [Real.norm_of_nonneg (hn x)] using hupp x)
  have hflux (k : Axis) : flux (spatialMetric c y a) k =
      fun x => (-8 * ψ x) * partialD ψ k x := by
    rw [hm]
    exact funext (flux_conformal hp hψ k)
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by decide)
  refine ⟨hm, hp, hψ, hgrad, ⟨?_, ?_⟩, ?_⟩
  · intro k
    rw [hflux]
    exact (contDiff_const.mul hψ₁).mul (partialD_smooth (m := 1) hψ k)
  · intro k
    rw [hflux]
    exact (hψtop.const_mul (-8)).fun_mul (hgrad k)
  · have hψpow : MemLp (fun x => (ψ x)^4) ⊤ volume := by
      refine memLp_top_of_bound (hψ.continuous.pow 4).aestronglyMeasurable (M^4)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (hn x) _)]
      exact pow_le_pow_left₀ (hn x) (hupp x) 4
    have hvector (i k : Axis) : momentumVector ((data y).metric c (potentials a))
        ((data y).momentum c (potentials a)) i k =
        fun x => (ψ x)^4 * spatialMomentum c y a x i k := by
      rw [metric_data, momentum_data, hm]
      funext x
      change (((ψ x)^4 • (1 : Mat3)) * spatialMomentum c y a x) i k = _
      rw [Matrix.smul_mul, one_mul, Matrix.smul_apply, smul_eq_mul]
    have hP := longitudinal_entries h hy
    intro i
    constructor
    · intro k
      rw [hvector]
      exact (hψ₁.pow 4).mul (hP i k).1
    · intro k
      rw [hvector]
      exact hψpow.fun_mul (hP i k).2

end QG.Canonical.Energy
