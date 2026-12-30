import QG.Scalar.Scattering.Collision.Angular.SubleadingTensorBorn
import QG.Scalar.Scattering.Collision.Angular.SubleadingRowMean
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornCharge
import QG.Scalar.Scattering.PairComparison.PairWeight

/-! Exact running-charge factor and its integrated infrared error for the tensor channel. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private direction_opposite_first from QG.Scalar.Scattering.PhaseSpace.Rest
open private opposite_eq_smul_unit from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornKernel
open private subleadingAngle_measurable from QG.Scalar.Scattering.Collision.Angular.SubleadingRowMean

/-- The nonscalar charge multiplier in transfer coordinates, extended by
zero outside the open transfer interval. -/
def subleadingTensorWeight (A : CollisionData) (ξ r : ℝ) : ℝ :=
  if r ∈ Ioo 0 1 then pairChargeMultiplier A ξ (1 - 2 * r) else 0

private theorem subleadingTensorWeight_apply {A : CollisionData} {ξ r : ℝ} (hr : r ∈ Ioo 0 1) :
    let d := r * (1 - r)
    let w := ξ * Real.sqrt (1 - d)
    let v := d / (1 - d) ^ (3 / 2 : ℝ)
    let y := hStar * w
    let z := 4 * w / v
    let α := A.zeta (w / A.edge)
    let Q := if w ≤ A.edge then edgeQ A.χ w v else 0
    subleadingTensorWeight A ξ r = α * Q * (A.u y / y) + (1 - α) * (A.u z / z) := by
  rw [subleadingTensorWeight, ite_eq_left hr, pairChargeMultiplier,
    show (1 - (1 - 2 * r)) / 2 = r by ring]

private theorem subleadingTensorWeight_args_pos {ξ r : ℝ} (hξ : 0 < ξ) (hr : r ∈ Ioo 0 1) :
    let d := r * (1 - r)
    let w := ξ * Real.sqrt (1 - d)
    let v := d / (1 - d) ^ (3 / 2 : ℝ)
    0 < w ∧ 0 < hStar * w ∧ 0 < 4 * w / v := by
  intro d w v
  have hd : 0 < d := mul_pos hr.1 (sub_pos.mpr hr.2)
  have hdiff : 0 < 1 - d := by
    dsimp only [d]
    nlinarith [sq_nonneg (r - 1 / 2)]
  have hw : 0 < w := mul_pos hξ (Real.sqrt_pos.mpr hdiff)
  have hv : 0 < v := div_pos hd (Real.rpow_pos_of_pos hdiff _)
  have hstar : 0 < hStar := by unfold hStar; positivity
  exact ⟨hw, mul_pos hstar hw, div_pos (by positivity) hv⟩

/-- At the positive rest mass (m=m_Psqrt{ξ}), the scalar-to-tensor kernel
is the literal Born entry times the universal angular charge. -/
theorem pairKernel_eq_subleadingTensorWeight_smul
    (A : CollisionData) (c : Constants) (full : Bool) {ξ : ℝ} (hξ : 0 < ξ)
    (l a : Angle) (hr : subleadingAngle l a ∈ Ioo 0 1) (i j : Hel) :
    let m := c.mass * Real.sqrt ξ
    pairKernel A c full (opposite m a.val) (opposite m l.val) (fun _ => sc) ![.inl i, .inl j] =
      (ξ * subleadingTensorWeight A ξ (subleadingAngle l a)) • subleadingTensorBorn c l a i j := by
  intro m
  have hm : 0 < m := mul_pos (planck_pos c) (Real.sqrt_pos.mpr hξ)
  have hmsq : m ^ 2 = c.mass ^ 2 * ξ := by
    dsimp only [m]
    rw [mul_pow, Real.sq_sqrt hξ.le]
  have hscale : c.G * invariantMass (total (opposite m a.val)) ^ 2 / c.hbar = ξ := by
    rw [opposite_total m hm, invariantMass_rest m hm.le, hmsq, Constants.mass,
      Real.sq_sqrt (div_nonneg c.quantum.le c.gravity.le)]
    field_simp [c.gravity.ne', c.quantum.ne']
  have hlead₁ : lead (fun _ : Fin 2 => sc) = 0 := by simp [lead]
  have hlead₂ : lead (![.inl i, .inl j] : Spins 2) = 0 := by simp [lead, sc]
  have hcos :
      pairCos (opposite m a.val) (opposite m l.val) (fun _ => sc) ![.inl i, .inl j] =
        1 - 2 * subleadingAngle l a := by
    simp only [pairCos, opposite_total m hm, rest_at_rest m hm, hlead₁, hlead₂, nullVec,
      direction_opposite_first m hm, subleadingAngle]
    rw [real_inner_comm a.val l.val]
    ring
  have hsc : ¬ (allScalar (fun _ : Fin 2 => sc) ∧ allScalar ![.inl i, .inl j]) := by
    intro h
    simpa [sc] using h.2 0
  have hmix : ¬ (full ∧ mixedPair (fun _ : Fin 2 => sc) ∧ mixedPair ![.inl i, .inl j]) := by
    simp [mixedPair]
  have hkernel :
      pairKernel A c full (opposite m a.val) (opposite m l.val) (fun _ => sc) ![.inl i, .inl j] =
        treeEntry c (opposite m a.val) (opposite m l.val) (fun _ => sc) ![.inl i, .inl j] / 2 *
          (subleadingTensorWeight A ξ (subleadingAngle l a) : ℂ) := by
    simp only [subleadingTensorWeight, ite_eq_left hr, pairKernel, hscale, hcos,
      ite_eq_right hsc, ite_eq_right hmix, add_zero, pairChargeMultiplier]
  rw [hkernel, opposite_eq_smul_unit m a, opposite_eq_smul_unit m l, treeEntry_dilate c m hm,
    hmsq, subleadingTensorBorn]
  simp only [Complex.real_smul, Complex.ofReal_mul]
  ring

theorem measurable_subleadingTensorWeight (A : CollisionData) {ξ : ℝ} (hξ : 0 < ξ) :
    Measurable (subleadingTensorWeight A ξ) := by
  let U := (Ioi (0 : ℝ)).piecewise A.u (fun _ => 0)
  have hU : Measurable U :=
    A.positive.2.2.2.1.measurable_piecewise continuous_const.continuousOn measurableSet_Ioi
  let d (r : ℝ) := r * (1 - r)
  let w (r : ℝ) := ξ * Real.sqrt (1 - d r)
  let v (r : ℝ) := d r / (1 - d r) ^ (3 / 2 : ℝ)
  let y (r : ℝ) := hStar * w r
  let z (r : ℝ) := 4 * w r / v r
  let α (r : ℝ) := A.zeta (w r / A.edge)
  let Q (r : ℝ) := if w r ≤ A.edge then edgeQ A.χ (w r) (v r) else 0
  have hw : Measurable w := by unfold w d; fun_prop
  have hv : Measurable v := by unfold v d; fun_prop
  have hy : Measurable y := measurable_const.mul hw
  have hz : Measurable z := (measurable_const.mul hw).div hv
  have hα : Measurable α :=
    measurable_const.sub ((A.smooth 0).continuous.measurable.comp (measurable_const.mul (hw.div_const A.edge)))
  have hQ : Measurable Q :=
    ((measurable_edgeQ A).comp (hw.prodMk hv)).ite
      (measurableSet_le hw measurable_const) measurable_const
  let f (r : ℝ) := α r * Q r * (U (y r) / y r) + (1 - α r) * (U (z r) / z r)
  have hf : Measurable f :=
    ((hα.mul hQ).mul ((hU.comp hy).div hy)).add
      ((measurable_const.sub hα).mul ((hU.comp hz).div hz))
  have he : subleadingTensorWeight A ξ = (Ioo (0 : ℝ) 1).piecewise f (fun _ => 0) := by
    funext r
    by_cases hr : r ∈ Ioo (0 : ℝ) 1
    · obtain ⟨_, hy', hz'⟩ := subleadingTensorWeight_args_pos hξ hr
      change 0 < y r at hy'
      change 0 < z r at hz'
      rw [subleadingTensorWeight_apply hr, piecewise_eq_of_mem _ _ _ hr]
      simp [f, U, hy', hz', α, Q, y, z, w, v, d]
    · rw [subleadingTensorWeight, ite_eq_right hr, piecewise_eq_of_notMem _ _ _ hr]
  rw [he]
  exact hf.piecewise measurableSet_Ioo measurable_const

private theorem subleadingTensorWeight_uRatio_bound (A : CollisionData) :
    ∃ B ≥ (0 : ℝ), ∀ s > 0, |A.u s / s| ≤ B := by
  obtain ⟨U, hU, hu⟩ := positive_u_bound A
  have hnear : ∀ᶠ s in 𝓝[>] (0 : ℝ), A.u s / s < 2 :=
    A.positive.2.2.2.2.1.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  obtain ⟨ε, hε, hεsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hnear
  refine ⟨max 2 (U / ε), (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _), fun s hs => ?_⟩
  by_cases h : s ≤ ε
  · rw [abs_of_pos (div_pos (A.positive.2.2.1 s hs) hs)]
    exact (hεsmall ⟨hs, h⟩).le.trans (le_max_left _ _)
  rw [abs_div, abs_of_pos hs]
  exact ((div_le_div_of_nonneg_right (hu s hs) hs.le).trans
    (div_le_div_of_nonneg_left hU hε (le_of_not_ge h))).trans (le_max_right _ _)

/-- The charge multiplier is bounded at all positive masses and regular
angles by one constant depending only on the collision data. -/
theorem subleadingTensorWeight_bound (A : CollisionData) :
    ∃ C ≥ (0 : ℝ), ∀ ξ > 0, ∀ r ∈ Ioo 0 1, |subleadingTensorWeight A ξ r| ≤ C := by
  obtain ⟨B, hB, hratio⟩ := subleadingTensorWeight_uRatio_bound A
  refine ⟨B, hB, fun ξ hξ r hr => ?_⟩
  let d := r * (1 - r)
  let w := ξ * Real.sqrt (1 - d)
  let v := d / (1 - d) ^ (3 / 2 : ℝ)
  let y := hStar * w
  let z := 4 * w / v
  let α := A.zeta (w / A.edge)
  let Q := if w ≤ A.edge then edgeQ A.χ w v else 0
  have hformula : subleadingTensorWeight A ξ r = α * Q * (A.u y / y) + (1 - α) * (A.u z / z) :=
    subleadingTensorWeight_apply hr
  have ⟨hw, hy, hz⟩ := subleadingTensorWeight_args_pos hξ hr
  obtain ⟨hχ₀, hχ₁⟩ := step_bounds A (2 * (w / A.edge))
  have hα₀ : 0 ≤ α := sub_nonneg.mpr hχ₁
  have hα₁ : α ≤ 1 := sub_le_self _ hχ₀
  have hQ : |Q| ≤ 1 := by
    by_cases he : w ≤ A.edge
    · simpa only [Q, ite_eq_left he] using edgeQ_bound A ⟨hw, he⟩ v
    · simp [Q, he]
  calc
    |subleadingTensorWeight A ξ r| ≤
        α * (|Q| * |A.u y / y|) + (1 - α) * |A.u z / z| := by
      rw [hformula, mul_assoc]
      simpa only [abs_mul, abs_of_nonneg hα₀, abs_of_nonneg (sub_nonneg.mpr hα₁)]
        using abs_add_le (α * (Q * (A.u y / y))) ((1 - α) * (A.u z / z))
    _ ≤ α * (1 * B) + (1 - α) * B := by
      exact add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul hQ (hratio y hy) (abs_nonneg _) zero_le_one) hα₀)
        (mul_le_mul_of_nonneg_left (hratio z hz) (sub_nonneg.mpr hα₁))
    _ = B := by ring

theorem tendsto_subleadingTensorWeight_one (A : CollisionData) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    Tendsto (fun ξ => subleadingTensorWeight A ξ r) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hb : 1 - 2 * r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  simpa only [subleadingTensorWeight, ite_eq_left hr] using tendsto_pairChargeMultiplier_one A hb

/-- The same squared-error price applies to every fixed incoming angle and
tends to zero at small positive mass. -/
theorem exists_subleadingTensorWeight_error (A : CollisionData) :
    ∃ L : ℝ → ℝ, (∀ ξ > 0, 0 ≤ L ξ) ∧ Tendsto L (𝓝[>] 0) (𝓝 0) ∧
      ∀ ξ > 0, ∀ a : Angle,
        (∫ l, |subleadingTensorWeight A ξ (subleadingAngle l a) - 1| ^ 2 ∂phaseTwo) ≤ L ξ := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let f (ξ r : ℝ) := |subleadingTensorWeight A ξ r - 1| ^ 2
  let k : ℝ := 1 / (8 * Real.pi)
  have hk : 0 ≤ k := by unfold k; positivity
  let L (ξ : ℝ) := k * (∫ r, f ξ r ∂μ)
  let : IsFiniteMeasure μ := by
    rw [show μ = volume.restrict (Ioo (0 : ℝ) 1) from rfl, isFiniteMeasure_restrict, Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hf {ξ : ℝ} (hξ : 0 < ξ) : Measurable (f ξ) :=
    (((measurable_subleadingTensorWeight A hξ).sub_const 1).abs).pow_const 2
  have hμ : ∀ᵐ r ∂μ, r ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  obtain ⟨C, hC, hbound⟩ := subleadingTensorWeight_bound A
  have hlim : Tendsto (fun ξ => ∫ r, f ξ r ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    suffices h : Tendsto (fun ξ => ∫ r, f ξ r ∂μ) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) by
      simpa only [integral_zero] using h
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (C + 1) ^ 2)
    · exact eventually_mem_nhdsWithin.mono fun _ hξ => (hf hξ).aestronglyMeasurable
    · filter_upwards [eventually_mem_nhdsWithin] with ξ hξ
      filter_upwards [hμ] with r hr
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (abs_nonneg _)
      calc
        |subleadingTensorWeight A ξ r - 1| ≤ |subleadingTensorWeight A ξ r| + |(1 : ℝ)| :=
          by simpa only [sub_eq_add_neg, abs_neg] using
            abs_add_le (subleadingTensorWeight A ξ r) (-1)
        _ ≤ C + 1 := by rw [abs_one]; exact add_le_add (hbound ξ hξ r hr) le_rfl
    · exact integrable_const _
    · filter_upwards [hμ] with r hr
      simpa only [f, sub_self, abs_zero, zero_pow (by decide : 2 ≠ 0)] using
        (((tendsto_subleadingTensorWeight_one A hr).sub (tendsto_const_nhds (x := (1 : ℝ)))).abs).pow 2
  refine ⟨L, fun ξ _ => mul_nonneg hk (integral_nonneg fun _ => sq_nonneg _),
    by simpa only [L, mul_zero] using hlim.const_mul k, fun ξ hξ a => ?_⟩
  have hangle (l : Angle) : subleadingAngle l a = subleadingAngle a l := by
    unfold subleadingAngle
    rw [real_inner_comm]
  simp only [hangle]
  have hmap := integral_map (μ := phaseTwo) (f := f ξ)
    (subleadingAngle_measurable a).aemeasurable (hf hξ).aestronglyMeasurable
  rw [subleadingAngle_map, integral_smul_measure, ENNReal.toReal_ofReal hk, smul_eq_mul] at hmap
  exact hmap.symm.le

end QG.Scalar.Scattering
