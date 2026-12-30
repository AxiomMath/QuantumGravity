import QG.Scalar.Scattering.Collision.Angular.SubleadingElastic
import QG.Scalar.Scattering.Collision.Angular.SubleadingScalarBounds
import QG.Scalar.Scattering.Collision.Generators.OrdinaryCeilingChoice

/-! The scalar elastic series for the exact angular row. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel
open private tendsto_rpow_log_pow from QG.Scalar.Scattering.Collision.Generators.OrdinaryCeilingChoice

/-- The unnormalized scalar angular row as a complex kernel, with output first. -/
def subleadingElasticRow (c : Constants) (A : CollisionData) (ξ : ℝ) (b a : Angle) : ℂ :=
  angularSS c A ξ (subleadingAngle b a)

private theorem elasticRow_angle_mem (a b : Angle) :
    subleadingAngle a b ∈ Icc (0 : ℝ) 1 := by
  have hn (u : Angle) : ‖u.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using u.property
  have h : |⟪a.val,b.val⟫_ℝ| ≤ 1 := by
    simpa only [hn, mul_one] using abs_real_inner_le_norm a.val b.val
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  unfold subleadingAngle
  exact ⟨by linarith, by linarith⟩

theorem subleadingElasticRow_measurable (c : Constants) (A : CollisionData) (ξ : ℝ) :
    Measurable (uncurry (subleadingElasticRow c A ξ)) := by
  let n (r : ℝ) := (1-2*r) • axis 2 + Real.sqrt (4*r*(1-r)) • axis 0
  let m := c.mass * Real.sqrt ξ
  let e (z : Angle × Angle) := (opposite m (axis 2), opposite m (n (subleadingAngle z.1 z.2)))
  have he : Continuous e := by unfold e n opposite subleadingAngle; fun_prop
  have h := (measurable_pairKernel A c true (fun _ => sc) (fun _ => sc)).comp he.measurable
  exact Complex.continuous_ofReal.measurable.comp (Complex.continuous_re.measurable.comp h)

private theorem elasticRow_norm_eq (c : Constants) (A : CollisionData)
    {ξ : ℝ} (hξ : 0 < ξ) (b a : Angle) :
    ‖subleadingElasticRow c A ξ b a‖ =
      (4*Real.pi*ξ)*|subleadingRow c A ξ (subleadingAngle b a)| := by
  have hp : 0 < 4*Real.pi*ξ := by positivity
  rw [subleadingElasticRow, Complex.norm_real, Real.norm_eq_abs, subleadingRow, abs_div,
    abs_of_pos hp]
  field_simp [hp.ne']

theorem subleadingElasticRow_bounded (c : Constants) (A : CollisionData) {ξ : ℝ}
    (hξ : 0 < ξ) :
    ∃ B ≥ (0 : ℝ), ∀ b a, ‖subleadingElasticRow c A ξ b a‖ ≤ B := by
  obtain ⟨B, hB, h⟩ := subleadingRow_bounded c A hξ
  refine ⟨(4*Real.pi*ξ)*B, by positivity, fun b a => ?_⟩
  rw [elasticRow_norm_eq c A hξ]
  exact mul_le_mul_of_nonneg_left (h _ (elasticRow_angle_mem b a)) (by positivity)

theorem subleadingElasticRow_comm (c : Constants) (A : CollisionData) (ξ : ℝ) (b a : Angle) :
    subleadingElasticRow c A ξ b a = subleadingElasticRow c A ξ a b := by
  unfold subleadingElasticRow subleadingAngle
  rw [real_inner_comm b.val a.val]

theorem subleadingElasticRow_antipode_left (c : Constants) (A : CollisionData)
    {ξ : ℝ} (hξ : 0 < ξ) (b a : Angle) :
    subleadingElasticRow c A ξ (angleIsometry (LinearIsometryEquiv.neg ℝ) b) a =
      subleadingElasticRow c A ξ b a := by
  have h : subleadingAngle (angleIsometry (LinearIsometryEquiv.neg ℝ) b) a =
      1-subleadingAngle b a := by
    change (1-⟪-b.val,a.val⟫_ℝ)/2 = 1-(1-⟪b.val,a.val⟫_ℝ)/2
    rw [inner_neg_left]
    ring
  unfold subleadingElasticRow
  rw [h, angularSS_exchange c A hξ (elasticRow_angle_mem b a)]

theorem subleadingElasticRow_antipode_right (c : Constants) (A : CollisionData)
    {ξ : ℝ} (hξ : 0 < ξ) (b a : Angle) :
    subleadingElasticRow c A ξ b (angleIsometry (LinearIsometryEquiv.neg ℝ) a) =
      subleadingElasticRow c A ξ b a := by
  rw [subleadingElasticRow_comm c A ξ b, subleadingElasticRow_antipode_left c A hξ,
    subleadingElasticRow_comm c A ξ a b]

/-- A common small-scale bound for the rows, columns and angularly weighted
entries of the exact scalar kernel. -/
theorem subleadingElasticRow_small_bounds (c : Constants) (A : CollisionData) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ),
      let R := subleadingElasticRow c A (t^8)
      let L := C*t^8*(1+|Real.log t|)^6
      (∀ b, (∫ l, ‖R b l‖ ∂phaseTwo) ≤ L) ∧
      (∀ a, (∫ l, ‖R l a‖ ∂phaseTwo) ≤ L) ∧
      (∀ b a, subleadingAngle b a * (1-subleadingAngle b a) * ‖R b a‖ ≤ L) := by
  obtain ⟨C₁, hC₁, hRow⟩ := subleadingRow_angular_integrable c A
  obtain ⟨C₂, hC₂, hWeighted⟩ := subleadingRow_weighted c A
  let C := C₁/2 + 4*Real.pi*C₂
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin, hRow, hWeighted] with t ht hRow hWeighted
  intro R L
  have htPos : 0 < t := ht
  have hξ : 0 < t^8 := pow_pos htPos 8
  let J := 1+|Real.log t|
  have hRow' (b : Angle) : (∫ l, ‖R b l‖ ∂phaseTwo) ≤ L := by
    have h := (hRow b).2
    dsimp only at h
    calc
      _ = (4*Real.pi*t^8)*(∫ l, |subleadingRow c A (t^8) (subleadingAngle b l)| ∂phaseTwo) := by
        dsimp only [R]
        simp_rw [elasticRow_norm_eq c A hξ b]
        rw [integral_const_mul]
      _ = (t^8/2)*(8*Real.pi*
          (∫ l, |subleadingRow c A (t^8) (subleadingAngle b l)| ∂phaseTwo)) := by ring
      _ ≤ (t^8/2)*(C₁*J^6) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = (C₁/2)*t^8*J^6 := by ring
      _ ≤ L := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hξ.le) (by positivity)
  refine ⟨hRow', fun a => ?_, fun b a => ?_⟩
  · dsimp only [R]
    simp_rw [subleadingElasticRow_comm c A (t^8) _ a]
    exact hRow' a
  · let r := subleadingAngle b a
    change r*(1-r)*‖subleadingElasticRow c A (t^8) b a‖ ≤ L
    rw [elasticRow_norm_eq c A hξ]
    calc
      _ = (4*Real.pi*t^8)*(r*(1-r)*|subleadingRow c A (t^8) r|) := by ring
      _ ≤ (4*Real.pi*t^8)*(C₂*J^6) :=
        mul_le_mul_of_nonneg_left (hWeighted r (elasticRow_angle_mem b a)) (by positivity)
      _ = (4*Real.pi*C₂)*t^8*J^6 := by ring
      _ ≤ L := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hξ.le) (by positivity)

private theorem elasticRow_log_limit (n : ℕ) :
    Tendsto (fun t : ℝ => t^8*(1+|Real.log t|)^n) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun t : ℝ => t ^ (31/4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (31/4 : ℝ) (.inr (by norm_num))).continuousWithinAt
      (s := Ioi 0)
    simpa only [ContinuousWithinAt, Real.zero_rpow (by norm_num : (31/4 : ℝ) ≠ 0)] using h
  have h := hpow.mul (tendsto_rpow_log_pow n)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  rw [Real.log_div one_ne_zero ht.1.ne', Real.log_one, zero_sub,
    abs_of_nonpos (Real.log_nonpos ht.1.le ht.2), ← mul_assoc, ← Real.rpow_add ht.1,
    show (31/4 : ℝ)+(1/4) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- On a compact angular interior, the terms beyond one integration are
uniformly little-o of the square of the physical scale. -/
theorem subleadingElasticRow_remainder (c : Constants) (A : CollisionData)
    (K : Set ℝ) (hK : IsCompact K) (hk : K ⊆ Ioo 0 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ b a : Angle,
      subleadingAngle b a ∈ K →
      let R := subleadingElasticRow c A (t^8)
      ‖subleadingElasticSeries R b a - R b a - (Complex.I/2)*subleadingElasticPower R 1 b a‖ <
        ε*(t^8)^2 := by
  intro ε hε
  by_cases hne : K.Nonempty
  · have hcont : Continuous (fun r : ℝ => r*(1-r)) := by fun_prop
    obtain ⟨r₀, hr₀, hMin⟩ := hK.exists_isMinOn hne hcont.continuousOn
    let D := r₀*(1-r₀)
    have hD : 0 < D := mul_pos (hk hr₀).1 (sub_pos.mpr (hk hr₀).2)
    obtain ⟨C, hC, hBound⟩ := subleadingElasticRow_small_bounds c A
    have hSmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), C*t^8*(1+|Real.log t|)^6 < 1/8 := by
      have h := (elasticRow_log_limit 6).const_mul C
      rw [mul_zero] at h
      simpa only [mul_assoc] using h.eventually_lt_const (by norm_num : (0 : ℝ) < 1/8)
    have hError : ∀ᶠ t in 𝓝[>] (0 : ℝ), (24*C^3)*(t^8*(1+|Real.log t|)^18) < ε*D := by
      have h := (elasticRow_log_limit 18).const_mul (24*C^3)
      rw [mul_zero] at h
      exact h.eventually_lt_const (mul_pos hε hD)
    filter_upwards [eventually_mem_nhdsWithin, hBound, hSmall, hError]
      with t ht hBound hSmall hError
    intro b a hab R
    let L := C*t^8*(1+|Real.log t|)^6
    have htPos : 0 < t := ht
    have hξ : 0 < t^8 := pow_pos htPos 8
    obtain ⟨B, _, hB⟩ := subleadingElasticRow_bounded c A hξ
    obtain ⟨hRow, hCol, hWeighted⟩ := hBound
    have hL : 0 ≤ L := by dsimp only [L]; positivity
    have hrem := subleadingElasticSeries_remainder (subleadingElasticRow_measurable c A (t^8))
      hB hL hRow hCol hWeighted hSmall.le b a
    let N := ‖subleadingElasticSeries R b a - R b a - (Complex.I/2)*subleadingElasticPower R 1 b a‖
    have hND : D*N < D*(ε*(t^8)^2) := calc
      _ ≤ (subleadingAngle b a * (1-subleadingAngle b a))*N :=
        mul_le_mul_of_nonneg_right (hMin hab) (norm_nonneg _)
      _ ≤ 24*L^3 := hrem
      _ = ((24*C^3)*(t^8*(1+|Real.log t|)^18))*(t^8)^2 := by dsimp only [L]; ring
      _ < (ε*D)*(t^8)^2 := mul_lt_mul_of_pos_right hError (by positivity)
      _ = _ := by ring
    exact lt_of_mul_lt_mul_left hND hD.le
  · exact Eventually.of_forall fun _ b a hab => (hne ⟨subleadingAngle b a, hab⟩).elim

end QG.Scalar.Scattering
