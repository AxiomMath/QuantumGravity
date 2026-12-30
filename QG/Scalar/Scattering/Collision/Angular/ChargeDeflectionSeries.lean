import QG.Scalar.Scattering.Collision.Angular.ChargeDeflectionMass

/-! Difference estimates for the deflection-weighted angular exponential. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- Entry, Schur and angular weighted entry bounds on one kernel. -/
structure AngularEntryControl (B : AngularKernel) (R S W : ℝ) : Prop where
  meas : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j)
  entry : ∀ v u i j, ‖B v u i j‖ ≤ R
  row : ∀ v i j, (∫ u, ‖B v u i j‖ ∂phaseTwo) ≤ S
  col : ∀ u i j, (∫ v, ‖B v u i j‖ ∂phaseTwo) ≤ S
  weight : ∀ v u i j, (1 - ⟪v.val,u.val⟫_ℝ) * ‖B v u i j‖ ≤ W

/-- The entrywise difference of two angular kernels. -/
def angularSub (B D : AngularKernel) : AngularKernel :=
  fun v u i j => B v u i j - D v u i j

private theorem integrable_mulSum {B D : AngularKernel} {R S : ℝ}
    (hB : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (hD : ∀ i j, Measurable (fun z : Angle × Angle => D z.1 z.2 i j))
    (b : ∀ v u i j, ‖B v u i j‖ ≤ R) (d : ∀ v u i j, ‖D v u i j‖ ≤ S)
    (v u : Angle) (i j : Hel) :
    Integrable (fun n => ∑ k, B v n i k * D n u k j) phaseTwo := by
  refine integrable_finsetSum _ fun k _ => ?_
  have h₁ := (hB i k).comp (measurable_const.prodMk measurable_id : Measurable fun n => (v, n))
  have h₂ := (hD k j).comp (measurable_id.prodMk measurable_const : Measurable fun n => (n, u))
  refine Integrable.of_bound (h₁.mul h₂).aestronglyMeasurable (R * S) (Eventually.of_forall fun n => ?_)
  rw [norm_mul]
  exact mul_le_mul (b _ _ _ _) (d _ _ _ _) (norm_nonneg _) ((norm_nonneg _).trans (b v n i k))

private theorem angularPower_sub_succ {B D : AngularKernel} {R₁ R₂ : ℝ}
    (hB : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (hD : ∀ i j, Measurable (fun z : Angle × Angle => D z.1 z.2 i j))
    (b : ∀ v u i j, ‖B v u i j‖ ≤ R₁) (d : ∀ v u i j, ‖D v u i j‖ ≤ R₂)
    (n : ℕ) (v u : Angle) (i j : Hel) :
    angularSub (angularPower B (n+1)) (angularPower D (n+1)) v u i j =
      angularMul (angularSub B D) (angularPower D n) v u i j +
      angularMul B (angularSub (angularPower B n) (angularPower D n)) v u i j := by
  have hd₁ := measurable_angularPower hD n
  have hb₁ := measurable_angularPower hB n
  have hd₂ := norm_angularPower_le d n
  have hb₂ := norm_angularPower_le b n
  have iss := integrable_mulSum hB hb₁ b hb₂ v u i j
  have itt := integrable_mulSum hD hd₁ d hd₂ v u i j
  have ist := integrable_mulSum hB hd₁ b hd₂ v u i j
  simp only [angularSub, angularPower, angularMul, sub_mul, mul_sub, Finset.sum_sub_distrib,
    integral_sub iss ist, integral_sub ist itt]
  ring

private theorem angularPower_column_control {B : AngularKernel} {R S W : ℝ}
    (hB : AngularEntryControl B R S W) (hS : 0 ≤ S) (n : ℕ) :
    ∀ u i j, (∫ v, ‖angularPower B n v u i j‖ ∂phaseTwo) ≤ S * (36 * S) ^ n := by
  induction n with
  | zero => simpa only [angularPower, pow_zero, mul_one] using hB.col
  | succ n ih =>
    intro u i j
    rw [angularPower]
    refine (angularMul_column_le hB.meas (measurable_angularPower hB.meas n) hB.entry
      (norm_angularPower_le hB.entry n) hB.col ih hS u i j).trans ?_
    calc
      _ ≤ 36 * (S * (S * (36 * S) ^ n)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by rw [pow_succ]; ring

private theorem angularPower_weight_control {B : AngularKernel} {R S W : ℝ}
    (hB : AngularEntryControl B R S W) (hS : 0 ≤ S) (hW : 0 ≤ W) (n : ℕ) :
    ∀ v u i j, (1 - ⟪v.val,u.val⟫_ℝ) * ‖angularPower B n v u i j‖ ≤ W * (36 * S) ^ n := by
  induction n with
  | zero => simpa only [angularPower, pow_zero, mul_one] using hB.weight
  | succ n ih =>
    intro v u i j
    rw [angularPower]
    refine (angularMul_weighted_le hB.meas (measurable_angularPower hB.meas n) hB.entry
      (norm_angularPower_le hB.entry n) hB.row (angularPower_column_control hB hS n)
      hB.weight ih hW (by positivity) v u i j).trans_eq ?_
    rw [pow_succ]
    ring

private theorem angularPower_sub_control {B D : AngularKernel} {R S W δ : ℝ}
    (hB : AngularEntryControl B R S W) (hD : AngularEntryControl D R S W)
    (hΔ : AngularEntryControl (angularSub B D) (R*δ) (S*δ) (W*δ))
    (hS : 0 ≤ S) (hW : 0 ≤ W) (hδ : 0 ≤ δ) (n : ℕ) :
    let E := angularSub (angularPower B n) (angularPower D n)
    (∀ u i j, (∫ v, ‖E v u i j‖ ∂phaseTwo) ≤ (n+1 : ℝ) * (S*δ) * (36*S)^n) ∧
    (∀ v u i j, (1 - ⟪v.val,u.val⟫_ℝ) * ‖E v u i j‖ ≤ (n+1 : ℝ) * (W*δ) * (36*S)^n) := by
  induction n with
  | zero =>
    exact ⟨by simpa only [angularPower, Nat.cast_zero, zero_add, one_mul, pow_zero, mul_one] using hΔ.col,
      by simpa only [angularPower, Nat.cast_zero, zero_add, one_mul, pow_zero, mul_one] using hΔ.weight⟩
  | succ n ih =>
    let E := angularSub (angularPower B n) (angularPower D n)
    let F := angularMul (angularSub B D) (angularPower D n)
    let G := angularMul B E
    have hE (i j : Hel) : Measurable (fun z : Angle × Angle => E z.1 z.2 i j) :=
      (measurable_angularPower hB.meas n i j).sub (measurable_angularPower hD.meas n i j)
    let Rn := R * (9 * phaseTwo.real Set.univ * R) ^ n
    have hR (v u : Angle) (i j : Hel) : ‖E v u i j‖ ≤ Rn + Rn :=
      (norm_sub_le _ _).trans (add_le_add (norm_angularPower_le hB.entry n v u i j)
        (norm_angularPower_le hD.entry n v u i j))
    have hcolF := angularMul_column_le hΔ.meas (measurable_angularPower hD.meas n)
      hΔ.entry (norm_angularPower_le hD.entry n) hΔ.col (angularPower_column_control hD hS n)
      (mul_nonneg hS hδ)
    have hcolG := angularMul_column_le hB.meas hE hB.entry hR hB.col ih.1 hS
    have hweightF := angularMul_weighted_le hΔ.meas (measurable_angularPower hD.meas n)
      hΔ.entry (norm_angularPower_le hD.entry n) hΔ.row (angularPower_column_control hD hS n)
      hΔ.weight (angularPower_weight_control hD hS hW n) (mul_nonneg hW hδ) (by positivity)
    have hweightG := angularMul_weighted_le hB.meas hE hB.entry hR hB.row ih.1
      hB.weight ih.2 hW (by positivity)
    have hsplit := angularPower_sub_succ hB.meas hD.meas hB.entry hD.entry n
    constructor
    · intro u i j
      have hf := integrable_angularSlice_norm
        (measurable_angularMul hΔ.meas (measurable_angularPower hD.meas n))
        (norm_angularMul_le hΔ.entry (norm_angularPower_le hD.entry n))
        (measurable_id.prodMk measurable_const) i j (f := fun v => (v,u))
      have hg := integrable_angularSlice_norm (measurable_angularMul hB.meas hE)
        (norm_angularMul_le hB.entry hR) (measurable_id.prodMk measurable_const) i j (f := fun v => (v,u))
      have hsum : Integrable (fun v => ‖F v u i j‖ + ‖G v u i j‖) phaseTwo := hf.add hg
      have hdiff (v : Angle) :
          ‖angularSub (angularPower B (n+1)) (angularPower D (n+1)) v u i j‖ ≤
            ‖F v u i j‖ + ‖G v u i j‖ := by
        rw [hsplit]
        exact norm_add_le _ _
      have hmeas := ((measurable_angularPower hB.meas (n+1) i j).sub
        (measurable_angularPower hD.meas (n+1) i j)).comp
          (measurable_id.prodMk measurable_const : Measurable fun v => (v,u))
      have he : Integrable (fun v => ‖angularSub (angularPower B (n+1))
          (angularPower D (n+1)) v u i j‖) phaseTwo :=
        hsum.mono' hmeas.norm.aestronglyMeasurable (Eventually.of_forall fun v => by
          rw [norm_norm]
          exact hdiff v)
      calc
        _ ≤ ∫ v, ‖F v u i j‖ + ‖G v u i j‖ ∂phaseTwo := integral_mono he hsum hdiff
        _ ≤ 9 * (S*δ * (S * (36*S)^n)) + 9 * (S * ((n+1 : ℝ) * (S*δ) * (36*S)^n)) := by
          rw [integral_add hf hg]
          exact add_le_add (hcolF u i j) (hcolG u i j)
        _ ≤ 36 * (S*δ * (S * (36*S)^n)) + 36 * (S * ((n+1 : ℝ) * (S*δ) * (36*S)^n)) :=
          add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
            (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        _ = _ := by push_cast; rw [pow_succ]; ring
    · intro v u i j
      have hw := (angularWeight_bounds v u).1
      rw [hsplit]
      calc
        _ ≤ (1 - ⟪v.val,u.val⟫_ℝ) * (‖F v u i j‖ + ‖G v u i j‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hw
        _ ≤ 18 * ((W*δ) * (S * (36*S)^n) + (W * (36*S)^n) * (S*δ)) +
            18 * (W * ((n+1 : ℝ) * (S*δ) * (36*S)^n) +
              ((n+1 : ℝ) * (W*δ) * (36*S)^n) * S) := by
          rw [mul_add]
          exact add_le_add (hweightF v u i j) (hweightG v u i j)
        _ = _ := by push_cast; rw [pow_succ]; ring

theorem angularSeries_sub_weight_le {B D : AngularKernel} {R S W δ : ℝ}
    (hB : AngularEntryControl B R S W) (hD : AngularEntryControl D R S W)
    (hΔ : AngularEntryControl (angularSub B D) (R*δ) (S*δ) (W*δ))
    (hS : 0 ≤ S) (hW : 0 ≤ W) (hδ : 0 ≤ δ) (v u : Angle) (i j : Hel) :
    (1 - ⟪v.val,u.val⟫_ℝ) * ‖angularSub (angularSeries B) (angularSeries D) v u i j‖ ≤
      (W * δ) * Real.exp (36 * S) := by
  let w := 1 - ⟪v.val,u.val⟫_ℝ
  have hw : 0 ≤ w := (angularWeight_bounds v u).1
  let a (K : AngularKernel) (n : ℕ) :=
    Complex.I ^ (n + 1) * angularPower K n v u i j / (n + 1).factorial
  have ha : ∀ K : AngularKernel, (∀ v u i j, ‖K v u i j‖ ≤ R) → Summable (a K) :=
    fun K h => (summable_norm_angularSeries ⟨R, h⟩ v u i j).of_norm
  have hs : HasSum (fun n : ℕ => (W * δ) * ((36 * S) ^ n / n.factorial))
      ((W * δ) * Real.exp (36 * S)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (36*S)).mul_left _
  change w * ‖(∑' n, a B n) - (∑' n, a D n)‖ ≤ _
  rw [← (ha B hB.entry).tsum_sub (ha D hD.entry), ← Real.norm_of_nonneg hw,
    ← Complex.norm_real, ← norm_mul, ← tsum_mul_left]
  refine tsum_of_norm_bounded hs fun n => ?_
  have hterm :
      a B n - a D n = Complex.I ^ (n+1) *
        angularSub (angularPower B n) (angularPower D n) v u i j / (n+1).factorial := by
    dsimp only [a, angularSub]
    ring
  rw [hterm]
  simp only [norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow, one_mul,
    Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hw]
  rw [← mul_div_assoc]
  have hbound := (angularPower_sub_control hB hD hΔ hS hW hδ n).2 v u i j
  have hfac : ((n+1).factorial : ℝ) = (n+1 : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hnp : 0 < (n : ℝ) + 1 := by positivity
  have hf : 0 < (n.factorial : ℝ) := by positivity
  refine (div_le_div_of_nonneg_right hbound (by positivity)).trans_eq ?_
  rw [hfac]
  field_simp [hnp.ne', hf.ne']


end QG.Scalar.Scattering
