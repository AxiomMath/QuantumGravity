import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PackedShapeDigits
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The normalized dilation of a fixed shape packet in the original
41-dimensional sup norm and Lebesgue measure. -/

noncomputable section

open MeasureTheory Set
open QG.ScalarModel.BH (r)
open QG.ScalarModel.BH.IdleLaw (Shape41)

namespace QG.Scalar.Microscopic.PhysicalShapeDilation

/-- The same normalized real unit bump is the source of every dilation. -/
def reference : PackedShapeDigits.Packet ℝ (Metric.closedBall (0 : Shape41) 1) :=
  PackedShapeDigits.realBump 0 1 (by norm_num)

private theorem reference_support : Function.support reference.wave = Metric.ball (0 : Shape41) 1 := by
  let b : ContDiffBump (0 : Shape41) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let a : ℝ := Real.sqrt (∫ y, b y ^ 2)
  have href (y : Shape41) : reference.wave y = b y / a := rfl
  have ha : a ≠ 0 := by
    intro h
    have hz : reference.wave = 0 := funext fun y => by simp [href, h]
    have hu := reference.unit
    rw [hz] at hu
    simp at hu
  change Function.support reference.wave = Metric.ball 0 b.rOut
  rw [← b.support_eq]
  ext y
  change b y / a ≠ 0 ↔ b y ≠ 0
  rw [div_ne_zero_iff, and_iff_left ha]

/-- Inverse square root of the Jacobian of the shape dilation. -/
def normalization (ρ : ℝ) : ℝ := (Real.sqrt (ρ ^ 41))⁻¹

private theorem normalization_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < normalization ρ := by
  unfold normalization
  positivity

private theorem normalization_sq {ρ : ℝ} (hρ : 0 < ρ) : normalization ρ ^ 2 = (ρ ^ 41)⁻¹ := by
  rw [normalization, inv_pow, Real.sq_sqrt (pow_nonneg hρ.le _)]

/-- The translated and normalized rescaling of `reference`. -/
def wave (x : Shape41) (ρ : ℝ) (y : Shape41) : ℝ :=
  normalization ρ * reference.wave (ρ⁻¹ • (y - x))

private theorem pull_smooth (x : Shape41) (ρ : ℝ) (k : ℕ) :
    ContDiff ℝ k (fun y => reference.wave (ρ⁻¹ • (y - x))) :=
  (reference.smooth k).comp ((contDiff_id.sub contDiff_const).const_smul _)

private theorem wave_smooth (x : Shape41) (ρ : ℝ) (k : ℕ) : ContDiff ℝ k (wave x ρ) :=
  contDiff_const.mul (pull_smooth x ρ k)

/-- The nonzero set uses the exact open ball of the specified centre and radius. -/
theorem wave_support (x : Shape41) {ρ : ℝ} (hρ : 0 < ρ) :
    Function.support (wave x ρ) = Metric.ball x ρ := by
  ext y
  change normalization ρ * reference.wave (ρ⁻¹ • (y - x)) ≠ 0 ↔ y ∈ Metric.ball x ρ
  rw [mul_ne_zero_iff, and_iff_right (normalization_pos hρ).ne']
  change ρ⁻¹ • (y - x) ∈ Function.support reference.wave ↔ y ∈ Metric.ball x ρ
  rw [reference_support, Metric.mem_ball, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), inv_mul_lt_iff₀ hρ, mul_one, Metric.mem_ball,
    dist_eq_norm]

/-- The topological support is the whole closed ball in the shape sup norm. -/
theorem wave_tsupport (x : Shape41) {ρ : ℝ} (hρ : 0 < ρ) :
    tsupport (wave x ρ) = Metric.closedBall x ρ := by
  rw [tsupport, wave_support x hρ, closure_ball x hρ.ne']

/-- Change variables from the physical shape to the unit-scale shape using
Lebesgue translation invariance and the 41-dimensional Haar scaling law. -/
theorem integral_pullback (x : Shape41) {ρ : ℝ} (hρ : 0 < ρ) (g : Shape41 → ℝ) :
    (∫ y, g (ρ⁻¹ • (y - x))) = ρ ^ 41 * ∫ y, g y := by
  rw [integral_sub_right_eq_self (fun z => g (ρ⁻¹ • z)) x,
    Measure.integral_comp_inv_smul_of_nonneg volume g hρ.le, Module.finrank_pi,
    Fintype.card_fin, smul_eq_mul]

private theorem integral_normalized_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Shape41) {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ) (f : Shape41 → E) :
    (∫ y, ‖(normalization ρ * a) • f (ρ⁻¹ • (y - x))‖ ^ 2) = a ^ 2 * ∫ y, ‖f y‖ ^ 2 := by
  have hpoint (y : Shape41) : ‖(normalization ρ * a) • f (ρ⁻¹ • (y - x))‖ ^ 2 =
      (normalization ρ ^ 2 * a ^ 2) * ‖f (ρ⁻¹ • (y - x))‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow]
  simp_rw [hpoint]
  rw [integral_const_mul, integral_pullback x hρ (fun y => ‖f y‖ ^ 2), normalization_sq hρ]
  calc
    _ = ((ρ ^ 41)⁻¹ * ρ ^ 41) * (a ^ 2 * ∫ y, ‖f y‖ ^ 2) := by ring
    _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ hρ.ne'), one_mul]

/-- Exact (L^2) normalization on the physical shape measure. -/
theorem wave_unit (x : Shape41) {ρ : ℝ} (hρ : 0 < ρ) : (∫ y, ‖wave x ρ y‖ ^ 2) = 1 := by
  have h := integral_normalized_norm_sq x hρ 1 reference.wave
  simpa only [mul_one, one_pow, one_mul, smul_eq_mul, reference.unit, wave] using h

/-- The fixed-profile packet, in the form used by the signed shape grid. -/
def packet (x : Shape41) (ρ : ℝ) (hρ : 0 < ρ) :
    PackedShapeDigits.Packet ℝ (Metric.closedBall x ρ) :=
  ⟨wave x ρ, wave_smooth x ρ, by
    rw [HasCompactSupport, wave_tsupport x hρ]
    exact isCompact_closedBall _ _, (wave_tsupport x hρ).subset, wave_unit x hρ⟩

/-- Every Fréchet derivative picks up one inverse-radius factor per input,
besides the common volume normalization. -/
theorem wave_derivative (x : Shape41) (ρ : ℝ) (k : ℕ) (y : Shape41) :
    iteratedFDeriv ℝ k (wave x ρ) y =
      (normalization ρ * ρ⁻¹ ^ k) • iteratedFDeriv ℝ k reference.wave (ρ⁻¹ • (y - x)) := by
  change iteratedFDeriv ℝ k (fun z => normalization ρ • reference.wave (ρ⁻¹ • (z - x))) y = _
  rw [iteratedFDeriv_const_smul_apply' (pull_smooth x ρ k).contDiffAt,
    iteratedFDeriv_comp_sub (f := fun z => reference.wave (ρ⁻¹ • z)) k x y,
    congrFun (iteratedFDeriv_comp_const_smul ρ⁻¹ (reference.smooth k)) (y - x), smul_smul]

/-- Squared derivative norms are integrable for every fixed order on the
shape space. -/
theorem derivative_sq_integrable (x : Shape41) {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) :
    Integrable (fun y => ‖iteratedFDeriv ℝ k (wave x ρ) y‖ ^ 2) := by
  let f := packet x ρ hρ
  have hc := (f.smooth k).continuous_iteratedFDeriv'.norm.pow 2
  have hs := (f.compact.iteratedFDeriv (𝕜 := ℝ) k).comp_left (g := fun a => ‖a‖ ^ 2) (by simp)
  exact hc.integrable_of_hasCompactSupport hs

/-- The fixed order-dependent constant for the integrated derivative norm. -/
def derivativeCost (k : ℕ) : ℝ := Real.sqrt (∫ y, ‖iteratedFDeriv ℝ k reference.wave y‖ ^ 2)

/-- Exact squared derivative cost before taking the square root. -/
theorem derivative_sq_integral (x : Shape41) {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) :
    (∫ y, ‖iteratedFDeriv ℝ k (wave x ρ) y‖ ^ 2) =
      (ρ⁻¹ ^ k) ^ 2 * ∫ y, ‖iteratedFDeriv ℝ k reference.wave y‖ ^ 2 := by
  simp_rw [wave_derivative]
  exact integral_normalized_norm_sq x hρ (ρ⁻¹ ^ k) (iteratedFDeriv ℝ k reference.wave)

/-- The (L^2) norm of the order-`k` derivative is centre-independent and
costs exactly `ρ⁻ᵏ` times the norm at unit radius. -/
theorem derivative_L2 (x : Shape41) {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) :
    Real.sqrt (∫ y, ‖iteratedFDeriv ℝ k (wave x ρ) y‖ ^ 2) = derivativeCost k * ρ⁻¹ ^ k := by
  rw [derivative_sq_integral x hρ k, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity : 0 ≤ ρ⁻¹ ^ k), derivativeCost, mul_comm]

/-- The chosen radius on a dyad has the corresponding exact (r^{k/2})
loss in the integrated derivative norm. -/
theorem derivative_L2_dyad (x : Shape41) {δ : ℝ} (hδ : 0 < δ) (j k : ℕ) :
    Real.sqrt (∫ y, ‖iteratedFDeriv ℝ k (wave x (δ * r j ^ (-1 / 2 : ℝ))) y‖ ^ 2) =
      (derivativeCost k * δ⁻¹ ^ k) * r j ^ ((k : ℝ) / 2) := by
  have hr : 0 < r j := by unfold r; positivity
  rw [derivative_L2 x (by positivity) k, show (-1 / 2 : ℝ) = -(1 / 2) by ring,
    Real.rpow_neg hr.le, mul_inv, inv_inv, mul_pow, ← Real.rpow_mul_natCast hr.le, ← mul_assoc]
  congr 2
  ring

end QG.Scalar.Microscopic.PhysicalShapeDilation
