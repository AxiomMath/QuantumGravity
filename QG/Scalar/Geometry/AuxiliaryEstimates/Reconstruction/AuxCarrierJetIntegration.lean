import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Fourier.AddCircle

/-! Integration of an adjacent power of a real derivative. The two
identities support respectively spatial Lebesgue directions and the
periodic angular direction of the carrier. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem hasDerivAt_abs_rpow_mul (a x : ℝ) (ha : 0 < a) :
    HasDerivAt (fun y : ℝ => |y| ^ a * y) ((a+1) * |x| ^ a) x := by
  by_cases hx : x = 0
  · subst x
    rw [abs_zero, Real.zero_rpow ha.ne', mul_zero, hasDerivAt_iff_tendsto]
    have ht : Tendsto (fun y : ℝ => |y| ^ a) (𝓝 0) (𝓝 0) := by
      simpa only [abs_zero, Real.zero_rpow ha.ne'] using
        ((continuous_abs.continuousAt (x := (0 : ℝ))).rpow_const (Or.inr ha.le)).tendsto
    apply squeeze_zero (fun _ => by positivity) _ ht
    intro y
    simp only [sub_zero, abs_zero, Real.zero_rpow ha.ne', zero_mul, smul_zero, norm_mul,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) a)]
    rw [mul_comm (|y| ^ a), ← mul_assoc]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg y) a) inv_mul_le_one
  · have habs : 0 < |x| := abs_pos.mpr hx
    have het : (SignType.sign x : ℝ) * x = |x| := by
      rcases lt_or_gt_of_ne hx with h | h
      · simp [sign_neg h, abs_of_neg h]
      · simp [sign_pos h, abs_of_pos h]
    have hp := HasDerivAt.mul ((hasDerivAt_abs hx).rpow_const (p := a) (Or.inl habs.ne'))
      (hasDerivAt_id x)
    refine hp.congr_deriv ?_
    simp only [id_eq, mul_one]
    calc
      _ = a * |x| ^ (a-1) * ((SignType.sign x : ℝ) * x) + |x|^a := by ring
      _ = _ := by
        rw [het, mul_assoc, ← Real.rpow_add_one habs.ne']
        ring_nf

private theorem hasDerivAt_adjacent_jet_test {v : ℝ → ℝ} {x w p : ℝ}
    (hp : 2 < p) (h : HasDerivAt v w x) :
    HasDerivAt (fun y => |v y| ^ (p-2) * v y)
      ((p-1) * |v x| ^ (p-2) * w) x := by
  simpa only [show p-2+1 = p-1 by ring, Function.comp_def] using
    (hasDerivAt_abs_rpow_mul (p-2) (v x) (sub_pos.mpr hp)).comp x h

private theorem adjacent_jet_test_mul (p v : ℝ) (hp : 2 < p) :
    v * (|v| ^ (p-2) * v) = |v| ^ p := by
  calc
    _ = |v| ^ (p-2) * |v| ^ (2 : ℝ) := by rw [Real.rpow_two, sq_abs]; ring
    _ = _ := by
      rw [← Real.rpow_add_of_nonneg (abs_nonneg v) (by linarith) (by norm_num)]
      ring_nf

/-- Spatial adjacent derivative identity in Lebesgue measure along a
whole real coordinate. The three integrability premises are the ones
used by the corresponding spatial integration by parts. -/
theorem integral_adjacent_jet_eq {u v w : ℝ → ℝ} {p : ℝ} (hp : 2 < p)
    (hu : ∀ x, HasDerivAt u (v x) x) (hv : ∀ x, HasDerivAt v (w x) x)
    (h₀ : Integrable (fun x => u x * (|v x| ^ (p-2) * v x)))
    (h₁ : Integrable (fun x => |v x| ^ p))
    (h₂ : Integrable (fun x => u x * ((p-1) * |v x| ^ (p-2) * w x))) :
    (∫ x, |v x| ^ p) = -(∫ x, u x * ((p-1) * |v x| ^ (p-2) * w x)) := by
  have he (x : ℝ) := adjacent_jet_test_mul p (v x) hp
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => hu x) (fun x _ => hasDerivAt_adjacent_jet_test hp (hv x)) h₂
      (by
        change Integrable (fun x => v x * (|v x| ^ (p-2) * v x))
        simp_rw [he]
        exact h₁) h₀
  simp only [he] at h
  linarith

/-- The corresponding identity for one full angular period. Matching
values of u and its first rate eliminate the endpoint evaluation. -/
theorem integral_periodic_adjacent_jet_eq {u v w : ℝ → ℝ} {a b p : ℝ}
    (hp : 2 < p) (hu : ∀ x ∈ Set.uIcc a b, HasDerivAt u (v x) x)
    (hv : ∀ x ∈ Set.uIcc a b, HasDerivAt v (w x) x)
    (huend : u a = u b) (hvend : v a = v b)
    (h₁ : IntervalIntegrable (fun x => |v x| ^ p) volume a b)
    (h₂ : IntervalIntegrable (fun x => u x * ((p-1) * |v x| ^ (p-2) * w x)) volume a b) :
    (∫ x in a..b, |v x| ^ p) =
      -(∫ x in a..b, u x * ((p-1) * |v x| ^ (p-2) * w x)) := by
  have he (x : ℝ) := adjacent_jet_test_mul p (v x) hp
  have hd (x : ℝ) (hx : x ∈ Set.uIcc a b) : HasDerivAt
      (fun y => u y * (|v y| ^ (p-2) * v y))
      (|v x| ^ p + u x * ((p-1) * |v x| ^ (p-2) * w x)) x := by
    have hd := (hu x hx).mul (hasDerivAt_adjacent_jet_test hp (hv x hx))
    change HasDerivAt (fun y : ℝ => u y * (|v y| ^ (p-2) * v y))
      (v x * (|v x| ^ (p-2) * v x) + u x * ((p-1) * |v x| ^ (p-2) * w x)) x at hd
    rw [he] at hd
    exact hd
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h₁.add h₂)
  rw [intervalIntegral.integral_add h₁ h₂, huend, hvend, sub_self] at h
  linarith


/-- Adjacent derivative identity for any spatial line, with the
transverse Lebesgue coordinates retained. -/
theorem integral_adjacent_jet_eq_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {u v w : E → ℝ} {e : E} {p : ℝ} (hp : 2 < p)
    (hu : ∀ x, HasLineDerivAt ℝ u (v x) x e) (hv : ∀ x, HasLineDerivAt ℝ v (w x) x e)
    (h₀ : Integrable (fun x => u x * (|v x| ^ (p-2) * v x)) μ)
    (h₁ : Integrable (fun x => |v x| ^ p) μ)
    (h₂ : Integrable (fun x => u x * ((p-1) * |v x| ^ (p-2) * w x)) μ) :
    (∫ x, |v x| ^ p ∂μ) = -(∫ x, u x * ((p-1) * |v x| ^ (p-2) * w x) ∂μ) := by
  have he (x : E) := adjacent_jet_test_mul p (v x) hp
  let g (x : E) := |v x| ^ (p-2) * v x
  let d (x : E) := (p-1) * |v x| ^ (p-2) * w x
  have hd (x : E) : HasLineDerivAt ℝ g (d x) x e := by
    simpa only [HasLineDerivAt, g, d, zero_smul, add_zero] using
      (hasDerivAt_adjacent_jet_test hp (hv x))
  have hw : Integrable (fun x => v x * g x) μ := by
    simpa only [g, he] using h₁
  have hi := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) hw h₂ h₀ (fun x _ => hu x) (fun x _ => hd x)
  simp only [ContinuousLinearMap.mul_apply', g, he] at hi
  linarith

/-- A transverse measure may be retained while integrating in one
spatial direction. In the carrier this transverse measure is the
normalized angular measure. -/
theorem integral_adjacent_jet_eq_prod_spatial {Y E : Type*}
    [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure Y} {μ : Measure E}
    [SFinite ν] [Measure.IsAddHaarMeasure μ]
    {u v w : Y × E → ℝ} {e : E} {p : ℝ} (hp : 2 < p)
    (hu : ∀ y x, HasLineDerivAt ℝ (fun z => u (y,z)) (v (y,x)) x e)
    (hv : ∀ y x, HasLineDerivAt ℝ (fun z => v (y,z)) (w (y,x)) x e)
    (h₀ : Integrable (fun x => u x * (|v x| ^ (p-2) * v x)) (ν.prod μ))
    (h₁ : Integrable (fun x => |v x| ^ p) (ν.prod μ))
    (h₂ : Integrable (fun x => u x * ((p-1) * |v x| ^ (p-2) * w x)) (ν.prod μ)) :
    (∫ x, |v x| ^ p ∂(ν.prod μ)) = -(∫ x, u x * ((p-1) * |v x| ^ (p-2) * w x) ∂(ν.prod μ)) := by
  rw [integral_prod _ h₁, integral_prod _ h₂, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [h₀.prod_right_ae, h₁.prod_right_ae, h₂.prod_right_ae] with y hy₀ hy₁ hy₂
  exact integral_adjacent_jet_eq_line hp (hu y) (hv y) hy₀ hy₁ hy₂

/-- Integration by parts in the normalized angular measure. The lifted
angular functions are evaluated with the canonical quotient map. -/
theorem integral_adjacent_jet_eq_circle {T : ℝ} [Fact (0 < T)] {u v w : AddCircle T → ℝ} {p : ℝ}
    (hp : 2 < p)
    (hu : ∀ x : ℝ, HasDerivAt (fun y : ℝ => u (y : AddCircle T)) (v (x : AddCircle T)) x)
    (hv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => v (y : AddCircle T)) (w (x : AddCircle T)) x)
    (hw : Continuous w) :
    (∫ θ, |v θ| ^ p ∂AddCircle.haarAddCircle) =
      -(∫ θ, u θ * ((p-1) * |v θ| ^ (p-2) * w θ) ∂AddCircle.haarAddCircle) := by
  let U (x : ℝ) := u (x : AddCircle T)
  let V (x : ℝ) := v (x : AddCircle T)
  let W (x : ℝ) := w (x : AddCircle T)
  have hU : Continuous U := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hV : Continuous V := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have hW : Continuous W := hw.comp (AddCircle.continuous_mk' T)
  have huend : U 0 = U T := by simp [U, AddCircle.coe_period]
  have hvend : V 0 = V T := by simp [V, AddCircle.coe_period]
  have h₁ : IntervalIntegrable (fun x => |V x| ^ p) volume 0 T :=
    (hV.abs.rpow_const (fun _ => Or.inr (by linarith))).intervalIntegrable _ _
  have hVr : Continuous (fun x => |V x| ^ (p-2)) :=
    hV.abs.rpow_const (fun _ => Or.inr (by linarith))
  have h₂ : IntervalIntegrable (fun x => U x * ((p-1) * |V x| ^ (p-2) * W x)) volume 0 T :=
    (hU.mul ((continuous_const.mul hVr).mul hW)).intervalIntegrable _ _
  have hi := integral_periodic_adjacent_jet_eq hp (fun x _ => hu x) (fun x _ => hv x)
    huend hvend h₁ h₂
  rw [AddCircle.integral_haarAddCircle, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage T 0, ← AddCircle.intervalIntegral_preimage T 0]
  simp only [zero_add]
  rw [show (∫ (x : ℝ) in 0..T, |v (x : AddCircle T)| ^ p) =
    -(∫ (x : ℝ) in 0..T, u (x : AddCircle T) *
      ((p-1) * |v (x : AddCircle T)| ^ (p-2) * w (x : AddCircle T))) from hi, smul_neg]


/-- The full spatial measure is retained in the angular identity. -/
theorem integral_adjacent_jet_eq_prod_circle {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [SFinite ν] {T : ℝ} [Fact (0 < T)] {u v w : AddCircle T × Y → ℝ} {p : ℝ} (hp : 2 < p)
    (hu : ∀ y (x : ℝ), HasDerivAt (fun z : ℝ => u (z,y)) (v (x,y)) x)
    (hv : ∀ y (x : ℝ), HasDerivAt (fun z : ℝ => v (z,y)) (w (x,y)) x)
    (hw : ∀ y, Continuous (fun θ => w (θ,y)))
    (h₁ : Integrable (fun x => |v x| ^ p) (AddCircle.haarAddCircle.prod ν))
    (h₂ : Integrable (fun x => u x * ((p-1) * |v x| ^ (p-2) * w x))
      (AddCircle.haarAddCircle.prod ν)) :
    (∫ x, |v x| ^ p ∂(AddCircle.haarAddCircle.prod ν)) =
      -(∫ x, u x * ((p-1) * |v x| ^ (p-2) * w x) ∂(AddCircle.haarAddCircle.prod ν)) := by
  rw [integral_prod_symm _ h₁, integral_prod_symm _ h₂, ← integral_neg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => integral_adjacent_jet_eq_circle hp (hu y) (hv y) (hw y)

end QG.Scalar.Geometry.AuxiliaryPrice
