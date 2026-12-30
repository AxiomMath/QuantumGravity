import QG.Scalar.Geometry.Dirichlet.SpatialLpJets
import QG.Geometry.Constraints.MatrixCalc

/-! Bounded ordered jets of the inverse spatial metric and volume factors. -/

noncomputable section
open Filter MeasureTheory Matrix
open scoped ENNReal

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry

namespace SpatialLpJets

variable {s : ℕ} {f : Function3} {ε : ℝ}

/-- Uniform positivity of a bounded coefficient controls every designated
ordered derivative of its reciprocal. -/
theorem inv (hf : SpatialLpJets ∞ s f) (hε : 0 < ε) (hlo : ∀ x, ε ≤ f x) :
    SpatialLpJets ∞ s (fun x => (f x)⁻¹) := by
  have hp (x : Space3) : 0 < f x := hε.trans_le (hlo x)
  have hs (n : ℕ) : ContDiff ℝ n (fun x => (f x)⁻¹) := (hf.smooth n).inv fun x => (hp x).ne'
  have hv : MemLp (fun x => (f x)⁻¹) ∞ volume :=
    memLp_top_of_bound (hs 0).continuous.aestronglyMeasurable ε⁻¹
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (hp x).le)]
        exact inv_le_inv₀ (hp x) hε |>.mpr (hlo x))
  induction s with
  | zero =>
    refine ⟨hs, fun a ha => ?_⟩
    have e : a = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp ha)
    subst a
    exact hv
  | succ s ih =>
    refine of_value_diff hs hv (fun i => ?_)
    have hInv := ih (hf.lower (Nat.le_succ s))
    have he : partialD (fun x => (f x)⁻¹) i =
        fun x => (-1 : ℝ) * (((f x)⁻¹ * (f x)⁻¹) * partialD f i x) := by
      funext x
      have hd := (hasDerivAt_inv (hp x).ne').comp_hasFDerivAt x
        ((hf.smooth 1).differentiable one_ne_zero x).hasFDerivAt
      change fderiv ℝ ((fun a : ℝ => a⁻¹) ∘ f) x (axis i) = _
      rw [hd.fderiv]
      simp only [_root_.smul_apply, smul_eq_mul, partialD, pow_two]
      ring
    rw [he]
    exact ((hInv.mulLeft hInv).mulLeft (hf.diff i)).scale (-1)

/-- Uniform positivity of a bounded coefficient controls the same ordered
jets of its square root. -/
theorem sqrt (hf : SpatialLpJets ∞ s f) (hε : 0 < ε) (hlo : ∀ x, ε ≤ f x) :
    SpatialLpJets ∞ s (fun x => Real.sqrt (f x)) := by
  have hp (x : Space3) : 0 < f x := hε.trans_le (hlo x)
  have hs (n : ℕ) : ContDiff ℝ n (fun x => Real.sqrt (f x)) := (hf.smooth n).sqrt fun x => (hp x).ne'
  have hv : MemLp (fun x => Real.sqrt (f x)) ∞ volume := by
    refine ((constant s 1).value.add hf.value).mono' (hs 0).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    change ‖Real.sqrt (f x)‖ ≤ 1 + f x
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith only [Real.sq_sqrt (hp x).le, sq_nonneg (Real.sqrt (f x) - 1 / 2)]
  induction s with
  | zero =>
    refine ⟨hs, fun a ha => ?_⟩
    have e : a = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp ha)
    subst a
    exact hv
  | succ s ih =>
    refine of_value_diff hs hv (fun i => ?_)
    have hSqrt := ih (hf.lower (Nat.le_succ s))
    have hInv := hSqrt.inv (Real.sqrt_pos.mpr hε) (fun x => Real.sqrt_le_sqrt (hlo x))
    have he : partialD (fun x => Real.sqrt (f x)) i =
        fun x => (1 / 2 : ℝ) * ((Real.sqrt (f x))⁻¹ * partialD f i x) := by
      funext x
      have hd := ((hf.smooth 1).differentiable one_ne_zero x).hasFDerivAt.sqrt (hp x).ne'
      rw [partialD, hd.fderiv]
      simp only [_root_.smul_apply, smul_eq_mul, partialD, div_eq_mul_inv, _root_.mul_inv_rev]
      ring
    rw [he]
    exact (hInv.mulLeft (hf.diff i)).scale (1 / 2)

end SpatialLpJets

/-- A determinant is a polynomial in the bounded metric entries. -/
theorem metricDetJets {h : Metric3} {s : ℕ}
    (hh : ∀ i j : Axis, SpatialLpJets ∞ s (fun x => h x i j)) :
    SpatialLpJets ∞ s (fun x => (h x).det) := by
  simp only [Matrix.det_apply', Fin.prod_univ_three]
  exact SpatialLpJets.sum _ fun σ _ =>
    (((hh (σ 0) 0).mulLeft (hh (σ 1) 1)).mulLeft (hh (σ 2) 2)).scale _

/-- Bounded metric jets and a positive determinant lower bound imply the
bounded inverse, volume and inverse volume jets at the same order. -/
theorem metricCoefficientJets {h : Metric3} {s : ℕ} {ε : ℝ}
    (hh : ∀ i j : Axis, SpatialLpJets ∞ s (fun x => h x i j))
    (hε : 0 < ε) (hlo : ∀ x, ε ≤ (h x).det) :
    (∀ i j : Axis, SpatialLpJets ∞ s (fun x => (h x)⁻¹ i j)) ∧
    SpatialLpJets ∞ s (fun x => Real.sqrt (h x).det) ∧
    SpatialLpJets ∞ s (fun x => (Real.sqrt (h x).det)⁻¹) := by
  have hdet := metricDetJets hh
  have hv := hdet.sqrt hε hlo
  refine ⟨fun i j => ?_, hv, hv.inv (Real.sqrt_pos.mpr hε) (fun x => Real.sqrt_le_sqrt (hlo x))⟩
  let B : Metric3 := fun x => (h x).updateRow j (Pi.single i 1)
  have hB (a b : Axis) : SpatialLpJets ∞ s (fun x => B x a b) := by
    by_cases ha : a = j
    · subst a
      simp only [B, Matrix.updateRow_self]
      exact SpatialLpJets.constant s _
    · simpa only [B, Matrix.updateRow_ne ha] using hh a b
  have he : (fun x => (h x)⁻¹ i j) = (fun x => (h x).det⁻¹ * (B x).det) := by
    funext x
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  rw [he]
  exact (hdet.inv hε hlo).mulLeft (metricDetJets hB)

end QG.Scalar.Geometry
