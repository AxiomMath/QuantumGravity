import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Smooth dependence of the solution of the weighted radial fixed-point equation. -/

open scoped BoundedContinuousFunction ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A pointwise strict operator-norm bound gives a unique solution of the affine equation,
with the same finite regularity in the parameter as the data. -/
theorem stationRadialResolvent {d : ℕ}
    (A : ((ℝ × ℝ) →ᵇ ℝ) →L[ℝ] ((ℝ × ℝ) →ᵇ ℝ))
    (f q : ℝ → ((ℝ × ℝ) →ᵇ ℝ)) (hf : ContDiff ℝ (↑d : WithTop ℕ∞) f)
    (hq : ContDiff ℝ (↑d : WithTop ℕ∞) q) (h : ∀ s, ‖q s‖ * ‖A‖ < 1) :
    ∃ z : ℝ → ((ℝ × ℝ) →ᵇ ℝ), ContDiff ℝ (↑d : WithTop ℕ∞) z ∧
      ∀ s : ℝ, ∀ w : (ℝ × ℝ) →ᵇ ℝ, w = z s ↔ w = f s - q s * A w := by
  let X := (ℝ × ℝ) →ᵇ ℝ
  let L : X →L[ℝ] (X →L[ℝ] X) := ContinuousLinearMap.mul ℝ X
  let M (s : ℝ) : X →L[ℝ] X := (L (q s)).comp A
  let T (s : ℝ) : X →L[ℝ] X := 1 + M s
  have hL : ContDiff ℝ (↑d : WithTop ℕ∞) (fun x : X => L x) := by
    with_unfolding_all exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := X) (F := X →L[ℝ] X) L
  have hM : ContDiff ℝ (↑d : WithTop ℕ∞) M := by
    have hLq : ContDiff ℝ (↑d : WithTop ℕ∞) (fun s => L (q s)) := hL.comp hq
    exact hLq.clm_comp (contDiff_const (c := A))
  have hT : ContDiff ℝ (↑d : WithTop ℕ∞) T := contDiff_const.add hM
  have hsmall (s : ℝ) : ‖M s‖ < 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt <|
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_apply_le ℝ X (q s))
        (norm_nonneg A)).trans_lt (h s)
  have hunit (s : ℝ) : IsUnit (T s) := by
    have hneg : ‖-M s‖ = ‖M s‖ := by
      with_unfolding_all exact norm_neg (M s)
    have heq : 1 - (-M s) = T s := by
      with_unfolding_all exact sub_neg_eq_add 1 (M s)
    exact heq ▸ isUnit_one_sub_of_norm_lt_one (R := X →L[ℝ] X) (hneg.symm ▸ hsmall s)
  have hinv : ContDiff ℝ (↑d : WithTop ℕ∞) (fun s => Ring.inverse (T s)) := by
    rw [contDiff_iff_contDiffAt]
    intro s
    have hs : ContDiffAt ℝ (↑d : WithTop ℕ∞) Ring.inverse (T s) := by
      obtain ⟨u, hu⟩ := hunit s
      rw [← hu]
      exact contDiffAt_ringInverse ℝ (R := X →L[ℝ] X) u
    exact hs.comp s hT.contDiffAt
  refine ⟨fun s => Ring.inverse (T s) (f s), hinv.clm_apply hf, ?_⟩
  intro s w
  have hleft (v : X) : Ring.inverse (T s) (T s v) = v := by
    rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ (hunit s), one_apply_eq_self]
  have hright (v : X) : T s (Ring.inverse (T s) v) = v := by
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ (hunit s), one_apply_eq_self]
  have happly : T s w = w + q s * A w := rfl
  change w = Ring.inverse (T s) (f s) ↔ w = f s - q s * A w
  calc
    _ ↔ T s w = f s := ⟨fun hw => by rw [hw, hright], fun hw => by rw [← hw, hleft]⟩
    _ ↔ _ := by rw [happly, eq_sub_iff_add_eq]


end QG.Scalar.Measurements.Stations
