import QG.Scalar.Integration.LocalTests.RegisteredHitBox
import QG.Scalar.Integration.LocalTests.RegisteredHitRestrict
import QG.Scalar.Integration.LocalTests.RegisteredHitProduct

/-! The nearby-test error on the spin-indexed position tuple. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Canonical.RadialDelay

set_option autoImplicit false

/-- The complementary nearby multiplier applied to each spin coordinate. -/
def hitError (c : Constants) (g : Bump) (n : ℕ) (D : ℝ) : HitTuple n →L[ℂ] HitTuple n :=
  let β (_ : Spins n) : Type := Lp ℂ 2 (volume : Measure (Position n))
  let M := nearbyMultiplier (n := n) c g D Finset.univ
  ContinuousLinearMap.id ℂ (HitTuple n) -
    (PiLp.continuousLinearEquiv 2 ℂ β).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun s => M.comp (PiLp.proj 2 β s))

theorem hitError_apply (c : Constants) (g : Bump) (n : ℕ) (D : ℝ) (u : HitTuple n) :
    hitError c g n D u = u - WithLp.toLp 2 (fun s => nearbyMultiplier c g D Finset.univ (u s)) :=
  rfl

/-- The uniform box estimate in the Hilbert norm over all spin coordinates. -/
theorem hitTuple_bound (c : Constants) (g : Bump) {n : ℕ} (A : Finset (Fin n))
    (hA : A.card = 16) {R ε : ℝ} (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, ∀ u : HitTuple n,
      ‖hitError c g n D u‖ ≤ ε * ‖u‖ + ‖u - hitRestrict A R u‖ := by
  filter_upwards [hitBox_bound c g A hA hR he] with D hBound
  intro u
  let v := hitRestrict A R u
  let componentNorm (w : HitTuple n) : EuclideanSpace ℝ (Spins n) :=
    WithLp.toLp 2 fun s => ‖w s‖
  have hNorm (w : HitTuple n) : ‖componentNorm w‖ = ‖w‖ := by
    simp only [PiLp.norm_eq_of_L2, componentNorm,
      Real.norm_of_nonneg (norm_nonneg _)]
  have hComponents : ‖hitError c g n D u‖ ≤ ‖ε • componentNorm u + componentNorm (u - v)‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum fun s _ => ?_
    rw [hitError_apply, PiLp.sub_apply, PiLp.toLp_apply]
    change ‖u s - nearbyMultiplier c g D Finset.univ (u s)‖ ^ 2 ≤
      ‖ε * ‖u s‖ + ‖u s - v s‖‖ ^ 2
    rw [Real.norm_of_nonneg (add_nonneg (mul_nonneg he.le (norm_nonneg _)) (norm_nonneg _))]
    exact pow_le_pow_left₀ (norm_nonneg _) (hBound (u s) (v s) (hitRestrict_ae A R u s)) 2
  exact hComponents.trans ((norm_add_le _ _).trans_eq (by
    rw [norm_smul, Real.norm_of_nonneg he.le, hNorm, hNorm]))


end QG.Scalar.Integration.RegisteredNearby
