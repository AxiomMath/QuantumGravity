import QG.ScalarModel.Fock

/-! The future null sheet and inverse spatial momentum maps. -/

noncomputable section
open QG.ScalarModel MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Boson

private def unitTime : Four := (1, 0)

private theorem minkowski_unitTime_left (x : Four) : minkowski unitTime x = -x.1 := by
  simp [minkowski, unitTime]

private theorem minkowski_unitTime_right (x : Four) : minkowski x unitTime = -x.1 := by
  simp [minkowski, unitTime]

private theorem inverse_time (A : Lorentz) : (A.L.symm unitTime).1 = (A.L unitTime).1 := by
  have h := A.metric unitTime (A.L.symm unitTime)
  rw [LinearEquiv.apply_symm_apply, minkowski_unitTime_left, minkowski_unitTime_right,
    neg_inj] at h
  exact h.symm

def inverseBoost (A : Lorentz) : Lorentz where
  L := A.L.symm
  metric x y := by
    have h := A.metric (A.L.symm x) (A.L.symm y)
    simpa using h.symm
  proper := by
    have h : (A.L : Four →ₗ[ℝ] Four).comp A.L.symm.toLinearMap = LinearMap.id := by
      ext x <;> simp
    have hd := congrArg LinearMap.det h
    rwa [LinearMap.det_comp, A.proper, one_mul, LinearMap.det_id] at hd
  future := by
    change 0 < (A.L.symm unitTime).1
    rw [inverse_time]
    exact A.future

def momentumMap (A : Lorentz) (k : Space3) : Space3 := (A.L (nullVec k)).2

theorem minkowski_null_self (k : Space3) : minkowski (nullVec k) (nullVec k) = 0 := by
  rw [minkowski, nullVec, real_inner_self_eq_norm_sq]
  ring

private theorem future_norm_lt (A : Lorentz) :
    ‖(A.L.symm unitTime).2‖ < (A.L.symm unitTime).1 := by
  have h := (inverseBoost A).metric unitTime unitTime
  have ht : 0 < (A.L.symm unitTime).1 := (inverseBoost A).future
  change minkowski (A.L.symm unitTime) (A.L.symm unitTime) = minkowski unitTime unitTime at h
  rw [minkowski, real_inner_self_eq_norm_sq] at h
  have h₁ : minkowski unitTime unitTime = -1 := by simp [unitTime, minkowski]
  rw [h₁] at h
  nlinarith [norm_nonneg (A.L.symm unitTime).2]

theorem momentum_time_pos (A : Lorentz) {k : Space3} (hk : k ≠ 0) :
    0 < (A.L (nullVec k)).1 := by
  have h := A.metric (nullVec k) (A.L.symm unitTime)
  rw [LinearEquiv.apply_symm_apply, minkowski_unitTime_right, minkowski, nullVec] at h
  have hinner := real_inner_le_norm k (A.L.symm unitTime).2
  have hs := mul_lt_mul_of_pos_left (future_norm_lt A) (norm_pos_iff.mpr hk)
  change 0 < (A.L (‖k‖, k)).1
  linarith

theorem momentum_time_eq (A : Lorentz) (k : Space3) :
    (A.L (nullVec k)).1 = ‖momentumMap A k‖ := by
  by_cases hk : k = 0
  · subst k
    have hz : nullVec 0 = (0 : Four) := by simp [nullVec]
    simp [momentumMap, hz]
  · have h := A.metric (nullVec k) (nullVec k)
    rw [minkowski_null_self, minkowski, real_inner_self_eq_norm_sq] at h
    have ht := momentum_time_pos A hk
    change (A.L (nullVec k)).1 = ‖(A.L (nullVec k)).2‖
    nlinarith [norm_nonneg (A.L (nullVec k)).2]

theorem momentum_null (A : Lorentz) (k : Space3) :
    A.L (nullVec k) = nullVec (momentumMap A k) :=
  Prod.ext (momentum_time_eq A k) rfl

theorem momentum_ne_zero (A : Lorentz) {k : Space3} (hk : k ≠ 0) :
    momentumMap A k ≠ 0 := by
  have h := momentum_time_pos A hk
  rw [momentum_time_eq] at h
  exact norm_pos_iff.mp h

@[simp] theorem momentum_inverse (A : Lorentz) (k : Space3) :
    momentumMap (inverseBoost A) (momentumMap A k) = k := by
  unfold momentumMap
  change ((A.L.symm) (nullVec (momentumMap A k))).2 = k
  rw [← momentum_null, A.L.symm_apply_apply]
  rfl

@[simp] theorem momentum_inverse_right (A : Lorentz) (k : Space3) :
    momentumMap A (momentumMap (inverseBoost A) k) = k := by
  change (A.L (nullVec (momentumMap (inverseBoost A) k))).2 = k
  rw [← momentum_null]
  change (A.L (A.L.symm (nullVec k))).2 = k
  rw [A.L.apply_symm_apply]
  rfl

theorem continuous_momentumMap (A : Lorentz) : Continuous (momentumMap A) := by
  exact (A.L.toContinuousLinearEquiv.continuous.comp
    (continuous_norm.prodMk continuous_id)).snd

theorem momentumMap_injective (A : Lorentz) : Function.Injective (momentumMap A) :=
  Function.LeftInverse.injective (momentum_inverse A)

@[simp] theorem momentumMap_zero (A : Lorentz) : momentumMap A 0 = 0 := by
  have hz : nullVec 0 = (0 : Four) := by simp [nullVec]
  simp [momentumMap, hz]

/-- Composition acts first by B, then by A, on four-vectors. -/
def composeBoost (A B : Lorentz) : Lorentz where
  L := B.L.trans A.L
  metric x y := (A.metric (B.L x) (B.L y)).trans (B.metric x y)
  proper := by
    change LinearMap.det (A.L.toLinearMap.comp B.L.toLinearMap) = 1
    rw [LinearMap.det_comp, A.proper, B.proper, one_mul]
  future := by
    have he := A.metric (B.L unitTime) (A.L.symm unitTime)
    rw [A.L.apply_symm_apply, minkowski_unitTime_right, minkowski] at he
    have ht : ‖(B.L unitTime).2‖ < (B.L unitTime).1 := future_norm_lt (inverseBoost B)
    have h := (real_inner_le_norm (B.L unitTime).2 (A.L.symm unitTime).2).trans_lt
      (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ht.le (future_norm_lt A)
        (norm_nonneg _) (lt_of_le_of_lt (norm_nonneg _) ht))
    change 0 < (A.L (B.L unitTime)).1
    linarith

theorem momentum_compose (A B : Lorentz) (k : Space3) :
    momentumMap (composeBoost A B) k = momentumMap A (momentumMap B k) := by
  change (A.L (B.L (nullVec k))).2 = _
  rw [momentum_null B]
  rfl

def identityBoost : Lorentz where
  L := LinearEquiv.refl ℝ _
  metric _ _ := rfl
  proper := LinearMap.det_id
  future := one_pos

theorem inverse_compose_boost (A : Lorentz) : composeBoost (inverseBoost A) A = identityBoost := by
  have extL : ∀ {B C : Lorentz}, B.L = C.L → B = C := by
    rintro ⟨L,_,_,_⟩ ⟨M,_,_,_⟩ h
    cases h
    rfl
  exact extL (LinearEquiv.ext fun x => A.L.symm_apply_apply x)

end QG.Boson
