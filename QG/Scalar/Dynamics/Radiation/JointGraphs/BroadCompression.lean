import QG.Scalar.Fields.Transfers.MovingOrderedGraph
import QG.Scalar.Fields.Operators.StrongGalerkin
import QG.Scalar.Laboratory.Newton.Shear.NewtonTangentForm

/-! Sharp compressions of a skew family on the common domain of the
joint powers. The degree of the graph loss can depend on the family. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace NNReal Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {H : Hilbert} {J : Spectrum H}

local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core
local notation "Auto" => Unitary H H

/-- Read the joint cutoff as a column in the common domain. -/
def broadCutCore (hJ : J.nonnegative) (n : ℕ) : H.E →ₗ[ℂ] Core :=
  (J.P (Iic (n:ℝ))).toLinearMap.codRestrict Core (fun v =>
    (Submodule.mem_iInf _).mpr fun p =>
      (QG.Scalar.Laboratory.newton_projected_power hJ (Nat.cast_nonneg p) (Nat.cast_nonneg n) v).choose_spec.1.1)

theorem broad_cut_star (J : Spectrum H) (n : ℕ) : IsStarProjection (J.P (Iic (n:ℝ))) := by
  refine ⟨?_,J.symm _ measurableSet_Iic⟩
  change J.P _ * J.P _ = _
  rw [← J.inter _ _ measurableSet_Iic measurableSet_Iic,inter_self]

theorem broad_cut_power (hJ : J.nonnegative) (n p : ℕ) (v : H.E) :
    ‖movingCorePower J p (broadCutCore hJ n v)‖ ≤ (1+(n:ℝ))^(p:ℝ)*‖v‖ := by
  obtain ⟨z,hz,hN⟩ := QG.Scalar.Laboratory.newton_projected_power hJ (Nat.cast_nonneg p) (Nat.cast_nonneg n) v
  rw [graphUnique (movingCorePower_graph J p (broadCutCore hJ n v)) hz]
  exact hN

/-- The compressed operators generate actual signed unitary evolutions.
The identities on arbitrary columns will also be used for graph passage. -/
theorem broad_compression (hJ : J.nonnegative) {T : ℝ → EndJ}
    (hs : ∀ s (u v : Core), ⟪(T s u).1,v.1⟫_ℂ = -⟪u.1,(T s v).1⟫_ℂ)
    (hc : ∀ v : Core, Continuous (fun s => (T s v).1))
    {k : ℕ} {K : ℝ} (hK : 0 ≤ K) (hT : ∀ s, movingCoreBound (T s) 0 k K) :
    ∃ A : ℕ → ℝ → Op H,
      (∀ n s, (A n s).adjoint = -A n s) ∧
      (∀ n v, Continuous (fun s => A n s v)) ∧
      (∀ n (a b : ℝ), ∃ M : ℝ≥0, ∀ s ∈ Icc a b, ‖A n s‖ ≤ M) ∧
      ∀ n s v, A n s v = J.P (Iic (n:ℝ)) (T s (broadCutCore hJ n v)).1 := by
  let P (n : ℕ) := J.P (Iic (n:ℝ))
  let X (n : ℕ) := broadCutCore hJ n
  let B (n : ℕ) (s : ℝ) := (P n).toLinearMap.comp
    ((movingEnergyCore J).subtype.comp ((T s).comp (X n)))
  let M (n : ℕ) := K*(1+(n:ℝ))^(k:ℝ)
  have hM (n : ℕ) : 0 ≤ M n := by unfold M; positivity
  have hB (n : ℕ) (s : ℝ) (v : H.E) : ‖B n s v‖ ≤ M n * ‖v‖ := by
    have h := hT s (X n v)
    have hz : (T s (X n v)).1 = movingCorePower J 0 (T s (X n v)) :=
      (powerZero _ _ _).mp (by
        simpa only [Nat.cast_zero] using movingCorePower_graph J 0 (T s (X n v)))
    rw [← hz] at h
    exact ((fromSpectral J).toEvents.contract measurableSet_Iic _).trans
      ((h.trans (mul_le_mul_of_nonneg_left (broad_cut_power hJ n k v) hK)).trans_eq
        (mul_assoc _ _ _).symm)
  let A (n : ℕ) (s : ℝ) := (B n s).mkContinuous (M n) (hB n s)
  have hEq (n : ℕ) (s : ℝ) (v : H.E) :
      A n s v = P n (T s (X n v)).1 := rfl
  refine ⟨A,?_,fun n v => (P n).continuous.comp (hc (X n v)),?_,hEq⟩
  · intro n s
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    have hp : IsSelfAdjoint (P n) := (broad_cut_star J n).2
    rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_adjoint,
      neg_apply, inner_neg_right, hEq, hEq,
      ← (P n).adjoint_inner_right, ← (P n).adjoint_inner_left, hp.adjoint_eq]
    exact hs s (X n u) (X n v)
  · intro n a b
    exact ⟨⟨M n,hM n⟩,fun s _ => (A n s).opNorm_le_bound (hM n) (hB n s)⟩

end QG.Scalar.Dynamics.Radiation
