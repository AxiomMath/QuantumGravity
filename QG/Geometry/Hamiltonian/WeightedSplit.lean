import QG.Geometry.Hamiltonian.TTClosed

/-! Removal of the longitudinal momentum on the full weighted space.
The inverse used here is also the one in the constraint correction. -/

noncomputable section
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024
variable {s : ℕ}

def sobLongitudinal (s : ℕ) : SobVector (s+3) 0 →L[ℝ] SobMatrix (s+2) 1 :=
  let D (i j : Axis) : SobVector (s+3) 0 →L[ℝ] Sob (s+2) 1 :=
    sobDeriv (s+2) 0 i ∘L ContinuousLinearMap.proj j
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    D i j + D j i - (2/3 * kr i j) • ∑ k, D k k

theorem sobLongitudinal_apply (Y : SobVector (s+3) 0) (i j : Axis) :
    sobLongitudinal s Y i j = sobDeriv (s+2) 0 i (Y j) + sobDeriv (s+2) 0 j (Y i) -
      (2/3 * kr i j) • ∑ k, sobDeriv (s+2) 0 k (Y k) := by
  simp only [sobLongitudinal, ContinuousLinearMap.pi_apply, add_apply, sub_apply,
    smul_apply, sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

theorem sobLongitudinal_value (Y : SobVector (s+3) 0) (i j : Axis) :
    ⇑(sobValue (s+1) 1 (sobLongitudinal s Y i j)) =
      longitudinal (fun k => sobValue (s+2) 0 (Y k)) i j := by
  funext x
  rw [sobLongitudinal_apply, map_sub, map_add, map_smul, map_sum,
    BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.add_apply,
    BoundedContinuousFunction.smul_apply, BoundedContinuousFunction.sum_apply, smul_eq_mul]
  simp only [longitudinal, divergence, sobValue_deriv]

theorem sobLongitudinal_symm (Y : SobVector (s+3) 0) (i j : Axis) :
    sobLongitudinal s Y i j = sobLongitudinal s Y j i := by
  rw [sobLongitudinal_apply, sobLongitudinal_apply, add_comm (sobDeriv (s+2) 0 i (Y j))]
  simp only [kr, eq_comm (a := i) (b := j)]

theorem sobLongitudinal_trace (Y : SobVector (s+3) 0) :
    ∑ i, sobLongitudinal s Y i i = 0 := by
  simp [sobLongitudinal_apply, kr, Finset.sum_add_distrib, Finset.sum_sub_distrib, Axis]
  module

theorem tensorDiv_longitudinal (Y : SobVector (s+3) 0) :
    tensorDiv s 1 (sobLongitudinal s Y) = sobVectorLap (s+1) Y := by
  have hs (k : Axis) : ContDiff ℝ 2 (⇑(sobValue (s+2) 0 (Y k))) :=
    (sobValue_smooth _ _ _).of_le (by simp)
  funext j
  apply sobValue_ext
  intro x
  rw [tensorDiv_value, sobValue_vectorLap]
  simp only [← sobLongitudinal_symm Y j, sobLongitudinal_value]
  exact longitudinal_div hs j x

def momentumPotential (s : ℕ) : SobMatrix (s+2) 1 →L[ℝ] SobVector (s+3) 0 :=
  vectorInv (s+1) ∘L tensorDiv s 1

def momentumTT (s : ℕ) : SobMatrix (s+2) 1 →L[ℝ] SobMatrix (s+2) 1 :=
  .id ℝ _ - sobLongitudinal s ∘L momentumPotential s

theorem momentumTT_apply (M : SobMatrix (s+2) 1) :
    momentumTT s M = M - sobLongitudinal s (momentumPotential s M) := rfl

theorem momentumTT_spec (M : SobMatrix (s+2) 1) (hs : ∀ i j, M i j = M j i)
    (ht : ∑ i, M i i = 0) :
    TensorTT (fun i j => sobValue (s+1) 1 (momentumTT s M i j)) := by
  rw [tensorTT_iff, momentumTT_apply]
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · simp only [Pi.sub_apply, hs i j, sobLongitudinal_symm _ i j]
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, ht, sobLongitudinal_trace, sub_zero]
  · rw [map_sub, tensorDiv_longitudinal, momentumPotential, ContinuousLinearMap.comp_apply,
      sobVectorLap_vectorInv, sub_self]

theorem momentum_split_iff (M P : SobMatrix (s+2) 1) (Y : SobVector (s+3) 0)
    (ht : TensorTT (fun i j => sobValue (s+1) 1 (P i j))) :
    M = P + sobLongitudinal s Y ↔ P = momentumTT s M ∧ Y = momentumPotential s M := by
  constructor
  · intro h
    have he : momentumPotential s M = Y := by
      rw [momentumPotential, ContinuousLinearMap.comp_apply, h, map_add,
        ((tensorTT_iff P).mp ht).2.2, zero_add, tensorDiv_longitudinal, vectorInv_sobVectorLap]
    rw [momentumTT_apply, he, h, add_sub_cancel_right]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rw [momentumTT_apply, sub_add_cancel]

end QG.Geometry
