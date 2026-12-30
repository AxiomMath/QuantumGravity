import QG.Scalar.Measurements.Stations.QuantumFields.StationGaussianPowers

/-! A degree-three insertion on a fixed column and its three Gaussian averages. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.Boson GaussianPolynomial

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The three real multilinear contributions to the action of a
difference generator on a fixed incident vector. -/
structure StationWickColumn (E X : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] where
  linear : E →ₗ[ℝ] X
  bilinear : E →ₗ[ℝ] E →ₗ[ℝ] X
  trilinear : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] X

namespace StationWickColumn

variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

def eval (Y : StationWickColumn E X) (z : E) : X :=
  Y.linear z + Y.bilinear z z + Y.trilinear z z z

def Bound (Y : StationWickColumn E X) (D : ℝ) : Prop :=
  (∀ z, ‖Y.linear z‖ ≤ D * ‖z‖) ∧
  (∀ u v, ‖Y.bilinear u v‖ ≤ D * ‖u‖ * ‖v‖) ∧
  ∀ u v w, ‖Y.trilinear u v w‖ ≤ D * ‖u‖ * ‖v‖ * ‖w‖

variable {Y : StationWickColumn E X} {D : ℝ}

theorem Bound.eval_norm (h : Y.Bound D) (z : E) :
    ‖Y.eval z‖ ≤ D * (‖z‖ + ‖z‖ ^ 2 + ‖z‖ ^ 3) := by
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (h.1 z) (h.2.1 z z))) (h.2.2 z z z) |>.trans_eq ?_)
  ring

/-- Apply the same character-twisted sum to each insertion at common
arguments before extracting its diagonal. This avoids a sum of absolute
values of the writer coefficients. -/
theorem Bound.average_norm {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] [Fintype ι] {n : ℕ}
    (h : Y.Bound D) (hD : 0 ≤ D) (u : Fin n → E) (p : ι → Fin n → ℝ)
    (A : ι → X →ₗ[ℝ] V) {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ t x, ‖∑ i, gaussChar (p i) t • A i x‖ ≤ K * ‖x‖) :
    let B := Real.sqrt (∑ j, ‖u j‖ ^ 2)
    ‖∑ i, envelope (p i) ^ 3 • A i (Y.eval (∑ j, p i j • u j))‖ ≤
      K * D * (B + B ^ 2 + B ^ 3) := by
  intro B
  let post (i : ι) : (E →ₗ[ℝ] X) →ₗ[ℝ] E →ₗ[ℝ] V := LinearMap.llcomp ℝ E X V (A i)
  let post₂ (i : ι) : (E →ₗ[ℝ] E →ₗ[ℝ] X) →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] V :=
    LinearMap.llcomp ℝ E (E →ₗ[ℝ] X) (E →ₗ[ℝ] V) (post i)
  have h₁ := stationGaussianPower_one_norm_le u p (fun i => (A i).comp Y.linear)
    (mul_nonneg hK hD) (fun t z => (hA t (Y.linear z)).trans
      ((mul_le_mul_of_nonneg_left (h.1 z) hK).trans_eq (mul_assoc _ _ _).symm))
  have h₂ := stationGaussianPower_two_norm_le u p (fun i => (post i).comp Y.bilinear)
    (mul_nonneg hK hD) (fun t z w => (hA t (Y.bilinear z w)).trans
      ((mul_le_mul_of_nonneg_left (h.2.1 z w) hK).trans_eq (by ring)))
  have h₃ := stationGaussianPower_three_norm_le u p (fun i => (post₂ i).comp Y.trilinear)
    (mul_nonneg hK hD) (fun t z w a => (hA t (Y.trilinear z w a)).trans
      ((mul_le_mul_of_nonneg_left (h.2.2 z w a) hK).trans_eq (by ring)))
  simp only [eval, map_add, smul_add, Finset.sum_add_distrib]
  refine ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)).trans_eq ?_
  dsimp only [B]
  ring

end StationWickColumn

end QG.Scalar.Measurements.Stations
