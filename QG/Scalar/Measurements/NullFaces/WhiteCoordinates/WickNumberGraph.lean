import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WickNumberCore

/-! The Wick quadratic on the maximal one-plus-number graph. -/

noncomputable section
open Filter
open scoped BigOperators Topology

namespace QG.Scalar.Laboratory
open ScalarModel Oscillator

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}
variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

local notation "W" => weight hh U (powerWeight 1)

set_option maxHeartbeats 600000 in
private theorem wick_dense_weighted_core : DenseRange ((core hh U).comp W) := by
  refine Dense.mono (s₁ := Set.range (core hh U)) ?_ (dense_core hh U)
  rintro _ ⟨p, rfl⟩
  refine ⟨weight hh U (fun m => (powerWeight 1 m)⁻¹) p, ?_⟩
  change core hh U ((W * weight hh U (fun m => (powerWeight 1 m)⁻¹)) p) = core hh U p
  rw [← weight_mul]
  simp only [mul_inv_cancel₀ (powerWeight_pos _ _).ne', weight_one, Module.End.one_apply]

/-- The bounded core Wick action with the inverse input number weight absorbed. -/
def wickNumberBounded (K : WickKernel n) : Op H :=
  ((core hh U).comp (wickQuadratic hbar K)).extendOfNorm ((core hh U).comp W)

theorem wickNumberBounded_core (K : WickKernel n) (p : CorePoly n) :
    wickNumberBounded hh U K (core hh U (W p)) = core hh U (wickQuadratic hbar K p) :=
  LinearMap.extendOfNorm_eq (wick_dense_weighted_core hh U)
    ⟨_, wickQuadratic_core_bound hh U K⟩ p

theorem wickNumberBounded_bound (K : WickKernel n) :
    ‖wickNumberBounded hh U K‖ ≤ 6 * Real.sqrt (wickKernelSq K) :=
  LinearMap.opNorm_extendOfNorm_le (wick_dense_weighted_core hh U) (by positivity)
    (wickQuadratic_core_bound hh U K)

/-- Wick action on exactly the maximal spectral domain of one plus total occupation. -/
def wickNumberOp (K : WickKernel n) : PartialOp H :=
  ⟨(numberOp hh U 1).domain,
    (wickNumberBounded hh U K).toLinearMap.comp (numberOp hh U 1).toFun⟩

theorem wickNumberOp_graph (K : WickKernel n) {v w : H.E}
    (hw : Graph (numberOp hh U 1) v w) :
    Graph (wickNumberOp hh U K) v (wickNumberBounded hh U K w) := by
  obtain ⟨hv, rfl⟩ := hw
  exact ⟨hv, rfl⟩

theorem wickNumberOp_core (K : WickKernel n) (p : CorePoly n) :
    Graph (wickNumberOp hh U K) (core hh U p) (core hh U (wickQuadratic hbar K p)) := by
  rw [← wickNumberBounded_core hh U K p]
  exact wickNumberOp_graph hh U K (numberOp_poly hh U 1 p)

/-- The actual core action converges along every approximation in the number graph. -/
theorem wickNumberOp_core_limit (K : WickKernel n) {ι : Type*} {l : Filter ι}
    {p : ι → CorePoly n} {v w : H.E} (hw : Graph (numberOp hh U 1) v w)
    (hp : Tendsto (fun i => core hh U (W (p i))) l (𝓝 w)) :
    ∃ y, Graph (wickNumberOp hh U K) v y ∧
      Tendsto (fun i => core hh U (wickQuadratic hbar K (p i))) l (𝓝 y) :=
  ⟨_, wickNumberOp_graph hh U K hw,
    (((wickNumberBounded hh U K).continuous.tendsto _).comp hp).congr
      (fun i => wickNumberBounded_core hh U K (p i))⟩

theorem wickNumber_bound (K : WickKernel n) (u : (numberOp hh U 1).domain) :
    ‖wickNumberOp hh U K u‖ ≤
      6 * Real.sqrt (wickKernelSq K) * ‖numberOp hh U 1 u‖ :=
  ((wickNumberBounded hh U K).le_opNorm ((numberOp hh U 1) u)).trans
    (mul_le_mul_of_nonneg_right (wickNumberBounded_bound hh U K) (norm_nonneg _))

/-- Each output-row weight can be included in its kernel. The bound uses the
counting-measure sum of squared Hilbert--Schmidt norms over the whole family. -/
theorem wickNumber_rows_bound {ι : Type*} [Fintype ι] (K : ι → WickKernel n)
    (u : (numberOp hh U 1).domain) :
    ∑ j, ‖wickNumberOp hh U (K j) u‖ ^ 2 ≤
      36 * (∑ j, wickKernelSq (K j)) * ‖numberOp hh U 1 u‖ ^ 2 := by
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have h := pow_le_pow_left₀ (norm_nonneg _) (wickNumber_bound hh U (K j) u) 2
  have hK : 0 ≤ wickKernelSq (K j) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simpa only [mul_pow, Real.sq_sqrt hK, show (6 : ℝ)^2 = 36 by norm_num] using h

end QG.Scalar.Laboratory
