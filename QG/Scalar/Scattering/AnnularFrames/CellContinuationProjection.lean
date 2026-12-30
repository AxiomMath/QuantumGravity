import QG.Scalar.Scattering.AnnularFrames.CellContinuationLabels

/-! Installation on exact words whose initial preparations and whole factors
are controlled on the original Fock carrier. -/

noncomputable section

open Set

namespace QG.Scalar.Scattering.AnnularFrame

open ScalarModel Canonical Canonical.RadialDelay Canonical.UpperClock Canonical.CellFrame

/-- Finite menus on a dense set suffice if the approximants are unitaries.
The family may include both each installed operator and its adjoint. -/
theorem precompactUnitaryFamily_of_dense_finite_prefix {H : Hilbert} {ι : Type*}
    (U : ι → Unitary H H) {D : Set H.E} (hD : Dense D)
    (h : ∀ v ∈ D, ∀ ε > 0, ∃ n : ℕ, ∃ R : Fin n → Unitary H H,
      ∀ a, ∃ j, dist (U a v) (R j v) < ε) : PrecompactUnitaryFamily (range U) := by
  refine precompactUnitaryFamily_of_finite_prefix U fun v ε hε => ?_
  obtain ⟨w, hw, hvw⟩ := Metric.mem_closure_iff.mp (hD v) (ε / 3) (by positivity)
  obtain ⟨n, R, hR⟩ := h w hw (ε / 3) (by positivity)
  refine ⟨n, fun j => unitaryOp (R j), fun a => ?_⟩
  obtain ⟨j, hj⟩ := hR a
  refine ⟨j, ?_⟩
  change dist (U a v) (R j v) < ε
  have ht := dist_triangle4 (U a v) (U a w) (R j w) (R j v)
  rw [(U a).isometry.dist_eq, (R j).isometry.dist_eq, dist_comm w v] at ht
  linarith

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
  {d : Design c M} {V : CellReserve.Data x M ϑ} (F : Fit d V)

/-- Bounded compositions of elementary factors bound the actual whole
factors. The prefix itself still uses its original sign and continuation. -/
theorem exists_fittedContinuationProjection_of_wholeFactors {ι : Type*}
    {high : ℝ} (hHigh : M.B ≤ high) (massFloor : ℝ) (N : ℕ → ℕ)
    (U : ℕ → Bool → ι → ℕ → Unitary x.H x.H) (K : ℕ → Bool → Set x.H.E)
    (S : ℕ → Set (Unitary x.H x.H)) (pieces : ℕ → ℕ)
    (hK : ∀ i b, TotallyBounded (K i b)) (hS : ∀ i, PrecompactUnitaryFamily (S i))
    (hU : ∀ i k, k < N i → ∀ b a, U i b a k ∈ continuationWholeFactors (S i) (pieces i)) :
    ∃ D : ℕ → ℕ,
      let Qa := fittedPolynomialProjection F massFloor high D
      spatiallyEquivariant x Qa ∧
      (∀ j u, u ∈ fittedContinuationList F j N
          (fun i b a k => unitaryOp (U i b a k)) K →
        ‖fittedSourceCut F massFloor high j u - cellProjection x M j (Qa u)‖ <
          Real.exp (-((2 : ℝ) ^ fittedCellLayer M j))) ∧
      (fittedSourceFrame F massFloor high (fittedPolynomialTests D)).projects x Qa ∧
      decaysOnFree x Qa := by
  refine exists_fittedContinuationProjection F hHigh massFloor N _ K hK ?_ ?_
  · intro i k _ b a
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖U i b a k v‖ ≤ 1 * ‖v‖
    rw [(U i b a k).norm_map, one_mul]
  · intro i k hk v
    refine ((hS i).wholeFactors (pieces i) v).subset ?_
    rintro _ ⟨⟨b, a⟩, rfl⟩
    exact ⟨U i b a k, hU i k hk b a, rfl⟩

end QG.Scalar.Scattering.AnnularFrame
