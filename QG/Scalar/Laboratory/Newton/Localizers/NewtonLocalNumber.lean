import QG.Scalar.Integration.Splitting.RegisteredSplittingSelection
import QG.Scalar.Integration.Splitting.RegisteredSplittingOrders

/-! Uniform number bounds on the actual signed partial splitting colours. -/

noncomputable section

open Filter NormedSpace
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Scattering Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredSplitting
open private stage from QG.Scalar.Integration.Splitting.RegisteredSplittingOrders

set_option autoImplicit false

set_option maxHeartbeats 1000000 in
/-- The two partial physical colours of the chosen rotation preserve the
order-eight number graph with one constant for all signed unit times. -/
theorem newton_local_number {c : Constants} {N q j₀ : ℕ} {ε : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} (X : Choice c C q ε j₀ W) :
    let w := X.window
    let r (n : ℕ) := (2 : ℝ)^(w.d+n)
    let ℓ (n : ℕ) := wickVertexDyadicStageLength (w.J n)
    let D (j : ℕ) := (2*w.C₁+1)*((j : ℝ)+1)
    let A := (completedSectors.fock c.hbar).number
    ∃ (U : Fin 2 → ℕ → ℕ → Op completedHilbert)
      (Y : Fin 2 → ℕ → ℝ → Unitary completedHilbert completedHilbert)
      (V : Fin 2 → ℝ → Unitary completedHilbert completedHilbert),
      (∀ i j n u v, ⟪u, U i j n v⟫_ℂ =
        wickVertexDyadic_windowForm C c (ramp c) (profile c) (r n) (ℓ n) (w.I n)
          completedSectors (w.cap n) (w.F n) (D j) u v) ∧
      (∀ i M (t : ℝ) (u : completedHilbert.E),
        let B (j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M,
          wickVertexDyadic_projectedShell completedSectors c.hbar (w.C₁/r n) (w.C₂/(r n)^2)
            (U i j n + (U i j n).adjoint)
        Tendsto (fun j => exp (((t : ℂ) * Complex.I) • B j) u) atTop (𝓝 (Y i M t u))) ∧
      (∀ i (u : completedHilbert.E),
        TendstoUniformly (fun M t => Y i M (-t/c.hbar) u) (fun t => V i t u) atTop) ∧
      X.inner.map = (V 0 1).trans (V 1 1) ∧
      (∀ n, w.cap n ≤ 2*⌊(r n)^2*(w.J n)^(-1/8 : ℝ)⌋₊) ∧
      ∃ K > (0 : ℝ), ∀ (i : Fin 2) (t : ℝ), |t| ≤ 1 →
        ∀ {u z : completedHilbert.E}, Graph (A.power 8) u z →
          A.graphBound 8 (V i t u) (K * ‖z‖) := by
  intro w r ℓ D A
  obtain ⟨U, Y, V, hU, hY, hV, hZ⟩ := X.rotation
  obtain ⟨B, hB, hStage⟩ := stage X.scheduled X.start
  obtain ⟨K, hK, hFlow⟩ := wickVertexDyadic_physicalColour_numberGraph C c (ramp c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 8
  have hℓ (n : ℕ) : 1 ≤ ℓ n := by
    have hlog := Real.log_nonneg (show 1 ≤ w.J n by linarith [(w.stage n).1])
    unfold ℓ wickVertexDyadicStageLength
    linarith [Real.log_nonneg (show 1 ≤ 1+Real.log (w.J n) by linarith)]
  have hC₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  have hD (j : ℕ) : 0 ≤ D j := by dsimp only [D]; positivity
  refine ⟨U, Y, V, hU, hY, hV, hZ, X.scheduled.cap_bound, Real.exp (K*B), Real.exp_pos _, ?_⟩
  intro i t ht u z hu
  obtain ⟨y, hy, hyNorm⟩ := hFlow completedSectors w.d ℓ w.I w.cap w.F D hD i
    (fun n => w.C₁ / r n) (fun n => w.C₂ / (r n)^2) hB.le hℓ w.meets w.bounded hStage
    (U i) (hU i) (Y i) (V i) (hY i) (hV i) (by norm_num) (by norm_num) t hu
  refine ⟨y, hy, hyNorm.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg z))⟩
  apply Real.exp_le_exp.mpr
  simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (mul_nonneg hK hB.le)

end QG.Scalar.Laboratory
