import QG.Scalar.Integration.Splitting.RegisteredSplittingOrders
import QG.Scalar.Integration.Splitting.RegisteredSplittingSelection
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalAdjacent

/-! Uniform finite-count bounds on the literal local colour prefixes. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Recognition Scattering Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting
open private stage from QG.Scalar.Integration.Splitting.RegisteredSplittingOrders
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock

set_option autoImplicit false

/-- Each literal finite prefix is self-adjoint and raises the count ceiling
by at most one, with a common linear bound for both colours and all prefixes
and energy windows. -/
theorem newton_local_prefix {c : Constants} {N q j₀ : ℕ} {ε : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} (X : Choice c C q ε j₀ W)
    (U : Fin 2 → ℕ → ℕ → Op completedHilbert) :
    let w := X.window
    let r (n : ℕ) := (2 : ℝ)^(w.d+n)
    let ℓ (n : ℕ) := wickVertexDyadicStageLength (w.J n)
    let D (j : ℕ) := (2*w.C₁+1)*((j : ℝ)+1)
    (∀ i j n u v, ⟪u, U i j n v⟫_ℂ =
      wickVertexDyadic_windowForm C c (ramp c) (profile c) (r n) (ℓ n) (w.I n)
        completedSectors (w.cap n) (w.F n) (D j) u v) →
    ∃ K ≥ (0 : ℝ), ∀ (i : Fin 2) (M j : ℕ),
      let A := ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M,
        wickVertexDyadic_projectedShell completedSectors c.hbar (w.C₁/r n) (w.C₂/(r n)^2)
          (U i j n + (U i j n).adjoint)
      IsSelfAdjoint A ∧ ∀ (n : ℕ) (v : completedHilbert.E), finiteCount (base c) n v →
        finiteCount (base c) (n+1) (A v) ∧ ‖A v‖ ≤ K*((n : ℝ)+1)*‖v‖ := by
  intro w r ℓ D hU
  obtain ⟨B, hB, hStage⟩ := stage X.scheduled X.start
  obtain ⟨K, hK, hPrefix⟩ := wickVertexDyadic_numberRelative_prefix C c (ramp c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 1
  have hℓ (n : ℕ) : 1 ≤ ℓ n := by
    have hLog := Real.log_nonneg (show 1 ≤ w.J n by linarith [(w.stage n).1])
    unfold ℓ wickVertexDyadicStageLength
    linarith [Real.log_nonneg (show 1 ≤ 1+Real.log (w.J n) by linarith)]
  have hC₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  have hD (j : ℕ) : 0 ≤ D j := by dsimp only [D]; positivity
  refine ⟨2*(K*B), by positivity, ?_⟩
  intro i M j A
  let s := wickVertexDyadic_colourBlockPrefix w.d i M
  let T (n : ℕ) := wickVertexDyadic_projectedShell completedSectors c.hbar
    (w.C₁/r n) (w.C₂/(r n)^2) (U i j n + (U i j n).adjoint)
  have hSelf : IsSelfAdjoint A := by
    change IsSelfAdjoint (∑ n ∈ s, T n)
    apply isSelfAdjoint_sum
    intro n _
    apply wickVertexDyadic_projectedShell_selfAdjoint
    change star (U i j n + star (U i j n)) = U i j n + star (U i j n)
    rw [star_add, star_star, add_comm]
  have hBand (a b : ℕ) (hab : ¬(a+1 = b ∨ b+1 = a)) :
      (countNumberSector completedSectors a).comp (A.comp (countNumberSector completedSectors b)) = 0 := by
    let P := countNumberSector completedSectors
    change P a * ((∑ n ∈ s, T n) * P b) = 0
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    exact wickVertexDyadic_projectedWindow_nonadjacent C c (ramp c) (profile c)
      (r n) (ℓ n) (w.I n) completedSectors (w.cap n) (w.F n) (D j)
      (w.C₁/r n) (w.C₂/(r n)^2) (U i j n) (hU i j n) (fun ⟨k, hk⟩ => hab (by omega))
  have hComm (L : ℝ) (hL : 0 < L) (v : completedHilbert.E) :
      let F := (completedSectors.fock c.hbar).number.bounded
        (fun z => wickVertexDyadic_homogeneousCut 1 L (1+|z|))
      ‖F (A v) - A (F v)‖ ≤ (K*B) * ‖F v‖ :=
    hPrefix completedSectors w.d ℓ s w.I w.cap w.F (hD j) hB.le
      (fun n _ => hℓ n) (fun n _ => w.meets n) w.bounded (fun n _ => hStage n)
      (U i j) (hU i j) (fun n => w.C₁/r n) (fun n => w.C₂/(r n)^2)
      zero_le_one (by norm_num) hL v
  exact ⟨hSelf, newton_local_adjacent c A (mul_nonneg hK hB.le) hBand hComm⟩

end QG.Scalar.Laboratory
