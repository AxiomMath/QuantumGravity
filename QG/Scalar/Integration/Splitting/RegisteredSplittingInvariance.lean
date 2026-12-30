import QG.Scalar.Integration.Splitting.RegisteredSplittingMotion
import QG.Scalar.Scattering.Products.PoleRotation

/-! Full equivariance of the specified chronological rotation on the completed sectors.
Both limits use the identical window operators. -/

noncomputable section

open Filter Set MeasureTheory
open scoped InnerProductSpace ContDiff

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering Witness Canonical.RadialDelay
open NormedSpace
open Scattering.RadialRegistration (base)
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- The physical motion law follows from the two limits in the rotation
itself. It requires no hypothesis on scattering or on the installed fit. -/
theorem equivariant {N : ℕ} {c : Constants} {w : SplittingWindows N c}
    {C : WickVertexCubeFamily N} {R : WickShellRamp} {ρ : ℝ → ℝ}
    {Z : Unitary completedHilbert completedHilbert}
    (hZ : w.Rotation C R ρ completedSectors Z) :
    (elementaryBoundary c).boundary.symmetry.equivariant Z := by
  obtain ⟨U, Y, V, hU, hY, hV, hProduct⟩ := hZ
  let r (n : ℕ) := (2 : ℝ)^(w.d+n)
  let ℓ (n : ℕ) := wickVertexDyadicStageLength (w.J n)
  let D (j : ℕ) := (2*w.C₁+1)*((j : ℝ)+1)
  let T (i : Fin 2) (j n : ℕ) := wickVertexDyadic_projectedShell completedSectors
    c.hbar (w.C₁/r n) (w.C₂/(r n)^2) (U i j n + (U i j n).adjoint)
  have hℓ (n : ℕ) : 1 ≤ ℓ n := by
    have hlog := Real.log_nonneg (show 1 ≤ w.J n by linarith only [(w.stage n).1])
    unfold ℓ wickVertexDyadicStageLength
    linarith only [Real.log_nonneg (show 1 ≤ 1+Real.log (w.J n) by linarith only [hlog])]
  have hr (n : ℕ) : 0 < r n := pow_pos (by norm_num) _
  have h₀ (i : Fin 2) (j n : ℕ) : T i j n (base c).F.o = 0 := by
    change T i j n completedSectors.vac = 0
    exact projected_vacuum C c R ρ (hr n) (hℓ n)
      (w.I n) (w.meets n) completedSectors (w.cap n) (w.F n) (w.bounded n)
      (w.cutoff n) (D j) (w.C₁/r n) (w.C₂/(r n)^2) (U i j n) (hU i j n)
  have hm (i : Fin 2) (j n : ℕ) (M : RadialMotion) :
      Function.Commute (Complex.I • T i j n : Op completedHilbert) (M.act (base c)) :=
    projected_motion C c R ρ (r n) (ℓ n) (w.I n) (w.cap n) (w.F n)
      (D j) (w.C₁/r n) (w.C₂/(r n)^2) (U i j n) (hU i j n) M
  have hp (i : Fin 2) (k : ℕ) (t : ℝ) : Preserves (base c) (Y i k t) := by
    apply Preserves.limit (x := base c) (V := Y i k t)
      (fun j => finite_preserves (x := base c)
        (s := wickVertexDyadic_colourBlockPrefix w.d i k) (T := T i j) (h₀ i j) (hm i j) t)
    exact hY i k t
  have h (i : Fin 2) (t : ℝ) : Preserves (base c) (V i t) := by
    apply Preserves.limit (x := base c) (U := fun k => Y i k (-t/c.hbar))
    · exact fun k => hp i k (-t/c.hbar)
    · exact fun v => (hV i v).tendsto_at t
  rw [hProduct]
  change (base c).θ.boundary.symmetry.equivariant ((V 0 1).trans (V 1 1))
  exact ((h 0 1).product (h 1 1)).equivariant

end QG.Scalar.Integration.RegisteredSplitting
