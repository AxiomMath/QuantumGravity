import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalGroup
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedReference

/-! Fixed energy compression of the literal prefixes of the Newton rotation. -/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Recognition Scattering Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The projected windows at a fixed energy clip converge to the compressed
Stone row on every finite-count vector supported by that clip. -/
theorem newton_ray_compression {c : Constants} {N q j₀ : ℕ} {ε : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C q ε j₀ W}
    {D : Bool → NewtonLocalGroup c} (rotation : NewtonLocalRotation Z D)
    (i : Bool) (m : ℕ) (v : completedHilbert.E) (hv : finiteCount (base c) m v) (E : ℝ) :
    let w := Z.window
    let r (n : ℕ) := (2 : ℝ)^(w.d+n)
    let ℓ (n : ℕ) := wickVertexDyadicStageLength (w.J n)
    let P : Op completedHilbert := (base c).F.energy.P (Iic E)
    P v = v → ∀ U : ℕ → Op completedHilbert,
      (∀ n u z, ⟪u, U n z⟫_ℂ =
        wickVertexDyadic_windowForm C c (ramp c) (profile c) (r n) (ℓ n) (w.I n)
          completedSectors (w.cap n) (w.F n) E u z) →
      Tendsto (fun k => ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d (if i then 1 else 0) k,
        wickVertexDyadic_projectedShell completedSectors c.hbar (w.C₁/r n) (w.C₂/(r n)^2)
          (U n + (U n).adjoint) v) atTop (𝓝 (P ((D i).row m v))) := by
  intro w r ℓ P hP U hU
  obtain ⟨F, hF, hLimit⟩ := rotation.2.2
  have hWidth : 0 < 2*w.C₁+1 := by linarith only [w.energy, c.quantum]
  refine ((P.continuous.tendsto _).comp (hLimit i m v hv)).congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (E/(2*w.C₁+1))]
    with k hk
  have hClip : E ≤ (2*w.C₁+1)*(((k+1 : ℕ) : ℝ)+1) := calc
    _ ≤ (k : ℝ)*(2*w.C₁+1) := (div_le_iff₀ hWidth).mp hk
    _ ≤ _ := by
      rw [mul_comm (k : ℝ)]
      exact mul_le_mul_of_nonneg_left (by push_cast; linarith) hWidth.le
  change P (newtonLocalPrefix w F (if i then 1 else 0) k (k+1) v) = _
  simp only [newtonLocalPrefix, _root_.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro n _
  let A := wickVertexDyadic_projectedShell completedSectors c.hbar (w.C₁/r n) (w.C₂/(r n)^2)
  let f := F (if i then 1 else 0) (k+1) n
  have hCompress := wickVertexDyadic_projectedWindowCompatibility C c (ramp c) (profile c)
    (r n) (ℓ n) (w.I n) completedSectors (w.cap n) (w.F n)
    (w.C₁/r n) (w.C₂/(r n)^2) hClip (U n) f (hU n) (hF _ _ n)
  have hApply := DFunLike.congr_fun hCompress v
  change P (A (f + f.adjoint) (P v)) = A (U n + (U n).adjoint) v at hApply
  rw [hP] at hApply
  exact hApply

end QG.Scalar.Laboratory
