import QG.Scalar.Dynamics.Einstein.Rotations.TinyCountShell
import QG.Scalar.Dynamics.Einstein.Rotations.TinySum
import QG.Scalar.Dynamics.Einstein.Rotations.TinyTruncate
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationPrefixGroup

/-! The applied estimate on the exact chronological product of the two colours. -/

noncomputable section

open Filter NormedSpace
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Scattering
open Scattering.RadialRegistration (base)
open private exponentialGroup_sub_le from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationPrefixGroup

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- On the original simultaneously capped input, an active colour can
only use the energy tail of the shell series. The bound is independent
of both cutoffs in the two defining strong limits. -/
theorem tiny_flow_increment {c : Constants} {N : ℕ}
    (C : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (Z : Unitary completedHilbert completedHilbert)
    (hZ : w.Rotation C R ρ completedSectors Z) :
    ∃ K ≥ (0 : ℝ), ∀ {B : ℝ}, 0 < B → ∀ {m : ℕ} {v : completedHilbert.E},
      finiteCount (base c) m v → boundedEnergy (base c) B v →
      ‖Z v - v‖ ≤ K * B^(7/8 : ℝ) * ((m : ℝ)+1)^2 * ‖v‖ := by
  obtain ⟨K, hK, hShell⟩ := tiny_count_shell C c R hρ hρ₀ hρ₁ w
  obtain ⟨P, hP, hSum⟩ := tiny_sum_shells w
  obtain ⟨U, W, V, hU, hW, hV, rfl⟩ := hZ
  let t := -1/c.hbar
  refine ⟨2 * |t| * P * K, by positivity, ?_⟩
  intro B hB m v hCount hEnergy
  let r (n : ℕ) := (2 : ℝ)^(w.d+n)
  let D (j : ℕ) := (2*w.C₁+1)*((j : ℝ)+1)
  have hC₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  have hD (j : ℕ) : 0 ≤ D j := by dsimp only [D]; positivity
  let g (i : Fin 2) (j n : ℕ) := wickVertexDyadic_projectedShell completedSectors c.hbar
    (w.C₁/r n) (w.C₂/(r n)^2) (U i j n + (U i j n).adjoint)
  let A (i : Fin 2) (M j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M, g i j n
  let a := K * ((m : ℝ)+1)^2 * ‖v‖
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hSelf (i : Fin 2) (M j : ℕ) : IsSelfAdjoint (A i M j) := by
    unfold A
    rw [IsSelfAdjoint, star_sum]
    refine Finset.sum_congr rfl fun n _ => wickVertexDyadic_projectedShell_selfAdjoint
      completedSectors c.hbar (w.C₁/r n) (w.C₂/(r n)^2) _ ?_
    change star (U i j n + star (U i j n)) = U i j n + star (U i j n)
    rw [star_add, star_star, add_comm]
  have hPrefix (i : Fin 2) (M j : ℕ) :
      ‖A i M j v‖ ≤ P * B^(7/8 : ℝ) * a := by
    dsimp only [A]
    rw [sum_apply]
    refine (norm_sum_le _ _).trans (hSum ha hB (fun n => ‖g i j n v‖) _ ?_ ?_)
    · intro n
      obtain ⟨F, T, hF, hT, hAgree⟩ := tiny_shell_truncate C R hρ hρ₀ hρ₁ w n (hD j)
        (U i j n) m (hU i j n)
      exact (congrArg norm (hAgree v hCount)).le.trans
        (hShell n (hD j) m F hF T hT v hCount)
    · intro n hBelow
      exact (congrArg norm (tiny_shell_floor C R ρ w n (D j) (U i j n)
        (hU i j n) hEnergy hBelow)).trans norm_zero
  have hColour (i : Fin 2) :
      ‖V i 1 v - v‖ ≤ |t| * (P * B^(7/8 : ℝ) * a) := by
    apply le_of_tendsto' ((((hV i v).tendsto_at 1).sub tendsto_const_nhds).norm)
    intro M
    apply le_of_tendsto' (((hW i M t v).sub tendsto_const_nhds).norm)
    intro j
    have hMove := exponentialGroup_sub_le (A i M j) (hSelf i M j) t v
    rw [BoundedInteraction.Group.exponentialGroup_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul] at hMove
    exact hMove.trans (mul_le_mul_of_nonneg_left (hPrefix i M j) (abs_nonneg t))
  rw [LinearIsometryEquiv.trans_apply]
  calc
    _ ≤ ‖V 1 1 (V 0 1 v) - V 1 1 v‖ + ‖V 1 1 v - v‖ := by
      simpa only [dist_eq_norm] using dist_triangle (V 1 1 (V 0 1 v)) (V 1 1 v) v
    _ ≤ |t| * (P * B^(7/8 : ℝ) * a) + |t| * (P * B^(7/8 : ℝ) * a) := by
      rw [← map_sub, (V 1 1).norm_map]
      exact add_le_add (hColour 0) (hColour 1)
    _ = _ := by dsimp only [a]; ring

end QG.Scalar.Dynamics.Einstein
