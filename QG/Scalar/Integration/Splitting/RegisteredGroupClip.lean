import QG.Scalar.Integration.Splitting.RegisteredGroupStep
import QG.Scalar.Fields.Newton.Profiles.NewtonColourWindows

/-! Exact compression and right support of a left-clipped dated shell. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Compression gives the smaller window, and its left cutoff requires
inputs only through the common energy transfer ceiling. -/
theorem groupShell_clip {N : ℕ} {c : Constants} {C : WickVertexCubeFamily N}
    {R : WickShellRamp} {ρ : ℝ → ℝ} {w : SplittingWindows N c}
    {U : ℝ → ℕ → Op completedHilbert} (hU : NewtonColourWindows C R ρ w U)
    (i : ℕ) {D L : ℝ} (hD : 0 ≤ D) (hL : D + 2 * w.C₁ ≤ L) :
    let P : Op completedHilbert := (base c).F.energy.P (Iic D)
    let A (d : ℝ) := w.datedShell completedSectors (U d) i
    let Q : Op completedHilbert := (base c).F.energy.P (Iic (D + 2 * w.C₁))
    P * A L * P = A D ∧ P * A L * Q = P * A L := by
  intro P A Q
  let E : Spectrum completedHilbert := (base c).F.energy
  have hC₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  have hDL : D ≤ L := by linarith
  constructor
  · let s := (2 : ℝ) ^ (w.d + i)
    rw [mul_assoc]
    exact wickVertexDyadic_projectedWindowCompatibility C c R ρ s
      (wickVertexDyadicStageLength (w.J i)) (w.I i) completedSectors
      (w.cap i) (w.F i) (w.C₁ / s) (w.C₂ / s ^ 2) hDL (U D i) (U L i)
      (hU D hD i) (hU L (hD.trans hDL) i)
  · have hP (v : completedHilbert.E) : boundedEnergy (base c) D (P v) := by
      change (E.P (Iic D) * E.P (Iic D)) v = E.P (Iic D) v
      rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
    have hStep : Q * (A L * P) = A L * P := by
      apply ContinuousLinearMap.ext
      intro v
      change Q (A L (P v)) = A L (P v)
      exact groupShell_step w (U L) i (d := D) (v := P v) (hP v)
    have hAStar : IsSelfAdjoint (A L) := by
      apply wickVertexDyadic_projectedShell_selfAdjoint
      change star (U L i + star (U L i)) = U L i + star (U L i)
      rw [star_add, star_star, add_comm]
    have hPStar : IsSelfAdjoint P := E.symm _ measurableSet_Iic
    have hQStar : IsSelfAdjoint Q := E.symm _ measurableSet_Iic
    change P * A L * Q = P * A L
    simpa only [star_mul, hAStar.star_eq, hPStar.star_eq, hQStar.star_eq] using
      congrArg star hStep

end QG.Scalar.Integration.RegisteredSplitting
