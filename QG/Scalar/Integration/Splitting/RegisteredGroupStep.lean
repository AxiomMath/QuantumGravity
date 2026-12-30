import QG.Scalar.Scattering.DatedPackets.DatedColourPrefix
import QG.Scalar.Scattering.DatedPackets.DatedColourFloor
import QG.Scalar.Scattering.RadialRegistration

/-! A common upper bound on the energy transfer of each dated shell. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering
open Scattering.RadialRegistration (base)

set_option autoImplicit false

/-- A dated shell raises the free-energy ceiling by at most twice the common width. -/
theorem groupShell_step {N : ℕ} {c : Constants} (w : SplittingWindows N c)
    (U : ℕ → Op completedHilbert) (i : ℕ) {d : ℝ} {v : completedHilbert.E}
    (hv : boundedEnergy (base c) d v) :
    boundedEnergy (base c) (d + 2 * w.C₁) (w.datedShell completedSectors U i v) := by
  let r := (2 : ℝ) ^ (w.d + i)
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hC₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  have hC₂ : 0 < w.C₂ := (mul_pos (by norm_num) (sq_pos_of_pos c.quantum)).trans_le w.square
  have hE : 0 < w.C₁ / r := div_pos hC₁ hr₀
  have hSq : 0 < w.C₂ / r ^ 2 := div_pos hC₂ (sq_pos_of_pos hr₀)
  let E : Spectrum completedHilbert := (base c).F.energy
  let M := w.datedShell completedSectors U i
  have hWindow := wickVertexDyadic_outputWindow E M (mul_nonneg (by norm_num) hE.le)
    (fun hp hq hgap => (wickVertexShellOrdered_transfer completedSectors c.hbar hE hSq
      (wickVertexDyadic_physicalSymmetry completedSectors (U i + (U i).adjoint))).1 hp hq hgap) d
  have hSmall : boundedEnergy (base c) (d + 2 * (w.C₁ / r)) (M v) := by
    change E.P (Iic d) v = v at hv
    change E.P (Iic (d + 2 * (w.C₁ / r))) (M v) = M v
    have hEval : E.P (Iic (d + 2 * (w.C₁ / r))) (M (E.P (Iic d) v)) = M (E.P (Iic d) v) :=
      DFunLike.congr_fun hWindow v
    rwa [hv] at hEval
  exact boundedEnergy_mono (by linarith only [div_le_self hC₁.le hr]) hSmall


end QG.Scalar.Integration.RegisteredSplitting
