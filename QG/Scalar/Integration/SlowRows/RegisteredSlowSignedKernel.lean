import QG.Scalar.Integration.SlowRows.RegisteredSlowActions
import QG.Scalar.Integration.SlowRows.RegisteredSlowRaisePrice
import QG.Scalar.Integration.SlowRows.RegisteredSlowSymmetryPrice
import QG.Scalar.Integration.SlowRows.RegisteredSlowTail
import QG.Scalar.Integration.Splitting.RegisteredSplittingShell
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedAdjoint

/-! The finite three-count raising row yields the signed slow kernel. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open private countSpatial from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpatial
open private signed_motion from QG.Scalar.Integration.Splitting.RegisteredSplittingShell

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Taking the whole adjoint and applying physical symmetry gives the
priced kernel with motion and both finite-input split actions. -/
theorem slow_signed_kernel (c : Constants) (lo hi : ℝ) (k p : ℕ)
    (T : ℕ → Op completedHilbert) {C : ℝ} (hC : 0 ≤ C)
    (hAct : ∀ m, T m ∈ slowActions c)
    (hT : let N := slowAnnularCount c lo hi k
      ∀ m : ℕ, N.P {((m+3 : ℕ) : ℝ)} * T m * N.P {(m : ℝ)} = T m)
    (hNorm : ∀ m : ℕ, ‖T m‖ ≤ C * (1 + Real.log (r k)) ^ p *
      ((r k)⁻¹ * ((m : ℝ) ^ (3/2 : ℝ) + r k ^ (1/512 : ℝ) * m))) :
    SlowKernel c lo hi (2*C) p k (slowSigned (slowRaise k 3 T)) := by
  let U := slowRaise k 3 T
  have hU : U ∈ slowActions c := by
    unfold U slowRaise
    exact (slowActions c).sum_mem fun m _ => hAct m
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact SlowPrice.symmetry
      (slow_raise_price k 3 p (slowAnnularCount c lo hi k) T hC le_rfl hT hNorm)
      (by positivity)
  · apply wickVertexDyadic_physicalSymmetry_selfAdjoint
    change star (U + star U) = U + star U
    rw [star_add, star_star, add_comm]
  · intro M
    apply signed_motion c U _ M
    intro y v
    have hComm := DFunLike.congr_fun (hU.1 (-y)).eq v
    change U (countSpatial completedSectors c.hbar (-y) v) =
      countSpatial completedSectors c.hbar (-y) (U v) at hComm
    simpa only [countSpatial, translations_spectral, neg_neg] using hComm
  · intro n out
    have hCut : (base c).F.number.P (Set.Iic (n : ℝ)) = particleCut completedSectors n := rfl
    have hSplit := hU.2 (1 : ℂ) n out
    simp only [one_smul, ← hCut] at hSplit
    exact hSplit

end QG.Scalar.Integration.RegisteredSplitting
