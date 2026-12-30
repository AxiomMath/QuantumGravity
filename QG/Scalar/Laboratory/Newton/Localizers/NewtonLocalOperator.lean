import QG.Scalar.Scattering.RadialRegistration
import QG.Spectral.Core

/-! Bounded representatives of the local generator after the number cut. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition QG.Spectral
open Scattering.RadialRegistration (base)

set_option autoImplicit false

/-- Restricting the local generator to the range of the input number
projection gives a bounded operator on the full Hilbert space, with the
same price as on the cut. -/
theorem newton_local_operator (c : Constants) (G : Spectrum completedHilbert)
    {C : ℝ} (hC : 0 ≤ C)
    (hStep : ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      ∃ y, Graph G.operator v y ∧ ‖y‖ ≤ C*((n : ℝ)+1)*‖v‖) :
    ∃ F : ℕ → Op completedHilbert, ∀ n, ‖F n‖ ≤ C*((n : ℝ)+1) ∧
      ∀ v, Graph G.operator ((base c).F.number.P (Iic (n : ℝ)) v) (F n v) := by
  let N : Spectrum completedHilbert := (base c).F.number
  have hCut (n : ℕ) : ∃ T : Op completedHilbert, ‖T‖ ≤ C*((n : ℝ)+1) ∧
      ∀ v, Graph G.operator (N.P (Iic (n : ℝ)) v) (T v) := by
    let P := N.P (Iic (n : ℝ))
    have hCount (v : completedHilbert.E) : finiteCount (base c) n (P v) := by
      change (N.P (Iic (n : ℝ)) * N.P (Iic (n : ℝ))) v = P v
      rw [← N.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
    have hColumn (v : completedHilbert.E) := hStep n (P v) (hCount v)
    have hDomain (v : completedHilbert.E) : P v ∈ G.operator.domain :=
      (hColumn v).choose_spec.1.choose
    let L := G.operator.toFun.comp (P.toLinearMap.codRestrict G.operator.domain hDomain)
    have hGraph (v : completedHilbert.E) : Graph G.operator (P v) (L v) := ⟨hDomain v, rfl⟩
    have hPrice : 0 ≤ C*((n : ℝ)+1) := by positivity
    have hBound (v : completedHilbert.E) : ‖L v‖ ≤ C*((n : ℝ)+1)*‖v‖ := by
      rw [graphUnique (hGraph v) (hColumn v).choose_spec.1]
      exact (hColumn v).choose_spec.2.trans (mul_le_mul_of_nonneg_left
        ((fromSpectral N).contract measurableSet_Iic v) hPrice)
    exact ⟨L.mkContinuous _ hBound, L.mkContinuous_norm_le hPrice hBound, hGraph⟩
  choose F hF using hCut
  exact ⟨F, hF⟩

end QG.Scalar.Laboratory
