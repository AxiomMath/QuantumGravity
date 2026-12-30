import QG.Scalar.Integration.ClockLines.RegisteredLineInverseMinimum

/-! The first inverse power preserves a cut on which the energy graph is stable. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Spectral
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open private lineInverse_operatorGraph from QG.Scalar.Integration.ClockLines.RegisteredLineInverseMinimum

set_option autoImplicit false

/-- If the operator graph is defined on an orthogonal cut and takes values in
that cut, its first inverse power preserves the cut. -/
theorem lineInverse_cut {H : Hilbert} (C : Spectrum H) (hC : C.nonnegative)
    (P : Op H) (hP : IsStarProjection P)
    (stable : ∀ u, P u = u → ∃ y, Graph C.operator u y ∧ P y = y)
    (v : H.E) (hv : P v = v) : P (inversePower C 1 v) = inversePower C 1 v := by
  let z := inversePower C 1 v
  have hFix (u : H.E) : P (P u) = P u := DFunLike.congr_fun hP.isIdempotentElem u
  have hMove (u w : H.E) : ⟪P u, w⟫_ℂ = ⟪u, P w⟫_ℂ := by
    simpa only [hP.isSelfAdjoint.adjoint_eq] using P.adjoint_inner_left w u
  have hSym := symmetricOfSelfAdjoint (C.real id measurable_id)
  have hz : Graph C.operator z (v - z) := lineInverse_operatorGraph C hC v
  obtain ⟨y, hy, hyP⟩ := stable (P z) (hFix z)
  have hyEq : y = v - P z := by
    apply ext_inner_right ℂ
    intro w
    obtain ⟨t, ht, htP⟩ := stable (P w) (hFix w)
    calc
      ⟪y, w⟫_ℂ = ⟪y, P w⟫_ℂ := by rw [← hMove, hyP]
      _ = ⟪P z, t⟫_ℂ := symmetricPair hSym hy ht
      _ = ⟪z, t⟫_ℂ := by rw [hMove, htP]
      _ = ⟪v - z, P w⟫_ℂ := (symmetricPair hSym hz ht).symm
      _ = ⟪v - P z, w⟫_ℂ := by rw [← hMove, map_sub, hv]
  have hPower := (powerOne C (P z) (v - P z)).mpr (hyEq ▸ hy)
  rw [sub_add_cancel] at hPower
  exact ((inversePowerGraph hC zero_le_one (P z) v).mp hPower).symm

end QG.Scalar.Integration.RegisteredClockBlocks
