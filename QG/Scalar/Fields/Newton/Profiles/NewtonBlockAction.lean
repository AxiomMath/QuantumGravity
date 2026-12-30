import QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseShellTrial
import QG.Spectral.Compact

/-! The bounded coarse trial acts by the full shell graph on low free columns. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering QG.Spectral
open private coarseFreeEnergy_selfAdjoint from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial

set_option autoImplicit false

/-- On the free cut at `2 * b`, the coarse trial before its square term
agrees with the full free-plus-interaction graph. -/
theorem newton_block_action {c : Constants} (x : Realized c)
    {C : ℕ → Op x.H} {a ζ : ℝ} (D : TrialShellBounds x.F.energy C a ζ)
    {b : ℝ} (hb : 0 < b) (v : x.H.E) (hv : x.F.energy.P (Iic (2 * b)) v = v) :
    Graph D.operator v ((coarseFreeEnergy x b + D.compression (32 * b)) v) := by
  have hle : 2 * b ≤ 32 * b := by linarith
  have hmul : x.F.energy.P (Iic (32 * b)) * x.F.energy.P (Iic (2 * b)) =
      x.F.energy.P (Iic (2 * b)) := by
    rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic,
      inter_eq_right.mpr (Iic_subset_Iic.mpr hle)]
  have hfixed : x.F.energy.P (Iic (32 * b)) v = v := by
    simpa only [mul_apply_eq_comp, hv] using DFunLike.congr_fun hmul v
  have hfree := coarseFreeEnergy_graph x hb v
  rw [hfixed] at hfree
  let u : x.F.energy.operator.domain := ⟨v, hfree.choose⟩
  have hcomp : D.compression (32 * b) v = D.interaction u :=
    D.compression_eq_interaction (ℓ := 2 * b) (by linarith) hle u hv
  refine ⟨hfree.choose, ?_⟩
  change x.F.energy.operator u + D.interaction u =
    coarseFreeEnergy x b v + D.compression (32 * b) v
  rw [hcomp, hfree.choose_spec]

private theorem projected_block_action {c : Constants} (x : Realized c)
    {C : ℕ → Op x.H} {a ζ : ℝ} (D : TrialShellBounds x.F.energy C a ζ)
    {b : ℝ} (hb : 0 < b) (U : Op x.H) (hU : IsSelfAdjoint U)
    (hcut : x.F.energy.P (Iic (2*b)) * U = U)
    {v w : x.H.E} (hv : Graph D.operator v w) :
    U w = U ((coarseFreeEnergy x b + D.compression (32*b)) v) := by
  let M := coarseFreeEnergy x b + D.compression (32*b)
  have hM : IsSelfAdjoint M :=
    (coarseFreeEnergy_selfAdjoint x hb).add (D.compression_selfAdjoint (32*b))
  apply ext_inner_right ℂ
  intro t
  have hMU : Graph D.operator (U t) (M (U t)) :=
    newton_block_action x D hb (U t) (DFunLike.congr_fun hcut t)
  have hSymm := symmetricPair D.operator_symmetric hv hMU
  calc
    ⟪U w,t⟫_ℂ = ⟪w,U t⟫_ℂ := by rw [← U.adjoint_inner_right,hU.adjoint_eq]
    _ = ⟪v,M (U t)⟫_ℂ := hSymm
    _ = ⟪M v,U t⟫_ℂ := by rw [← M.adjoint_inner_right,hM.adjoint_eq]
    _ = ⟪U (M v),t⟫_ℂ := by rw [← U.adjoint_inner_right,hU.adjoint_eq]

end QG.Scalar.Fields
