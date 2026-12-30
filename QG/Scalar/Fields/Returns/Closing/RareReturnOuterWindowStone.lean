import QG.Scalar.Fields.Returns.Closing.RareReturnOuterWindowSupport
import Mathlib.Analysis.Calculus.MeanValue

/-! Kernel laws for the original outer colour and conversion groups,
including passage from cut generators to the installed order. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

variable {H : Hilbert}

/-- Eventual vanishing of the original cut-generator column gives the
zero graph column for any closed Stone generator receiving that column.
The projected states may be taken from the same exhaustion. -/
theorem rareReturn_outer_generator_zero_of_limits {G : Spectrum H} {v : H.E}
    {vCut gCut : ℕ → H.E} (hV : Tendsto vCut atTop (𝓝 v))
    (hG : ∀ᶠ n in atTop, Graph G.operator (vCut n) (gCut n))
    (hZero : ∀ᶠ n in atTop, gCut n = 0) : Graph G.operator v 0 := by
  have hO : Tendsto gCut atTop (𝓝 (0 : H.E)) := tendsto_const_nhds.congr' (hZero.mono fun _ h => h.symm)
  exact graphMem.mpr ((multClosed G freqMeas).mem_of_tendsto (hV.prodMk_nhds hO)
    (hG.mono fun _ h => graphMem.mp h))

/-- A zero column of the physical generator is fixed at every signed
date of its Stone group and by the inverse at that date. -/
theorem rareReturn_outer_stone_fixes_kernel {G : Spectrum H} {U : ℝ → Unitary H H}
    (hU : Stone G U) {v : H.E} (hv : Graph G.operator v 0) (t : ℝ) :
    U t v = v ∧ (U t).symm v = v := by
  have hD (s : ℝ) : HasDerivAt (fun u : ℝ => U u v) 0 s := by
    simpa only [map_zero, smul_zero] using (stoneAlong hU hv s).2
  have hAtZero : U 0 v = v := by
    rw [hU.1]
    change G.bounded (wave 0) v = v
    rw [waveZero, boundedOne]
  have hFix := (is_const_of_deriv_eq_zero (fun s => (hD s).differentiableAt)
    (fun s => (hD s).deriv) t 0).trans hAtZero
  refine ⟨hFix, ?_⟩
  conv_lhs => rw [← hFix]
  exact (U t).symm_apply_apply v

/-- The five generator kernels on the same fixed window imply the
forward and inverse identities in the literal order
`R̃* (Sₛ Sₐ)* U_g U₀*`. The two slab factors may use their
own signed Stone parameters. -/
theorem rareReturn_outer_product_fixes_window (E : Spectrum H) {d : ℝ}
    {G₀ Gg Ga Gs GR : Spectrum H}
    {U₀ Ug Sa Ss R : ℝ → Unitary H H}
    (hU₀ : Stone G₀ U₀) (hUg : Stone Gg Ug) (hSa : Stone Ga Sa) (hSs : Stone Gs Ss)
    (hR : Stone GR R)
    (hKernel : ∀ v, E.P (Iic d) v = v →
      Graph G₀.operator v 0 ∧ Graph Gg.operator v 0 ∧ Graph Ga.operator v 0 ∧
        Graph Gs.operator v 0 ∧ Graph GR.operator v 0)
    (Q : Unitary H H) {t₀ tg ta ts tr : ℝ}
    (hQ : Q = (((U₀ t₀).symm.trans (Ug tg)).trans (((Sa ta).trans (Ss ts)).symm)).trans (R tr).symm)
    (v : H.E) (hv : E.P (Iic d) v = v) : Q v = v ∧ Q.symm v = v := by
  obtain ⟨h₀, hg, ha, hs, hr⟩ := hKernel v hv
  have hFix : Q v = v := by
    rw [hQ]
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_trans,
      (rareReturn_outer_stone_fixes_kernel hU₀ h₀ t₀).2,
      (rareReturn_outer_stone_fixes_kernel hUg hg tg).1,
      (rareReturn_outer_stone_fixes_kernel hSa ha ta).2,
      (rareReturn_outer_stone_fixes_kernel hSs hs ts).2,
      (rareReturn_outer_stone_fixes_kernel hR hr tr).2]
  refine ⟨hFix, ?_⟩
  conv_lhs => rw [← hFix]
  exact Q.symm_apply_apply v

end QG.Scalar.Fields
