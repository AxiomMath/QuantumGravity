import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedEnergyPowers
import QG.Spectral.Compact

/-! A weak row resolution supplies the exact maximal first graph once
the normal-ordered error sums in the requested graph norm. -/

noncomputable section

open Filter QG.ScalarModel QG.Recognition QG.Spectral
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory

/-- Recover the exact first graph from the normal-ordered row series.
`r` is the original creation-after-annihilation row, `q` its conjugate
written in the input carrier, and `d` the power-`j` column of the
difference. The test identity uses only the first graph of the test
vector on the original capped spectrum. -/
theorem oneDateFirstGraph_of_normalRows {H : Hilbert} (A : Spectrum H) (U : Unitary H H)
    {ι : Type*} (r q d : ι → H.E) (j : ℕ)
    {v a e w : H.E} {K : ℝ}
    (hBase : HasSum r (a-v))
    (hErr : HasSum (fun i => q i-r i) e)
    (hPow : HasSum d w)
    (hTerm : ∀ i, Graph (A.power j) (q i-r i) (d i))
    (hPrice : ‖w‖ ≤ K)
    (hWeak : ∀ z b, Graph (A.power 1) z b →
      HasSum (fun i => ⟪U (q i), z⟫_ℂ) ⟪U v, b-z⟫_ℂ) :
    Graph (A.power 1) (U v) (U (a+e)) ∧ A.graphBound j e K := by
  classical
  have hQ : HasSum q (a-v+e) := by
    apply (hBase.add hErr).congr_fun
    intro i
    change q i = r i + (q i-r i)
    abel
  have hFirst : Graph (A.power 1) (U v) (U (a+e)) := by
    apply (selfAdjointGraph (powerSelfAdjoint A 1) _ _).mpr
    intro z b hb
    let L := ((innerSL ℂ z).comp U.toContinuousLinearEquiv.toContinuousLinearMap)
    have hSum := Complex.hasSum_conj'.mpr (hQ.mapL L)
    have hSum' : HasSum (fun i => ⟪U (q i), z⟫_ℂ) ⟪U (a-v+e), z⟫_ℂ := by
      simpa only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
        inner_conj_symm] using hSum
    have h := hSum'.unique (hWeak z b hb)
    have ha : a - v + e = (a+e) - v := by abel
    rw [ha, map_sub, inner_sub_left, inner_sub_right] at h
    exact (sub_left_inj.mp h)
  have hGraph : Graph (A.power j) e w := by
    apply graphMem.mpr
    apply (powerClosed A j).mem_of_tendsto (hErr.prodMk_nhds hPow)
    apply Eventually.of_forall
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      change (0 : H.E × H.E) ∈ (A.power j).graph
      exact (A.power j).graph.zero_mem
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (A.power j).graph.add_mem (graphMem.mp (hTerm i)) ih
  exact ⟨hFirst, w, hGraph, hPrice⟩

end QG.Scalar.Laboratory
