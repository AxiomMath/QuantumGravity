import QG.Approximation.FiniteNets.EnergyCells

/-! The spectral cells span densely on the entire Hilbert space, for every mesh. The zero cell includes every nonpositive spectral parameter. -/

noncomputable section
open Filter Set MeasureTheory Submodule
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral QG.Recognition

variable {H : Hilbert} {E : Spectrum H} {t a : ℝ} {x y : H.E}

theorem InCell.add (hx : InCell E t a x) (hy : InCell E t a y) :
    InCell E t a (x + y) := by
  rw [cell_iff,smul_add]
  exact graph_sum_two hx.tick hy.tick

theorem InCell.sub (hx : InCell E t a x) (hy : InCell E t a y) :
    InCell E t a (x - y) := by
  rw [cell_iff,smul_sub]
  exact graphSub hx.tick hy.tick

theorem InCell.smul (hx : InCell E t a x) (c : ℂ) : InCell E t a (c • x) := by
  rw [cell_iff,smul_comm]
  exact graphMem.mpr ((tickOp E t).graph.smul_mem c (graphMem.mp hx.tick))

theorem cells_total (M : Submodule ℂ H.E)
    (h : ∀ (n : ℕ) (x : H.E), InCell E t (n*t) x → x ∈ M) : Dense (M : Set H.E) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,← Submodule.orthogonal_eq_bot_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro z hz
  let U (n : ℕ) := {e | lowerTick t e = n*t}
  have hU (n) : MeasurableSet (U n) := measurableSet_eq_fun (lowerTick_meas t) measurable_const
  have hun : ⋃ n, U n = univ := eq_univ_of_forall fun e =>
    mem_iUnion.mpr ⟨⌊e/t⌋₊,rfl⟩
  suffices E.law z univ = 0 by
    simpa only [E.unit,one_apply_eq_self] using (lawZero E MeasurableSet.univ z).mp this
  rw [← hun]
  apply measure_iUnion_null
  intro n
  rw [lawZero _ (hU n)]
  let P := E.P (U n)
  have hP : InCell E t (n*t) (P z) := by
    unfold InCell P
    rw [projLaw E (hU n)]
    exact ae_restrict_mem (hU n)
  have ho : ⟪P z,z⟫_ℂ = 0 :=
    (mem_orthogonal _ _).mp hz _ (le_topologicalClosure M (h n _ hP))
  have he : P (P z) = P z := by
    simpa only [inter_self,mul_apply_eq_comp] using
      (DFunLike.congr_fun (E.inter _ _ (hU n) (hU n)) z).symm
  change P z = 0
  rw [← inner_self_eq_zero (𝕜 := ℂ)]
  have hp : P.adjoint = P := (E.symm _ (hU n)).adjoint_eq
  rw [← ContinuousLinearMap.adjoint_inner_left,hp,he,ho]

end QG.Approximation
