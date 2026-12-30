import QG.Scalar.Fields.Returns.Laws.MixedScalarSpan

/-! Finite sums of the mixed scalar momenta approximate arbitrary scalar momentum. -/

noncomputable section
open scoped Classical InnerProductSpace
open Set

namespace QG.Scalar.Fields
open ScalarModel QG.Geometry QG.Approximation

set_option synthInstance.maxSize 2048

private def mixedMomentum (c : Constants) (a : Slice) : QG.Approximation.RealL2 :=
  scalarL2 (cubicPi c (a,0))

private theorem mixedMomentum_smul_scalar (c : Constants) (q : TT) (f : Test) (a : ℝ) :
    mixedMomentum c (q,a • f) = a • mixedMomentum c (q,f) := by
  have he : scalarDivergence q (a • f) = a • scalarDivergence q f := by
    simp only [scalarDivergence, map_smul, ← Finset.smul_sum]
  unfold mixedMomentum cubicPi
  change scalarL2 (-c.kappa • scalarDivergence q (a • f)) =
    a • scalarL2 (-c.kappa • scalarDivergence q f)
  simp only [he, map_smul]; rw [smul_comm]

private def scalarForceSums (c : Constants) : Submodule ℝ QG.Approximation.RealL2 where
  carrier := {y | ∃ as : List Slice, (as.map (mixedMomentum c)).sum = y}
  zero_mem' := ⟨[], rfl⟩
  add_mem' := by
    rintro _ _ ⟨as, rfl⟩ ⟨bs, rfl⟩
    exact ⟨as ++ bs, by simp⟩
  smul_mem' := by
    rintro r _ ⟨as, rfl⟩
    refine ⟨as.map (fun a => (a.1,r • a.2)), ?_⟩
    induction as with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, mixedMomentum_smul_scalar, ih, smul_add]

/-- The exact cubic scalar momentum sums are norm dense in spatial Lebesgue L².
The regulator supplies the nonzero TT test used by the separation argument. -/
theorem mixedMomentum_approx (c : Constants) (m : Modes) (u : QG.Approximation.RealL2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ as : List Slice, ‖(as.map (fun a => scalarL2 (cubicPi c (a,0)))).sum - u‖ < ε := by
  have hd : Dense (scalarForceSums c : Set QG.Approximation.RealL2) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro g hg
    refine scalarCubic_orthogonal_eq_zero c m g fun q f => ?_
    have hm : mixedMomentum c (q,f) ∈ scalarForceSums c := ⟨[(q,f)], by simp⟩
    exact (real_inner_comm _ _).trans ((Submodule.mem_orthogonal _ _).mp hg _ hm)
  obtain ⟨v, ⟨as, rfl⟩, hv⟩ := (Metric.mem_closure_iff.mp (hd u)) ε hε
  refine ⟨as, ?_⟩
  change ‖(as.map (mixedMomentum c)).sum - u‖ < ε
  rw [norm_sub_rev]
  rw [← dist_eq_norm]
  exact hv

end QG.Scalar.Fields
