import QG.Scalar.BlackHoles.Records.Memory.Tensor

/-! Tensor extension of the writer, with its existing idle column index. -/

noncomputable section

open Filter QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Records
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Laboratory

variable {H A Y : Hilbert}

private theorem faceAuxiliaryColumn_inner (J : Split H A Y) (v w : Idle H ℕ) (a b : A.E) :
    ⟪amplify ℕ (pairWith J a) v, amplify ℕ (pairWith J b) w⟫_ℂ = ⟪v, w⟫_ℂ * ⟪a, b⟫_ℂ := by
  apply (lp.hasSum_inner (𝕜 := ℂ) _ _).unique
  refine ((lp.hasSum_inner (𝕜 := ℂ) v w).mul_right ⟪a,b⟫_ℂ).congr_fun ?_
  intro i
  exact J.inner (v i) a (w i) b

private theorem faceAuxiliaryColumn_total (J : Split H A Y) :
    Total (fun p : Idle H ℕ × A.E => amplify ℕ (pairWith J p.2) p.1) := by
  rw [totalSpan]
  let S := Submodule.span ℂ (Set.range fun p : Idle H ℕ × A.E => amplify ℕ (pairWith J p.2) p.1)
  have hSingle (i : ℕ) (y : Y.E) : lp.single 2 i y ∈ S.topologicalClosure := by
    let T := lp.singleContinuousLinearMap ℂ (fun _ : ℕ => Y.E) 2 i
    have hIncl : Submodule.span ℂ {v | ∃ x a, v = J.pair x a} ≤
        S.topologicalClosure.comap T.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,a,rfl⟩
      apply S.le_topologicalClosure
      apply Submodule.subset_span
      refine ⟨(lp.single 2 i x,a), ?_⟩
      apply lp.ext
      funext j
      change pairWith J a (lp.single (E := fun _ : ℕ => H.E) 2 i x j) = lp.single (E := fun _ : ℕ => Y.E) 2 i (J.pair x a) j
      by_cases hji : j = i
      · subst j
        simp only [lp.single_apply, Pi.single_eq_same]
        rfl
      · simp only [lp.single_apply, Pi.single_eq_of_ne hji, map_zero]
    exact closure_minimal hIncl (S.isClosed_topologicalClosure.preimage T.continuous) (J.full y)
  apply Dense.of_closure
  intro v
  refine mem_closure_of_tendsto (lp.hasSum_single (by simp) v)
    (Eventually.of_forall fun t => ?_)
  have hv : ∑ i ∈ t, lp.single 2 i (v i) ∈ S.topologicalClosure :=
    Submodule.sum_mem _ fun i _ => hSingle i (v i)
  exact hv

private theorem faceAuxiliaryWriter_exists (J : Split H A Y) (T : Between H (joint H ℕ)) :
    ∃ B : Between Y (joint Y ℕ), ‖B‖ ≤ ‖T‖ ∧
      ∀ x a, B (J.pair x a) = amplify ℕ (pairWith J a) (T x) := by
  obtain ⟨κ,b,_⟩ := exists_hilbertBasis ℂ A.E
  let : Countable κ := QG.Registration.countableBasisIndex b
  obtain ⟨U,hU⟩ := totalEquiv (pairTotal J) (tensorTotal H b) (by
    ext p q
    rw [Matrix.gram_apply, Matrix.gram_apply, J.inner, tensorInner])
  obtain ⟨V,hV⟩ := totalEquiv (tensorTotal (joint H ℕ) b) (faceAuxiliaryColumn_total J) (by
    ext p q
    rw [Matrix.gram_apply, Matrix.gram_apply, tensorInner, faceAuxiliaryColumn_inner])
  let B : Between Y (joint Y ℕ) := V.toLinearIsometry.toContinuousLinearMap.comp
    ((amplify κ T).comp U.toLinearIsometry.toContinuousLinearMap)
  refine ⟨B, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
    intro y
    change ‖V (amplify κ T (U y))‖ ≤ ‖T‖ * ‖y‖
    rw [V.norm_map, ← U.norm_map y]
    exact ((amplify κ T).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (amplifyBound κ T) (norm_nonneg _))
  · intro x a
    change V (amplify κ T (U (J.pair x a))) = _
    rw [hU (x,a)]
    have hLift : amplify κ T (tensorVector b x a) = tensorVector b (T x) a := by
      apply lp.ext
      funext i
      exact map_smul T ⟪b i, a⟫_ℂ x
    rw [hLift]
    exact hV (T x,a)

/-- Lift the existing writer by the identity on the actual auxiliary tensor leg. -/
def faceAuxiliaryWriter (J : Split H A Y) (T : Between H (joint H ℕ)) :
    Between Y (joint Y ℕ) :=
  (faceAuxiliaryWriter_exists J T).choose

theorem faceAuxiliaryWriter_bound (J : Split H A Y) (T : Between H (joint H ℕ)) :
    ‖faceAuxiliaryWriter J T‖ ≤ ‖T‖ :=
  (faceAuxiliaryWriter_exists J T).choose_spec.1

theorem faceAuxiliaryWriter_pair (J : Split H A Y) (T : Between H (joint H ℕ))
    (x : H.E) (a : A.E) :
    faceAuxiliaryWriter J T (J.pair x a) = amplify ℕ (pairWith J a) (T x) :=
  (faceAuxiliaryWriter_exists J T).choose_spec.2 x a

end QG.Scalar.Laboratory
