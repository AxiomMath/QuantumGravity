import QG.Scalar.Scattering.Collision.Generators.CrossingAnalytic
import QG.Scalar.Scattering.Trees.Vertices.CrossingBasis
import QG.Scalar.Scattering.Trees.Vertices.CrossingCurve
import QG.Scalar.Scattering.Trees.Vertices.FivePositive
import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialRows

/-! One nonzero mixed five-leg entry follows from the scalar recoil law
on the same action. Continue the two remaining tensor basis vectors in
their actual transverse planes. The axis of the crossed tensor is fixed. -/

noncomputable section
open Set
open scoped Classical InnerProductSpace
namespace QG.Scalar.Scattering.Crossing
open ScalarModel
open private fiveOut_eq from QG.Scalar.Scattering.Trees.Vertices.Shape

private theorem recoil_entry (c : Constants) :
    ∃ j : Spins 3, j 0 ≠ sc ∧
      treeEntry c (fiveIn 4 (3/4)) (fiveOut 4 (3/4)) (fun _ => sc) j ≠ 0 := by
  have hη : (3/4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num [Ioo]
  have hd : (0 : ℝ) < 4 := by norm_num
  have hn : fiveKernel c (3/4) (fiveIn 4 (3/4), fiveOut 4 (3/4)) ≠ 0 := by
    rw [fiveKernel_centre c 4 _ hη, recoil_canonical_polynomial c 4 hd _ hη]
    exact Complex.ofReal_ne_zero.mpr (fiveCoefficient_pos c 4 _ hd hη).ne'
  by_contra h
  apply hn
  unfold fiveKernel contraction
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hi : allScalar i
  · have he : i = fun _ => sc := funext hi
    subst i
    by_cases hj : j 0 = sc
    · have hz : (∏ l, traceWith (basisMode (fiveOut 4 (3/4) l) (j l)).1
          (fiveScreen (3/4) (.inr l)).1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3))
          (by simp [hj, sc, basisMode, scalarMode, traceWith])
      simp only [hz, map_zero, zero_mul]
    · have hz : treeEntry c (fiveIn 4 (3/4)) (fiveOut 4 (3/4)) (fun _ => sc) j = 0 :=
        Classical.byContradiction fun hne => h ⟨j,hj,hne⟩
      simp only [hz, mul_zero, zero_mul]
  · simp only [ite_eq_right hi, mul_zero]

private def mode (j : Spins 3) (b : ℝ) : PairIndex 2 3 → Mode :=
  Sum.elim (fun _ => scalarMode)
    ![basisMode (axis 1) (j 0), basisMode (side 1 b) (j 1), basisMode (side (-1) b) (j 2)]

private theorem mode_analytic (j : Spins 3) (t : ℝ) (i : PairIndex 2 3) :
    (∀ a d, AnalyticAt ℝ (fun b => (mode j b i).1 a d) t) ∧
      AnalyticAt ℝ (fun b => (mode j b i).2) t := by
  have h (s : ℝ) (hs : s^2 = 1) (l : Fin 3) :=
    analytic_basisMode (k := side s) (t := t) (by unfold side; fun_prop)
      (norm_pos_iff.mp (by rw [side_norm s t hs]; positivity)) (j l)
  rcases i with i | i
  · exact ⟨fun _ _ => analyticAt_const, analyticAt_const⟩
  · fin_cases i
    · change (∀ a d, AnalyticAt ℝ (fun _ : ℝ => (basisMode (axis 1) (j 0)).1 a d) t) ∧
        AnalyticAt ℝ (fun _ : ℝ => (basisMode (axis 1) (j 0)).2) t
      exact ⟨fun _ _ => analyticAt_const, analyticAt_const⟩
    · exact h 1 (by norm_num) 1
    · exact h (-1) (by norm_num) 2

private theorem at_recoil_mode (j : Spins 3) (c : Constants) :
    tree c (momenta 1) (mode j 1) =
      treeEntry c (fiveIn 4 (3/4)) (fiveOut 4 (3/4)) (fun _ => sc) j := by
  rw [at_recoil, treeEntry, fiveShape_signed]
  congr 1
  funext i
  rcases i with i | i
  · rfl
  have hq : fiveOut 4 (3/4) i = -(momenta 1 (.inr i)).2 := by rw [at_recoil]; rfl
  fin_cases i
  · change basisMode (axis 1) (j 0) = basisMode (fiveOut 4 (3/4) 0) (j 0)
    rw [fiveOut_eq]
    exact (basisMode_dilate _ (by norm_num : (0 : ℝ) < 4 * (3/4)) _ _).symm
  · rw [Sum.elim_inr, hq]
    change basisMode (side 1 1) (j 1) = basisMode (- -side 1 1) (j 1)
    rw [neg_neg]
  · rw [Sum.elim_inr, hq]
    change basisMode (side (-1) 1) (j 2) = basisMode (- -side (-1) 1) (j 2)
    rw [neg_neg]

private theorem at_mixed_mode (j : Spins 3) (c : Constants) {b : ℝ} (hb : b ∈ Ioo (-1 : ℝ) 0) :
    tree c (momenta b) (mode j b) =
      treeEntry c (incoming b) (outgoing b) ![sc, j 0] ![sc, j 1, j 2] := by
  rw [tree_relabel swap, signed hb, treeEntry]
  congr 1
  funext a
  rcases a with i | i
  · fin_cases i
    · rfl
    · exact (basisMode_dilate (1-4*b) (by linarith [hb.2]) (axis 1) (j 0)).symm
  · fin_cases i <;> rfl

theorem mixed_entry (c : Constants) :
    ∃ (k : Shell 2) (l : Shell 3), (k,l) ∈ treeRegular 2 3 ∧ total k = total l ∧
      ∃ (i : Spins 2) (j : Spins 3), mixedPair i ∧ treeEntry c k l i j ≠ 0 := by
  obtain ⟨j,hj,hn⟩ := recoil_entry c
  have hr : ∀ A ∈ internal (PairIndex 2 3), squareMass (momenta 1) A ≠ 0 := by
    rw [at_recoil]
    exact fiveShape_internal 4 _ (by norm_num) (by norm_num [Ioo])
  obtain ⟨b,hb,hreg,ht⟩ := tree_crossing c momenta (mode j) analytic
    (fun t i => (mode_analytic j t i).1) (fun t i => (mode_analytic j t i).2)
    hr ((at_recoil_mode j c).symm ▸ hn) (by norm_num : (-1 : ℝ) < 0)
  obtain ⟨hp,hq,he⟩ := physical hb
  rw [at_mixed_mode j c hb] at ht
  refine ⟨incoming b, outgoing b, ⟨hp,hq,?_⟩, he, _, _, Or.inl ⟨rfl,hj⟩, ht⟩
  intro A hA
  have ha : A.map swap.toEmbedding ∈ internal (PairIndex 2 3) := by
    simpa only [internal, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
      true_and, Finset.card_map] using hA
  rw [← signed hb]
  simpa only [squareMass, Finset.sum_map, Equiv.toEmbedding_apply, Function.comp_apply]
    using hreg _ ha

end QG.Scalar.Scattering.Crossing
