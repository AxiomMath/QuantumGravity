import QG.Scalar.Fields.Returns.Closing.RareReturnOuterSlabStone
import QG.Boson.Ordinary

/-! Closed Stone sums of the original local groups, including slab
generators initially specified on cores rather than as bounded operators. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private outer_spectral_projection_mul outer_slab_sum_left from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSlabStone

variable {H : Hilbert}

private def outer_slab_prefix (W : ℕ → ℝ → Unitary H H) (t : ℝ) : ℕ → Unitary H H
  | 0 => LinearIsometryEquiv.refl ℂ H.E
  | n+1 => (outer_slab_prefix W t n).trans (W n t)

/-- Closed local slab groups extended by the identity off their slab
assemble to the full diagonal Stone group. Its graph on each slab agrees
with the full closed local graph, whether or not it is bounded. -/
theorem rareReturn_outer_closed_slab_stone (E : Spectrum H) (I : ℕ → Set ℝ)
    (hI : ∀ j, MeasurableSet (I j)) (hD : Pairwise fun i j => Disjoint (I i) (I j))
    (hCover : (⋃ j, I j) = univ)
    (Z : ℕ → Spectrum H) (W : ℕ → ℝ → Unitary H H) (hStone : ∀ j, Stone (Z j) (W j))
    (hLaw : ∀ j s t v, W j s (W j t v) = W j (s+t) v)
    (hCont : ∀ j (v : H.E), Continuous fun t => W j t v)
    (hReduce : ∀ j t v, E.P (I j) (W j t v) = W j t (E.P (I j) v))
    (hOff : ∀ j t v, E.P (I j) v = 0 → W j t v = v) :
    ∃ (G : Spectrum H) (U : ℝ → Unitary H H), Stone G U ∧
      (∀ t j v, E.P (I j) (U t v) = U t (E.P (I j) v)) ∧
      (∀ t j v, E.P (I j) v = v → U t v = W j t v) ∧
      ∀ j v w, E.P (I j) v = v → (Graph G.operator v w ↔ Graph (Z j).operator v w) := by
  let Q (j : ℕ) := E.P (I j)
  let P (n : ℕ) : Op H := ∑ j ∈ Finset.range n, Q j
  let V (n : ℕ) (t : ℝ) := outer_slab_prefix W t n
  have hQ (i j : ℕ) : Q i * Q j = if i = j then Q j else 0 :=
    outer_spectral_projection_mul E I hI hD i j
  have hQQ (i j : ℕ) (v : H.E) : Q i (Q j v) = if i = j then Q j v else 0 := by
    have he := DFunLike.congr_fun (hQ i j) v
    by_cases h : i = j <;> simpa [h] using he
  have hQQid (j : ℕ) (v : H.E) : Q j (Q j v) = Q j v :=
    (hQQ j j v).trans (ite_eq_left rfl)
  have hP (n j : ℕ) : P n * Q j = if j < n then Q j else 0 := outer_slab_sum_left Q Q hQ n j
  have hQP (n j : ℕ) : Q j * P n = if j < n then Q j else 0 := by
    have hPs : IsSelfAdjoint (P n) := by
      unfold P
      induction Finset.range n using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih => rw [Finset.sum_insert hk]; exact (E.symm _ (hI k)).add ih
    have hQs : star (Q j) = Q j := (E.symm _ (hI j)).star_eq
    by_cases h : j < n
    · rw [ite_eq_left h]
      simpa only [star_mul, hQs, hPs.star_eq] using congrArg star ((hP n j).trans (ite_eq_left h))
    · rw [ite_eq_right h]
      simpa only [star_mul, hQs, hPs.star_eq, star_zero] using congrArg star ((hP n j).trans (ite_eq_right h))
  have hProj (n : ℕ) : (P n).comp (P n) = P n := by
    change P n * P n = P n
    conv_lhs => rw [show P n = ∑ j ∈ Finset.range n, Q j from rfl, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hQP, ite_eq_left (Finset.mem_range.mp hj)]
  have hSum (v : H.E) : HasSum (fun j => Q j v) v := by
    simpa only [Q, hCover, E.unit, one_apply_eq_self] using E.add I hI hD v
  have hLim (v : H.E) : Tendsto (fun n => P n v) atTop (𝓝 v) := by
    simpa only [P, sum_apply] using (hSum v).tendsto_sum_nat
  have hOnSlab (n j : ℕ) (hj : j < n) (v : H.E) : P n (Q j v) = Q j v :=
    DFunLike.congr_fun ((hP n j).trans (ite_eq_left hj)) v
  have hExt {A B : Op H} (h : ∀ j v, A (Q j v) = B (Q j v)) (v : H.E) : A v = B v :=
    ((hSum v).mapL A).unique (((hSum v).mapL B).congr_fun (fun j => h j v))
  have hLocal (n j : ℕ) (t : ℝ) (v : H.E) :
      V n t (Q j v) = if j < n then W j t (Q j v) else Q j v := by
    induction n with
    | zero => simp [V, outer_slab_prefix]
    | succ n ih =>
      change W n t (V n t (Q j v)) = _
      rw [ih]
      rcases lt_trichotomy j n with hj | rfl | hj
      · rw [ite_eq_left hj, ite_eq_left (hj.trans (Nat.lt_succ_self n))]
        have hFix : Q j (W j t (Q j v)) = W j t (Q j v) := by
          rw [hReduce j t, hQQid j]
        apply hOff n t
        calc
          Q n (W j t (Q j v)) = Q n (Q j (W j t (Q j v))) := congrArg _ hFix.symm
          _ = 0 := by rw [hQQ n j, ite_eq_right hj.ne']
      · simp
      · rw [ite_eq_right hj.not_gt, ite_eq_right (Nat.succ_le_of_lt hj).not_gt]
        exact hOff _ _ _ (by rw [hQQ n j, ite_eq_right hj.ne])
  have hLocal' (n j : ℕ) (hj : j < n) (t : ℝ) (v : H.E) (hv : Q j v = v) :
      V n t v = W j t v := by
    simpa only [hv, ite_eq_left hj] using hLocal n j t v
  have hVGroup (n : ℕ) (s t : ℝ) (v : H.E) : V n s (V n t v) = V n (s+t) v := by
    let A : Op H := (V n s).toContinuousLinearEquiv.toContinuousLinearMap *
      (V n t).toContinuousLinearEquiv.toContinuousLinearMap
    let B : Op H := (V n (s+t)).toContinuousLinearEquiv.toContinuousLinearMap
    change A v = B v
    apply hExt (A := A) (B := B) _ v
    intro j u
    change V n s (V n t (Q j u)) = V n (s+t) (Q j u)
    by_cases h : j < n
    · rw [hLocal n j t u, ite_eq_left h, hLocal n j (s+t) u, ite_eq_left h,
        hLocal' n j h s _]
      · exact hLaw j s t (Q j u)
      · rw [hReduce j t, hQQid j]
    · simp only [hLocal, h, ite_false]
  have hVCont (n : ℕ) (v : H.E) : Continuous fun t => V n t v := by
    induction n with
    | zero => exact continuous_const
    | succ n ih =>
      apply continuous_iff_continuousAt.mpr
      intro t
      change Tendsto (fun s => W n s (V n s v)) (𝓝 t) (𝓝 (W n t (V n t v)))
      exact unitary_tendsto_apply (fun u => (hCont n u).continuousAt) ih.continuousAt
  have hVQ (n j : ℕ) (t : ℝ) (v : H.E) : Q j (V n t v) = V n t (Q j v) := by
    let A : Op H := Q j * (V n t).toContinuousLinearEquiv.toContinuousLinearMap
    let B : Op H := (V n t).toContinuousLinearEquiv.toContinuousLinearMap * Q j
    change A v = B v
    apply hExt (A := A) (B := B) _ v
    intro k u
    change Q j (V n t (Q k u)) = V n t (Q j (Q k u))
    by_cases h : j = k
    · subst k
      simp only [hQQid, hLocal]
      by_cases hj : j < n
      · rw [ite_eq_left hj, hReduce j t, hQQid j]
      · rw [ite_eq_right hj, hQQid j]
    · rw [hQQ j k, ite_eq_right h, map_zero, hLocal]
      by_cases hk : k < n
      · rw [ite_eq_left hk]
        have hFix : Q k (W k t (Q k u)) = W k t (Q k u) := by rw [hReduce k t, hQQid k]
        exact (congrArg (Q j) hFix.symm).trans (by rw [hQQ j k, ite_eq_right h])
      · rw [ite_eq_right hk, hQQ j k, ite_eq_right h]
  have hVReduce (n : ℕ) (t : ℝ) (v : H.E) : P n (V n t v) = V n t (P n v) := by
    simp only [P, sum_apply, map_sum, hVQ]
  have hVRestrict (n m : ℕ) (h : n ≤ m) (t : ℝ) (v : H.E) : V m t (P n v) = V n t (P n v) := by
    simp only [P, sum_apply, map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have h' := Finset.mem_range.mp hj
    rw [hLocal m j t, hLocal n j t, ite_eq_left (h'.trans_le h), ite_eq_left h']
  obtain ⟨U, _, hUG, hUC, _, hOn, _⟩ :=
    wickVertexDyadic_colourGroupLimit P V hProj hLim hVGroup hVCont hVReduce hVRestrict
  obtain ⟨G, hG⟩ := stone_exists U hUG hUC
  have hFixed (t : ℝ) (j : ℕ) (v : H.E) (hv : Q j v = v) : U t v = W j t v := by
    have hp : P (j+1) v = v := by simpa only [hv] using hOnSlab (j+1) j (Nat.lt_succ_self j) v
    exact (hOn (j+1) t v hp).trans (hLocal' (j+1) j (Nat.lt_succ_self j) t v hv)
  refine ⟨G, U, hG, fun t j v => ?_, hFixed, fun j v w hv => ?_⟩
  · apply tendsto_nhds_unique (((Q j).continuous.comp (U t).continuous).tendsto v |>.comp (hLim v))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop j] with n hn
    change U t (Q j v) = Q j (U t (P n v))
    have hp : P n (P n v) = P n v := DFunLike.congr_fun (hProj n) v
    have hq : Q j (P n v) = Q j v := DFunLike.congr_fun ((hQP n j).trans (ite_eq_left hn)) v
    rw [hOn n t _ hp, hVQ n j t, hq, hOn n t _ (hOnSlab n j hn v)]
  · have he : (fun t => U t v) = fun t => W j t v := funext fun t => hFixed t j v hv
    rw [← hG.2 v w, ← (hStone j).2 v w, he]

end QG.Scalar.Fields
