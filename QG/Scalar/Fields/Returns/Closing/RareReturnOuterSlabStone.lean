import QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicColourGroupLimit
import QG.Scalar.Fields.Operators.PlateauFit

/-! The full diagonal slab group built from the original compressed
bounded generators, with its exact graph on each slab. -/

noncomputable section
open Filter MeasureTheory Set NormedSpace
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private exponentialGroup exponentialGroup_deriv exponentialAction_add
  from QG.Scalar.Fields.Operators.PlateauFit

local instance outerSlabNormedAlgebraRat {H : Hilbert} : NormedAlgebra ℚ (Op H) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

variable {H : Hilbert}

private theorem outer_spectral_projection_mul (E : Spectrum H) (I : ℕ → Set ℝ)
    (hI : ∀ j, MeasurableSet (I j)) (hDisjoint : Pairwise fun i j => Disjoint (I i) (I j))
    (i j : ℕ) : E.P (I i) * E.P (I j) = if i = j then E.P (I j) else 0 := by
  rw [← E.inter _ _ (hI i) (hI j)]
  split_ifs with h
  · subst i
    rw [inter_self]
  rw [disjoint_iff_inter_eq_empty.mp (hDisjoint h)]
  ext v
  exact (lawZero E MeasurableSet.empty v).mp measure_empty

private theorem outer_slab_sum_left (P A : ℕ → Op H)
    (h : ∀ i j, P i * A j = if i = j then A j else 0) (n j : ℕ) :
    (∑ i ∈ Finset.range n, P i) * A j = if j < n then A j else 0 := by
  simp [Finset.sum_mul, h]

private theorem outer_slab_sum_right (P A : ℕ → Op H)
    (h : ∀ i j, A j * P i = if i = j then A j else 0) (n j : ℕ) :
    A j * (∑ i ∈ Finset.range n, P i) = if j < n then A j else 0 := by
  simp [Finset.mul_sum, h]

/-- The diagonal group is constructed from the finite sums of the same
physical slab compressions. Its Stone graph on any one slab is the
literal compressed operator there, with no separate core premise. -/
theorem rareReturn_outer_slab_stone (E : Spectrum H) (I : ℕ → Set ℝ)
    (hI : ∀ j, MeasurableSet (I j)) (hDisjoint : Pairwise fun i j => Disjoint (I i) (I j))
    (hCover : (⋃ j, I j) = univ) (K : ℕ → Op H) (hK : ∀ j, IsSelfAdjoint (K j)) :
    let A (j : ℕ) := E.P (I j) * K j * E.P (I j)
    ∃ (G : Spectrum H) (U : ℝ → Unitary H H), Stone G U ∧
      (∀ t j v, E.P (I j) (U t v) = U t (E.P (I j) v)) ∧
      (∀ t j v, E.P (I j) v = v →
        U t v = exp (t • (Complex.I • A j)) v) ∧
      ∀ j v, E.P (I j) v = v → Graph G.operator v (A j v) := by
  intro A
  let Q (j : ℕ) := E.P (I j)
  let P (n : ℕ) : Op H := ∑ j ∈ Finset.range n, Q j
  let T (n : ℕ) : Op H := ∑ j ∈ Finset.range n, A j
  have hQ (i j : ℕ) : Q i * Q j = if i = j then Q j else 0 :=
    outer_spectral_projection_mul E I hI hDisjoint i j
  have hQA (i j : ℕ) : Q i * A j = if i = j then A j else 0 := by
    change Q i * (Q j * K j * Q j) = _
    rw [← mul_assoc, ← mul_assoc, hQ]
    split_ifs
    · rfl
    · simp
  have hAQ (i j : ℕ) : A j * Q i = if i = j then A j else 0 := by
    change Q j * K j * Q j * Q i = _
    rw [mul_assoc (Q j * K j), hQ]
    by_cases h : i = j
    · subst i
      simp only [ite_true]
      rfl
    · simp [h, Ne.symm h]
  have hAP (n j : ℕ) : A j * P n = if j < n then A j else 0 := outer_slab_sum_right Q A hAQ n j
  have hQP (n j : ℕ) : Q j * P n = if j < n then Q j else 0 := by
    apply outer_slab_sum_right Q Q
    intro i k
    rw [hQ]
    by_cases h : i = k
    · subst i
      simp only [ite_true]
    · simp [h, Ne.symm h]
  have hPQ (n j : ℕ) : P n * Q j = if j < n then Q j else 0 := outer_slab_sum_left Q Q hQ n j
  have hProj (n : ℕ) : (P n).comp (P n) = P n := by
    change P n * P n = P n
    conv_lhs => rw [show P n = ∑ j ∈ Finset.range n, Q j from rfl, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hQP, ite_eq_left (Finset.mem_range.mp hj)]
  have hLim (v : H.E) : Tendsto (fun n => P n v) atTop (𝓝 v) := by
    have hSum : HasSum (fun j => Q j v) v := by
      simpa only [Q, hCover, E.unit, one_apply_eq_self] using E.add I hI hDisjoint v
    simpa only [P, sum_apply] using hSum.tendsto_sum_nat
  have hTA (n : ℕ) : IsSelfAdjoint (T n) := by
    have hA (j : ℕ) : IsSelfAdjoint (A j) := (hK j).conjugate_self (E.symm _ (hI j))
    unfold T
    induction Finset.range n using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih => rw [Finset.sum_insert hj]; exact (hA j).add ih
  let W (n : ℕ) := exponentialGroup (T n) (hTA n)
  have hTP (n m : ℕ) (h : n ≤ m) : T m * P n = T n := by
    change (∑ j ∈ Finset.range m, A j) * P n = _
    simp only [Finset.sum_mul, hAP]
    calc
      (∑ j ∈ Finset.range m, if j < n then A j else 0) =
          ∑ j ∈ Finset.range n, if j < n then A j else 0 := by
        symm
        apply Finset.sum_subset (Finset.range_mono h)
        intro j _ hj
        exact ite_eq_right (fun hh => hj (Finset.mem_range.mpr hh))
      _ = T n := by
        apply Finset.sum_congr rfl
        intro j hj
        exact ite_eq_left (Finset.mem_range.mp hj)
  have hPSelf (n : ℕ) : IsSelfAdjoint (P n) := by
    unfold P
    induction Finset.range n using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih => rw [Finset.sum_insert hj]; exact (E.symm _ (hI j)).add ih
  have hPT (n m : ℕ) (h : n ≤ m) : P n * T m = T n := by
    simpa only [star_mul, (hPSelf n).star_eq, (hTA m).star_eq, (hTA n).star_eq]
      using congrArg star (hTP n m h)
  have hWGroup (n : ℕ) (s t : ℝ) (v : H.E) : W n s (W n t v) = W n (s+t) v :=
    exponentialAction_add (T n) s t v
  have hWCont (n : ℕ) (v : H.E) : Continuous fun t => W n t v :=
    (ContinuousLinearMap.apply ℂ H.E v).continuous.comp
      (differentiable_exp_smul_const ℝ (Complex.I • T n)).continuous
  have hWComm (n : ℕ) (D : Op H) (hD : Commute D (T n)) (t : ℝ) (v : H.E) :
      D (W n t v) = W n t (D v) :=
    DFunLike.congr_fun (((hD.smul_right Complex.I).smul_right t).exp_right).eq v
  have hWReduce (n : ℕ) (t : ℝ) (v : H.E) : P n (W n t v) = W n t (P n v) :=
    hWComm n (P n) ((hPT n n le_rfl).trans (hTP n n le_rfl).symm) t v
  have hWRestrict (n m : ℕ) (h : n ≤ m) (t : ℝ) (v : H.E) :
      W m t (P n v) = W n t (P n v) := by
    have hInter : SemiconjBy (P n) (T n) (T m) :=
      (hPT n n le_rfl).trans (hTP n m h).symm
    have hExp := DFunLike.congr_fun (((hInter.smul_right Complex.I).smul_right t).exp_right).eq v
    exact hExp.symm.trans (hWReduce n t v)
  obtain ⟨U, _, hGroup, hCont, _, hOn, _⟩ :=
    wickVertexDyadic_colourGroupLimit P W hProj hLim hWGroup hWCont hWReduce hWRestrict
  obtain ⟨G, hStone⟩ := stone_exists U hGroup hCont
  have hQComm (n j : ℕ) : Commute (Q j) (T n) := by
    change Q j * T n = T n * Q j
    simp only [T, Finset.mul_sum, Finset.sum_mul, hQA, hAQ]
  have hOnSlab (n j : ℕ) (hj : j < n) (v : H.E) : P n (Q j v) = Q j v :=
    DFunLike.congr_fun ((hPQ n j).trans (ite_eq_left hj)) v
  have hOnCol (j : ℕ) (t : ℝ) (v : H.E) : Q j (U t v) = U t (Q j v) := by
    apply tendsto_nhds_unique (((Q j).continuous.comp (U t).continuous).tendsto v |>.comp (hLim v))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop j] with n hn
    change U t (Q j v) = Q j (U t (P n v))
    have hp : P n (P n v) = P n v := DFunLike.congr_fun (hProj n) v
    have hq : Q j (P n v) = Q j v := DFunLike.congr_fun ((hQP n j).trans (ite_eq_left hn)) v
    rw [hOn n t _ hp, hWComm n _ (hQComm n j), hq, hOn n t _ (hOnSlab n j hn v)]
  have hTCol (j : ℕ) : T (j+1) * Q j = A j := by
    simp only [T, Finset.sum_mul, hAQ]
    simp
  refine ⟨G, U, hStone, fun t j v => hOnCol j t v, ?_, ?_⟩
  · intro t j v hv
    have hp : P (j+1) v = v := by
      conv_lhs => rw [← hv]
      rw [hOnSlab (j+1) j (Nat.lt_succ_self j), hv]
    rw [hOn (j+1) t v hp]
    have hInter : SemiconjBy (Q j) (A j) (T (j+1)) := by
      change Q j * A j = T (j+1) * Q j
      rw [hQA, ite_eq_left rfl, hTCol]
    have hExp := DFunLike.congr_fun (((hInter.smul_right Complex.I).smul_right t).exp_right).eq v
    calc
      W (j+1) t v = W (j+1) t (Q j v) := congrArg _ hv.symm
      _ = Q j (exp (t • (Complex.I • A j)) v) := hExp.symm
      _ = exp (t • (Complex.I • A j)) v := by
        have hc : Commute (Q j) (A j) := by
          change Q j * A j = A j * Q j
          rw [hQA, hAQ]
        have hx := DFunLike.congr_fun (((hc.smul_right Complex.I).smul_right t).exp_right).eq v
        change Q j (exp (t • (Complex.I • A j)) v) = exp (t • (Complex.I • A j)) (Q j v) at hx
        exact hx.trans (congrArg _ hv)
  · intro j v hv
    have hp : P (j+1) v = v := by
      conv_lhs => rw [← hv]
      rw [hOnSlab (j+1) j (Nat.lt_succ_self j), hv]
    have he : T (j+1) v = A j v := by
      conv_lhs => rw [← hv]
      exact DFunLike.congr_fun (hTCol j) v
    rw [← he]
    apply (hStone.2 _ _).mp
    rw [show (fun t => U t v) = (fun t => W (j+1) t v) from funext (fun t => hOn (j+1) t v hp)]
    exact exponentialGroup_deriv (T (j+1)) (hTA _) v

end QG.Scalar.Fields
