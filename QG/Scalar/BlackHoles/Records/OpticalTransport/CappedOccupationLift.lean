import QG.Canonical.BlackHoles.RelayBank
import QG.Scalar.BlackHoles.Records.Memory.Tensor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Exact capped second quantization on the literal occupation columns. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records
open ScalarModel Witness Recognition

variable {H K : Hilbert} {ι : Type} [Fintype ι]

private def occupationTotal (n : ι → ℕ) : ℕ := ∑ i, n i

private def occupations (cap : ℕ) : Finset (ι → ℕ) :=
  (Finset.univ.image (fun n : ι → Fin (cap+1) => fun i => (n i).val)).filter
    (fun n => occupationTotal n ≤ cap)

private theorem mem_occupations (cap : ℕ) (n : ι → ℕ) :
    n ∈ occupations cap ↔ occupationTotal n ≤ cap := by
  rw [occupations, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hcoord (i : ι) : n i ≤ cap :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)).trans h
  exact Finset.mem_image.mpr ⟨fun i => ⟨n i, Nat.lt_succ_of_le (hcoord i)⟩, Finset.mem_univ _, rfl⟩

private def raise (n : ι → ℕ) (i : ι) := changeNumber n i (n i + 1)
private def lower (n : ι → ℕ) (i : ι) := changeNumber n i (n i - 1)

omit [Fintype ι] in
private theorem lower_raise (n : ι → ℕ) (i : ι) : lower (raise n i) i = n := by
  funext j
  by_cases h : j = i
  · subst j
    simp [lower, raise, changeNumber]
  · simp [lower, raise, changeNumber, h]

omit [Fintype ι] in
private theorem raise_lower (n : ι → ℕ) (i : ι) (h : 0 < n i) : raise (lower n i) i = n := by
  funext j
  by_cases hj : j = i
  · subst j
    simpa [lower, raise, changeNumber] using Nat.sub_add_cancel h
  · simp [lower, raise, changeNumber, hj]

private theorem raise_total (n : ι → ℕ) (i : ι) :
    occupationTotal (raise n i) = occupationTotal n + 1 := by
  rw [occupationTotal, occupationTotal,
    ← Finset.sum_erase_add _ (fun j => raise n i j) (Finset.mem_univ i),
    ← Finset.sum_erase_add _ n (Finset.mem_univ i)]
  have hrest : (∑ j ∈ Finset.univ.erase i, raise n i j) = ∑ j ∈ Finset.univ.erase i, n j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [raise, changeNumber, (Finset.mem_erase.mp hj).1]
  rw [hrest]
  simp [raise, changeNumber, Nat.add_assoc]

private theorem lower_total (n : ι → ℕ) (i : ι) (h : 0 < n i) :
    occupationTotal (lower n i) + 1 = occupationTotal n := by
  rw [← raise_total, raise_lower n i h]

private def columnMap (A : Columns H (ι → ℕ)) (n : ι → ℕ) : Between A.rem H :=
  (A.V n).toContinuousLinearMap

private theorem columnMap_adjoint (A : Columns H (ι → ℕ)) (m n : ι → ℕ) (v : A.rem.E) :
    (columnMap A m).adjoint (A.V n v) = if m = n then v else 0 := by
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right]
  by_cases h : m = n
  · subst n
    rw [ite_eq_left rfl]
    exact (A.V m).inner_map_map w v
  · rw [ite_eq_right h, inner_zero_right]
    exact A.orthogonal m n h w v

omit [Fintype ι] in
private theorem occupationColumns_total (A : Columns H (ι → ℕ)) :
    Total (fun q : (ι → ℕ) × A.rem.E => A.V q.1 q.2) := by
  apply (totalSpan _).mpr
  have he : Set.range (fun q : (ι → ℕ) × A.rem.E => A.V q.1 q.2) =
      ⋃ i, Set.range (A.V i) := by
    ext v
    simp only [Set.mem_range, Set.mem_iUnion, Prod.exists]
  rw [he]
  exact A.total

private def creationDomain (ι : Type) [Fintype ι] (cap : ℕ) : Finset (ι → ℕ) :=
  (occupations cap).filter (fun n => occupationTotal n < cap)

private theorem mem_creationDomain (cap : ℕ) (n : ι → ℕ) :
    n ∈ creationDomain ι cap ↔ occupationTotal n < cap := by
  simp only [creationDomain, Finset.mem_filter, mem_occupations]
  exact ⟨And.right, fun h => ⟨h.le, h⟩⟩

private def cutoffCreate (A : Columns H (ι → ℕ)) (cap : ℕ) (i : ι) : Op H :=
  ∑ n ∈ creationDomain ι cap,
    (Real.sqrt ((n i : ℝ) + 1) : ℂ) • (columnMap A (raise n i)).comp (columnMap A n).adjoint

private theorem cutoffCreate_apply (A : Columns H (ι → ℕ)) (cap : ℕ) (i : ι)
    (n : ι → ℕ) (v : A.rem.E) :
    cutoffCreate A cap i (A.V n v) =
      if occupationTotal n < cap then
        (Real.sqrt ((n i : ℝ) + 1) : ℂ) • A.V (raise n i) v else 0 := by
  unfold cutoffCreate
  simp only [sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, columnMap_adjoint, apply_ite (columnMap A _), map_zero,
    smul_ite, smul_zero]
  simp [Finset.sum_ite_eq', mem_creationDomain, columnMap]

private theorem cutoffCreate_adjoint_apply (A : Columns H (ι → ℕ)) (cap : ℕ) (i : ι)
    (n : ι → ℕ) (v : A.rem.E) :
    (cutoffCreate A cap i).adjoint (A.V n v) =
      if occupationTotal n ≤ cap then (Real.sqrt (n i : ℝ) : ℂ) • A.V (lower n i) v else 0 := by
  have hadj : (cutoffCreate A cap i).adjoint =
      ∑ m ∈ creationDomain ι cap,
        (Real.sqrt ((m i : ℝ) + 1) : ℂ) • (columnMap A m).comp (columnMap A (raise m i)).adjoint := by
    rw [cutoffCreate, map_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [show (ContinuousLinearMap.adjoint
        ((Real.sqrt ((m i : ℝ) + 1) : ℂ) • (columnMap A (raise m i)).comp (columnMap A m).adjoint)) =
        (star (Real.sqrt ((m i : ℝ) + 1) : ℂ)) •
          ((columnMap A m).comp (columnMap A (raise m i)).adjoint) from by
      let z : ℂ := Real.sqrt ((m i : ℝ) + 1)
      let U := columnMap A (raise m i)
      let V := columnMap A m
      change star (z • U.comp V.adjoint) = star z • V.comp U.adjoint
      rw [star_smul]
      change star z • (U.comp V.adjoint).adjoint = _
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]]
    simp only [Complex.star_def, Complex.conj_ofReal]
  rw [hadj]
  simp only [sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, columnMap_adjoint]
  by_cases hi : 0 < n i
  · have he (m : ι → ℕ) : raise m i = n ↔ m = lower n i :=
      ⟨fun h => (lower_raise m i).symm.trans (congrArg (fun o => lower o i) h),
        fun h => h ▸ raise_lower n i hi⟩
    simp only [he, apply_ite (columnMap A _), map_zero, smul_ite, smul_zero, Finset.sum_ite_eq',
      mem_creationDomain]
    have hc : occupationTotal (lower n i) < cap ↔ occupationTotal n ≤ cap := by
      have hh := lower_total n i hi
      omega
    simp only [hc]
    have hcoord : ((lower n i i : ℕ) : ℝ) + 1 = n i := by
      rw [show lower n i i = n i - 1 by simp [lower, changeNumber],
        Nat.cast_sub (show 1 ≤ n i from hi), Nat.cast_one, sub_add_cancel]
    simp only [hcoord, columnMap, LinearIsometry.coe_toContinuousLinearMap]
  · have hz : n i = 0 := Nat.eq_zero_of_not_pos hi
    have he (m : ι → ℕ) : raise m i ≠ n := by
      intro h
      have hh := congrFun h i
      simp [raise, changeNumber, hz] at hh
    simp [he, hz]

private def referenceHilbert (H : Hilbert) (ι : Type) [Fintype ι] : Hilbert :=
  (hasSplit (Register ι) H).choose

private def referenceSplit (H : Hilbert) (ι : Type) [Fintype ι] :
    Split (Register ι) H (referenceHilbert H ι) :=
  (hasSplit (Register ι) H).choose_spec.some

private def referenceInsert (i : ι) : Between H (referenceHilbert H ι) :=
  pairWith (swapLegs (referenceSplit H ι)) (ket i)

private theorem referenceInsert_adjoint (i j : ι) (v : H.E) :
    (referenceInsert i).adjoint (referenceInsert j v) = if i = j then v else 0 := by
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪(referenceSplit H ι).pair (ket i) w, (referenceSplit H ι).pair (ket j) v⟫_ℂ = _
  rw [(referenceSplit H ι).inner, ket_inner]
  split <;> simp

private def cutoffRemoveAll (A : Columns H (ι → ℕ)) (cap : ℕ) :
    Between H (referenceHilbert H ι) :=
  ∑ i, (referenceInsert i).comp (cutoffCreate A cap i).adjoint

private theorem cutoffRemoveAll_adjoint_slot (A : Columns H (ι → ℕ)) (cap : ℕ)
    (i : ι) (v : H.E) :
    (cutoffRemoveAll A cap).adjoint (referenceInsert i v) = cutoffCreate A cap i v := by
  have hadj : (cutoffRemoveAll A cap).adjoint =
      ∑ i, (cutoffCreate A cap i).comp (referenceInsert i).adjoint := by
    simp [cutoffRemoveAll, ContinuousLinearMap.adjoint_comp]
  rw [hadj]
  simp only [sum_apply, ContinuousLinearMap.comp_apply,
    referenceInsert_adjoint, apply_ite (cutoffCreate A cap _), map_zero]
  simp

private def countProjection (A : Columns H (ι → ℕ)) (n : ι → ℕ) : Op H :=
  (columnMap A n).comp (columnMap A n).adjoint

private theorem countProjection_apply (A : Columns H (ι → ℕ)) (m n : ι → ℕ) (v : A.rem.E) :
    countProjection A m (A.V n v) = if m = n then A.V n v else 0 := by
  by_cases h : m = n
  · subst n
    simp only [countProjection, ContinuousLinearMap.comp_apply, columnMap_adjoint, ite_true]
    rfl
  · simp [countProjection, columnMap_adjoint, h]

private def cutoffProjection (A : Columns H (ι → ℕ)) (cap : ℕ) : Op H :=
  ∑ n ∈ occupations cap, countProjection A n

private theorem cutoffProjection_apply (A : Columns H (ι → ℕ)) (cap : ℕ) (n : ι → ℕ)
    (v : A.rem.E) :
    cutoffProjection A cap (A.V n v) = if occupationTotal n ≤ cap then A.V n v else 0 := by
  simp [cutoffProjection, countProjection_apply, Finset.sum_ite_eq', mem_occupations]

omit [Fintype ι] in
private theorem countProjection_nonneg (A : Columns H (ι → ℕ)) (n : ι → ℕ) :
    0 ≤ countProjection A n := by
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_self_comp_adjoint _)

private theorem cutoffProjection_star (A : Columns H (ι → ℕ)) (cap : ℕ) :
    IsStarProjection (cutoffProjection A cap) := by
  refine ⟨?_, ?_⟩
  · show cutoffProjection A cap * cutoffProjection A cap = cutoffProjection A cap
    apply onTotal (occupationColumns_total A)
    rintro ⟨n,v⟩
    change cutoffProjection A cap (cutoffProjection A cap (A.V n v)) = _
    by_cases hn : occupationTotal n ≤ cap <;> simp [cutoffProjection_apply, hn]
  · exact IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun n _ => countProjection_nonneg A n)

private def cutoffCount (A : Columns H (ι → ℕ)) (cap : ℕ) : Op H :=
  ∑ n ∈ occupations cap, (occupationTotal n : ℝ) • countProjection A n

private theorem cutoffCount_apply (A : Columns H (ι → ℕ)) (cap : ℕ) (n : ι → ℕ)
    (v : A.rem.E) :
    cutoffCount A cap (A.V n v) =
      if occupationTotal n ≤ cap then (occupationTotal n : ℝ) • A.V n v else 0 := by
  simp [cutoffCount, countProjection_apply, smul_ite, Finset.sum_ite_eq', mem_occupations]

private theorem cutoffCount_le (A : Columns H (ι → ℕ)) (cap : ℕ) :
    cutoffCount A cap ≤ (cap : ℝ) • (1 : Op H) := by
  apply sub_nonneg.mp
  have hsum : (cap : ℝ) • cutoffProjection A cap - cutoffCount A cap =
      ∑ n ∈ occupations cap, ((cap : ℝ) - occupationTotal n) • countProjection A n := by
    simp [cutoffProjection, cutoffCount, Finset.smul_sum, sub_smul, Finset.sum_sub_distrib]
  rw [show (cap : ℝ) • (1 : Op H) - cutoffCount A cap =
      (cap : ℝ) • (1 - cutoffProjection A cap) +
        ((cap : ℝ) • cutoffProjection A cap - cutoffCount A cap) by rw [smul_sub]; abel, hsum]
  exact add_nonneg
    (smul_nonneg (Nat.cast_nonneg _) ((cutoffProjection_star A cap).one_sub.nonneg))
    (Finset.sum_nonneg fun n hn =>
      smul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ((mem_occupations cap n).mp hn)))
        (countProjection_nonneg A n))

private theorem cutoffCreate_remove_sum (A : Columns H (ι → ℕ)) (cap : ℕ) :
    (cutoffRemoveAll A cap).adjoint.comp (cutoffRemoveAll A cap) = cutoffCount A cap := by
  apply onTotal (occupationColumns_total A)
  rintro ⟨n,v⟩
  change (cutoffRemoveAll A cap).adjoint ((cutoffRemoveAll A cap) (A.V n v)) = _
  rw [cutoffCount_apply]
  have hremove : cutoffRemoveAll A cap (A.V n v) =
      ∑ i, referenceInsert i ((cutoffCreate A cap i).adjoint (A.V n v)) := by
    simp [cutoffRemoveAll]
  rw [hremove, map_sum]
  simp_rw [cutoffRemoveAll_adjoint_slot, cutoffCreate_adjoint_apply]
  by_cases hn : occupationTotal n ≤ cap
  · simp only [hn, ite_true]
    have hterm (i : ι) : cutoffCreate A cap i ((Real.sqrt (n i : ℝ) : ℂ) • A.V (lower n i) v) =
        (n i : ℝ) • A.V n v := by
      by_cases hi : 0 < n i
      · have hl : occupationTotal (lower n i) < cap := by
          have hh := lower_total n i hi
          omega
        have hcoord : ((lower n i i : ℕ) : ℝ) + 1 = n i := by
          rw [show lower n i i = n i - 1 by simp [lower, changeNumber],
            Nat.cast_sub (show 1 ≤ n i from hi), Nat.cast_one, sub_add_cancel]
        rw [map_smul, cutoffCreate_apply, ite_eq_left hl, hcoord, raise_lower n i hi, smul_smul,
          ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.coe_smul]
      · have hz : n i = 0 := Nat.eq_zero_of_not_pos hi
        simp [hz]
    simp_rw [hterm, ← Finset.sum_smul, occupationTotal, Nat.cast_sum]
  · simp [hn]

private theorem cutoffRemoveAll_norm_sq (A : Columns H (ι → ℕ)) (cap : ℕ) :
    ‖cutoffRemoveAll A cap‖ ^ 2 ≤ (cap : ℝ) := by
  rw [pow_two, ← ContinuousLinearMap.norm_adjoint_comp_self, cutoffCreate_remove_sum]
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (Nat.cast_nonneg _) ?_).2
  · rw [Algebra.algebraMap_eq_smul_one]
    exact cutoffCount_le A cap
  · exact Finset.sum_nonneg fun n _ => smul_nonneg (Nat.cast_nonneg _) (countProjection_nonneg A n)

/-- Capped second quantization. The two cutoffs in the lowering and raising
factors refer to the same full occupation count on the literal columns. -/
def cappedOccupationLift (A : Columns H (ι → ℕ)) (cap : ℕ) (S : Op (Register ι)) : Op H :=
  (cutoffRemoveAll A cap).adjoint.comp
    (((referenceSplit H ι).left.pull S).comp (cutoffRemoveAll A cap))

theorem cappedOccupationLift_continuous (A : Columns H (ι → ℕ)) (cap : ℕ) :
    Continuous (cappedOccupationLift A cap) := by
  unfold cappedOccupationLift
  exact continuous_const.clm_comp
    (((referenceSplit H ι).left.pull.continuous).clm_comp continuous_const)

theorem cappedOccupationLift_norm (A : Columns H (ι → ℕ)) (cap : ℕ) (S : Op (Register ι)) :
    ‖cappedOccupationLift A cap S‖ ≤ (cap : ℝ) * ‖S‖ := by
  let D := cutoffRemoveAll A cap
  calc
    _ ≤ ‖D.adjoint‖ * ‖(referenceSplit H ι).left.pull S‖ * ‖D‖ := by
      unfold cappedOccupationLift
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)).trans_eq
          (mul_assoc _ _ _).symm)
    _ ≤ ‖D‖ ^ 2 * ‖S‖ := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      calc
        _ ≤ ‖D‖ * ‖S‖ * ‖D‖ := by
          gcongr
          exact pullNorm (referenceSplit H ι).left.toOperation S
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (cutoffRemoveAll_norm_sq A cap) (norm_nonneg _)

theorem cappedOccupationLift_selfAdjoint (A : Columns H (ι → ℕ)) (cap : ℕ)
    {S : Op (Register ι)} (hS : IsSelfAdjoint S) : IsSelfAdjoint (cappedOccupationLift A cap S) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  simp only [cappedOccupationLift, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ← pullAdjoint _ S, hS.adjoint_eq,
    ContinuousLinearMap.comp_assoc]

/-- The lift agrees with the literal two-step number update, including the
zero above-cap branch and a zero annihilation coefficient at vacant modes. -/
theorem cappedOccupationLift_apply {c : Constants} {x : Realized c}
    (A : Columns x.H (ι → ℕ)) (cap : ℕ) (S : Op (Register ι)) (n : ι → ℕ) (v : A.rem.E) :
    cappedOccupationLift A cap S (A.V n v) =
      if occupationTotal n ≤ cap then
        QG.Canonical.RelayBank.lifted A (fun i j => ⟪ket i, S (ket j)⟫_ℂ) n v else 0 := by
  have hsum (j : ι) : S (ket j) = ∑ i, ⟪ket i, S (ket j)⟫_ℂ • ket i := by
    simpa only [ket, OrthonormalBasis.repr_apply_apply] using
      ((EuclideanSpace.basisFun ι ℂ).sum_repr (S (ket j))).symm
  have hleft (j : ι) (y : x.H.E) :
      (referenceSplit x.H ι).left.pull S (referenceInsert j y) =
        ∑ i, ⟪ket i, S (ket j)⟫_ℂ • referenceInsert i y := by
    let P := pairWith (referenceSplit x.H ι) y
    change (referenceSplit x.H ι).left.pull S ((referenceSplit x.H ι).pair (ket j) y) = _
    rw [(referenceSplit x.H ι).first]
    change P (S (ket j)) = _
    conv_lhs => rw [hsum j, map_sum]
    simp only [map_smul]
    rfl
  have hremove : cutoffRemoveAll A cap (A.V n v) =
      ∑ j, referenceInsert j ((cutoffCreate A cap j).adjoint (A.V n v)) := by
    simp [cutoffRemoveAll]
  simp only [cappedOccupationLift, ContinuousLinearMap.comp_apply, hremove, cutoffCreate_adjoint_apply]
  by_cases hn : occupationTotal n ≤ cap
  · simp only [hn, ite_true, map_sum]
    change (∑ j, (cutoffRemoveAll A cap).adjoint
      ((referenceSplit x.H ι).left.pull S
        (referenceInsert j ((Real.sqrt (n j : ℝ) : ℂ) • A.V (lower n j) v)))) = _
    unfold QG.Canonical.RelayBank.lifted
    apply Finset.sum_congr rfl
    intro j _
    rw [hleft, map_sum]
    simp only [map_smul, cutoffRemoveAll_adjoint_slot]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hj : 0 < n j
    · have hl : occupationTotal (lower n j) < cap := by
        have hh := lower_total n j hj
        omega
      rw [cutoffCreate_apply, ite_eq_left hl, smul_smul, smul_smul]
      rfl
    · have hz : n j = 0 := Nat.eq_zero_of_not_pos hj
      simp [hz]
  · simp [hn]

end QG.Scalar.Records
