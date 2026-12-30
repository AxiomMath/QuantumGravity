import QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns

/-! Sharp and number-cut exchanges on the original station apparatus. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness
open QG.Canonical
open QG.Scalar.Records (split_commute)

set_option autoImplicit false

variable {ι Key : Type}

private abbrev ExchangeLabel (ι Key : Type) := (ι → ℕ) × ((ι → ℕ) × (Key → Bool))

private def exchangeLabel (I : Finset ι) (key : Key) (p : ExchangeLabel ι Key) :
    ExchangeLabel ι Key :=
  (maskReplace p.1 p.2.1 I, maskReplace p.2.1 p.1 I, FlagStock.flip p.2.2 key)

private theorem maskReplace_twice (I : Finset ι) (a b : ι → ℕ) :
    maskReplace (maskReplace a b I) (maskReplace b a I) I = a := by
  funext i
  by_cases hi : i ∈ I <;> simp [maskReplace, hi]

private theorem exchangeLabel_involutive (I : Finset ι) (key : Key) :
    Function.Involutive (exchangeLabel I key) := by
  rintro ⟨a, b, y⟩
  have hy : FlagStock.flip (FlagStock.flip y key) key = y := by
    funext j
    by_cases hj : j = key
    · subst j
      simp [FlagStock.flip]
    · simp [FlagStock.flip, Function.update_of_ne hj]
  simp only [exchangeLabel, maskReplace_twice, hy]

private theorem exchangeLabel_cap (I : Finset ι) (key : Key) (cap : ℕ)
    (p : ExchangeLabel ι Key) :
    ((∑ j ∈ I, (exchangeLabel I key p).1 j) ≤ cap ∧
        (∑ j ∈ I, (exchangeLabel I key p).2.1 j) ≤ cap) ↔
      (∑ j ∈ I, p.1 j) ≤ cap ∧ (∑ j ∈ I, p.2.1 j) ≤ cap := by
  have hsum (a b : ι → ℕ) : (∑ j ∈ I, maskReplace a b I j) = ∑ j ∈ I, b j :=
    Finset.sum_congr rfl fun j hj => by simp [maskReplace, hj]
  simp only [exchangeLabel, hsum, and_comm]

variable {c : Constants} {x : Realized c} {w : Field x}
variable (lab : Apparatus x) (T : OscFrame w ι)
  (R : Columns lab.equipment ((ι → ℕ) × (Key → Bool))) (I : Finset ι) (key : Key)

/-- The nominal sharp exchange is the involutive permutation of the paired
occupation labels, acting identically on both unlabelled factors. -/
theorem exists_stationSharp : ∃ U : Unitary lab.H lab.H, StationFlags.Sharp lab T R I key U := by
  let column := stationPairColumn lab.split T.toColumns R
  let swap (p : ExchangeLabel ι Key × (T.rem.E × R.rem.E)) :=
    (exchangeLabel I key p.1, p.2)
  have hSwap : Function.Involutive swap := fun p =>
    Prod.ext (exchangeLabel_involutive I key p.1) rfl
  have hTotal : Total column := stationPairColumn_total lab.split T.toColumns R
  have hOut : Total (column ∘ swap) := by
    rw [totalSpan, Set.range_comp, hSwap.surjective.range_eq, Set.image_univ]
    exact (totalSpan _).mp hTotal
  have hGram : Matrix.gram ℂ column = Matrix.gram ℂ (column ∘ swap) := by
    ext p q
    simp only [Matrix.gram_apply, Function.comp_apply, column, stationPairColumn_inner, swap]
    by_cases hp : p.1 = q.1
    · simp only [hp, ite_true]
    · have hs : exchangeLabel I key p.1 ≠ exchangeLabel I key q.1 :=
        fun he => hp ((exchangeLabel_involutive I key).injective he)
      simp only [hp, hs, ite_false]
  obtain ⟨U, hU⟩ := totalEquiv hTotal hOut hGram
  exact ⟨U, fun a b y v u => hU ((a, b, y), (v, u))⟩

private theorem stationSharp_involutive (U : Unitary lab.H lab.H)
    (hU : StationFlags.Sharp lab T R I key U) : Function.Involutive U := by
  let column := stationPairColumn lab.split T.toColumns R
  have hcol (p : ExchangeLabel ι Key × (T.rem.E × R.rem.E)) :
      U (column p) = column (exchangeLabel I key p.1, p.2) :=
    hU p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2
  have hSq : U.trans U = LinearIsometryEquiv.refl ℂ lab.H.E := by
    apply unitaryOnTotal (stationPairColumn_total lab.split T.toColumns R)
    intro p
    change U (U (column p)) = column p
    rw [hcol, hcol, exchangeLabel_involutive]
  intro v
  exact DFunLike.congr_fun hSq v

/-- Cut the nominal sharp exchange by the occupation projections on the two
actual legs. The product is a self-adjoint contraction with the stated
column action for all occupations and both multiplicity vectors. -/
theorem exists_stationExchangeCut (U : Unitary lab.H lab.H)
    (hU : StationFlags.Sharp lab T R I key U) (cap : ℕ) :
    ∃ V : Op lab.H, IsSelfAdjoint V ∧ ‖V‖ ≤ 1 ∧ ∀ a b y v u,
      let z := lab.split.pair (T.V a v) (R.V (b, y) u)
      V z = if (∑ j ∈ I, a j) ≤ cap ∧ (∑ j ∈ I, b j) ≤ cap then U z else 0 := by
  let left := stationColumnProjection T.toColumns {a | (∑ j ∈ I, a j) ≤ cap}
  let right := stationColumnProjection R {p | (∑ j ∈ I, p.1 j) ≤ cap}
  let A := lab.split.left.pull left
  let B := lab.split.right.pull right
  let W := unitaryOp U
  let column := stationPairColumn lab.split T.toColumns R
  have hA : IsSelfAdjoint A := by
    change (lab.split.left.pull left).adjoint = lab.split.left.pull left
    rw [← pullAdjoint, (stationColumnProjection_selfAdjoint _ _).adjoint_eq]
  have hB : IsSelfAdjoint B := by
    change (lab.split.right.pull right).adjoint = lab.split.right.pull right
    rw [← pullAdjoint, (stationColumnProjection_selfAdjoint _ _).adjoint_eq]
  have hAB : IsSelfAdjoint (A * B) := by
    rw [isSelfAdjoint_iff, star_mul, hA.star_eq, hB.star_eq]
    exact (split_commute lab.split left right).eq.symm
  have hSymm : U.symm = U := by
    apply LinearIsometryEquiv.ext
    intro v
    exact U.symm_apply_eq.mpr (stationSharp_involutive lab T R I key U hU v).symm
  have hW : IsSelfAdjoint W := by
    change W.adjoint = W
    exact U.adjoint_eq_symm.trans (congrArg unitaryOp hSymm)
  have hcol (p : ExchangeLabel ι Key × (T.rem.E × R.rem.E)) :
      U (column p) = column (exchangeLabel I key p.1, p.2) :=
    hU p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2
  have hcut (p : ExchangeLabel ι Key × (T.rem.E × R.rem.E)) :
      (A * B) (column p) =
        if (∑ j ∈ I, p.1.1 j) ≤ cap ∧ (∑ j ∈ I, p.1.2.1 j) ≤ cap
        then column p else 0 := by
    have hleft : A (column p) =
        if (∑ j ∈ I, p.1.1 j) ≤ cap then column p else 0 := by
      simp only [A, column, stationPairColumn, lab.split.first, left,
        stationColumnProjection_apply, Set.mem_ofPred_eq]
      split
      · rfl
      · exact (pairWith lab.split (R.V p.1.2 p.2.2)).map_zero
    have hright : B (column p) =
        if (∑ j ∈ I, p.1.2.1 j) ≤ cap then column p else 0 := by
      simp only [B, column, stationPairColumn, lab.split.second, right,
        stationColumnProjection_apply, Set.mem_ofPred_eq]
      split
      · rfl
      · exact (pairWith (Records.swapLegs lab.split) (T.V p.1.1 p.2.1)).map_zero
    change A (B (column p)) = _
    rw [hright]
    by_cases hb : (∑ j ∈ I, p.1.2.1 j) ≤ cap
    · simp only [hb, ite_true, and_true, hleft]
    · simp [hb]
  have hComm : Commute (A * B) W := by
    show (A * B) * W = W * (A * B)
    apply onTotal (stationPairColumn_total lab.split T.toColumns R)
    intro p
    change (A * B) (U (column p)) = U ((A * B) (column p))
    rw [hcol, hcut, hcut]
    simp only [exchangeLabel_cap]
    split
    · exact (hcol p).symm
    · simp
  refine ⟨W * (A * B), ?_, ?_, ?_⟩
  · rw [isSelfAdjoint_iff, star_mul, hAB.star_eq, hW.star_eq]
    exact hComm.eq
  · have hAnorm : ‖A‖ ≤ 1 := (pullNorm lab.split.left.toOperation left).trans
      (stationColumnProjection_norm _ _)
    have hBnorm : ‖B‖ ≤ 1 := (pullNorm lab.split.right.toOperation right).trans
      (stationColumnProjection_norm _ _)
    have hABnorm : ‖A * B‖ ≤ 1 := (norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg B) hAnorm).trans hBnorm)
    exact (norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _)
        U.toLinearIsometry.norm_toContinuousLinearMap_le).trans hABnorm)
  · intro a b y v u
    let p : ExchangeLabel ι Key × (T.rem.E × R.rem.E) := ((a, b, y), (v, u))
    change U ((A * B) (column p)) =
      if (∑ j ∈ I, p.1.1 j) ≤ cap ∧ (∑ j ∈ I, p.1.2.1 j) ≤ cap
      then U (column p) else 0
    rw [hcut]
    split <;> simp

end QG.Scalar.Measurements.Stations
