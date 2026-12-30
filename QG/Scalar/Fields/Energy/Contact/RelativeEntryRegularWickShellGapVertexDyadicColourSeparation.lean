import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicFloors
import Mathlib.Data.Nat.Sqrt
import QG.ScalarModel.Observables

/-! The enlarged physical annuli of distinct square blocks of one colour are disjoint. -/

noncomputable section

open Set
open QG.ScalarModel

namespace QG.Scalar.Fields

private theorem wickVertexDyadic_blockRadius (u v : ℕ)
    (hBlocks : Nat.sqrt u < Nat.sqrt v) (hColour : Nat.sqrt u % 2 = Nat.sqrt v % 2) :
    u + (2*Nat.sqrt u+4) ≤ v := by
  let m := Nat.sqrt u
  let n := Nat.sqrt v
  have hu : u < (m+1)^2 := Nat.lt_succ_sqrt' u
  have hv : n^2 ≤ v := Nat.sqrt_le' v
  have hmn : m + 2 ≤ n := by dsimp only [m, n]; omega
  have hsq : (m+2)^2 ≤ n^2 := Nat.pow_le_pow_left hmn 2
  have hGap : (m+1)^2 + (2*m+3) = (m+2)^2 := by ring
  change u + (2*m+4) ≤ v
  omega

private theorem wickVertexDyadic_blockLength (m : ℕ) (hm : 5 ≤ m) :
    144 * (4+((m : ℝ)+1)^2) < (2 : ℝ)^(2*m+4) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [show 2*(m+1)+4 = (2*m+4)+2 by omega, pow_add]
    push_cast
    calc
      _ ≤ 144 * (4+((m : ℝ)+1)^2) * (2 : ℝ)^2 := by nlinarith
      _ < _ := mul_lt_mul_of_pos_right ih (by positivity)

private theorem wickVertexDyadic_dyadicStageLength (u : ℕ) {j : ℝ}
    (hj : 3 ≤ j) (hjMax : j ≤ 1 + Real.log (1+(2 : ℝ)^u)) :
    wickVertexDyadicStageLength j ≤ 3 + (u : ℝ) := by
  have hj₀ : 0 < j := by linarith
  have logj : 0 ≤ Real.log j := Real.log_nonneg (by linarith)
  have hPow : 1 ≤ (2 : ℝ)^u := one_le_pow₀ (by norm_num)
  have hFront : 1+(2 : ℝ)^u ≤ (2 : ℝ)^(u+1) := by
    rw [pow_succ]
    linarith
  have hLog := Real.log_le_log (by positivity : 0 < 1+(2 : ℝ)^u) hFront
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hLog
  have hLogTwo : Real.log 2 ≤ 1 := by
    convert Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)) using 1
    norm_num
  have hU : ((u : ℝ)+1) * Real.log 2 ≤ ((u : ℝ)+1) * 1 :=
    mul_le_mul_of_nonneg_left hLogTwo (by positivity)
  unfold wickVertexDyadicStageLength
  linarith [Real.log_le_sub_one_of_pos hj₀,
    Real.log_le_sub_one_of_pos (show 0 < 1+Real.log j by positivity)]

/-- A start at exponent 25 suffices for the enlarged active annuli
used in the projected defect proof. The lower-exponent stage
satisfies the physical logarithmic guard. -/
theorem wickVertexDyadic_sameColourBand_disjoint {u v : ℕ}
    (hStart : 25 ≤ u) (hBlocks : Nat.sqrt u < Nat.sqrt v)
    (hColour : Nat.sqrt u % 2 = Nat.sqrt v % 2)
    {j j' : ℝ}
    (hj : 3 ≤ j) (hMax : j ≤ 1 + Real.log (1+(2 : ℝ)^u)) :
    let ann (w : ℕ) (k : ℝ) :=
      Icc (1 / (24*(2 : ℝ)^w*wickVertexDyadicStageLength k)) (6/(2 : ℝ)^w)
    Disjoint (ann u j) (ann v j') := by
  intro ann
  let m := Nat.sqrt u
  have hm : 5 ≤ m := Nat.le_sqrt'.mpr (by simpa using hStart)
  have hu : (u : ℝ) < ((m : ℝ)+1)^2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' u)
  have hLen := wickVertexDyadic_dyadicStageLength u hj hMax
  have hRadius := wickVertexDyadic_blockRadius u v hBlocks hColour
  have hScale : 144 * wickVertexDyadicStageLength j * (2 : ℝ)^u < (2 : ℝ)^v := by
    calc
      _ ≤ (144 * (4+((m : ℝ)+1)^2)) * (2 : ℝ)^u :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ < (2 : ℝ)^(2*m+4) * (2 : ℝ)^u :=
        mul_lt_mul_of_pos_right (wickVertexDyadic_blockLength m hm) (by positivity)
      _ = (2 : ℝ)^(u+(2*m+4)) := by
        rw [show (2 : ℝ)^(u+(2*m+4)) = (2 : ℝ)^u * (2 : ℝ)^(2*m+4) from pow_add ..]
        exact mul_comm _ _
      _ ≤ _ := pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) hRadius
  have hLenPos : 0 < wickVertexDyadicStageLength j := by
    unfold wickVertexDyadicStageLength
    have hlog : 0 ≤ Real.log j := Real.log_nonneg (by linarith)
    linarith [Real.log_nonneg (show 1 ≤ 1+Real.log j by linarith)]
  have hGap : 6/(2 : ℝ)^v < 1/(24*(2 : ℝ)^u*wickVertexDyadicStageLength j) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [hScale]
  rw [Set.disjoint_left]
  intro x hx hx'
  exact (not_le_of_gt hGap) (hx.1.trans hx'.2)

/-- The enlarged momentum band of a square block is the union of the
physical annuli of the shifted dyads belonging to that block. -/
def wickVertexDyadic_squareBlockBand (d : ℕ) (J : ℕ → ℝ) (m : ℕ) : Set Space3 :=
  {k | ∃ n, Nat.sqrt (d+n) = m ∧ ‖k‖ ∈
    Icc (1 / (24*(2 : ℝ)^(d+n)*wickVertexDyadicStageLength (J n))) (6/(2 : ℝ)^(d+n))}

theorem wickVertexDyadic_sameColourBlocks_disjoint {d : ℕ} (hd : 25 ≤ d) (J : ℕ → ℝ)
    (hJ : ∀ n, 3 ≤ J n ∧ J n ≤ 1+Real.log (1+(2 : ℝ)^(d+n))) {m m' : ℕ}
    (hDiff : m ≠ m') (hColour : m % 2 = m' % 2) :
    Disjoint (wickVertexDyadic_squareBlockBand d J m) (wickVertexDyadic_squareBlockBand d J m') := by
  rw [Set.disjoint_left]
  rintro k ⟨n, hn, hk⟩ ⟨n', hn', hk'⟩
  have hParity : Nat.sqrt (d+n) % 2 = Nat.sqrt (d+n') % 2 := by rwa [hn, hn']
  rcases lt_or_gt_of_ne hDiff with h | h
  · have hBlocks : Nat.sqrt (d+n) < Nat.sqrt (d+n') := by rwa [hn, hn']
    have hDisjoint := wickVertexDyadic_sameColourBand_disjoint (hd.trans (Nat.le_add_right d n))
      hBlocks hParity (j' := J n') (hJ n).1 (hJ n).2
    exact Set.disjoint_left.mp hDisjoint hk hk'
  · have hBlocks : Nat.sqrt (d+n') < Nat.sqrt (d+n) := by rwa [hn, hn']
    have hDisjoint := wickVertexDyadic_sameColourBand_disjoint (hd.trans (Nat.le_add_right d n'))
      hBlocks hParity.symm (j' := J n) (hJ n').1 (hJ n').2
    exact Set.disjoint_left.mp hDisjoint hk' hk

end QG.Scalar.Fields
