import QG.Scalar.Measurements.Stations.Readout.StationPairIndex
import QG.Scalar.Measurements.Stations.Readout.StationMatrixTrial
import QG.Scalar.Measurements.Stations.Recovery.StationRestricted
import QG.Scalar.Measurements.Stations.Readout.StationSharpPrefixColumns

/-! Exact matrix transport and disjoint-mask commutation for the number-and-flag factor. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Scalar.Records
open QG.ScalarModel.Null QG.Canonical.Null QG.Canonical.StationRows QG.Canonical.Stations
open private stationMemoryBlock_flag stationMemoryBlock_base
  from QG.Scalar.Measurements.Stations.Writing.StationMemoryBlock
open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns

set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem stationPairMatrix_sandwich {H K : Hilbert} {n : ℕ}
    (V : Between H K) (hV : ∀ v, ‖V v‖ = ‖v‖)
    (A : Fin n → Fin n → Op K) (hA : matrixBound A) :
    matrixBound (fun i j => sandwich V (A i j)) := by
  have hNorm : ‖V‖ ≤ 1 :=
    V.opNorm_le_bound zero_le_one fun v => by rw [hV, one_mul]
  have hAdj : ‖V.adjoint‖ ≤ 1 := by rwa [ContinuousLinearMap.adjoint.norm_map]
  intro v
  change (∑ i, ‖∑ j, V.adjoint (A i j (V (v j)))‖ ^ 2) ≤ _
  calc
    _ ≤ ∑ i, ‖∑ j, A i j (V (v j))‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← map_sum]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      exact (V.adjoint.le_of_opNorm_le hAdj _).trans_eq (one_mul _)
    _ ≤ ∑ i, ‖V (v i)‖ ^ 2 := hA (fun i => V (v i))
    _ = _ := by simp only [hV]

variable {N : ℕ} {k : Scale N}
variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : QG.Canonical.Background x} {χ : Test} {b C L : ℝ} {ℋ : Harmonics}
  {P : Prior e χ b ℋ} {U : Slots P k} {T : PilotPlan w P N L C}

/-- A single record and one unit vector on the remaining leg compress all matrix entries. -/
theorem stationPairMatrix (D : Reader w S U T) (Q : Mask)
    (F : StationColumnFactor D.ports (stationPairIndex U.layout Q))
    (u : D.ports.rem.E) (hu : ‖u‖ = 1) (r : ↥T.records) {n : ℕ}
    (A : Fin n → Fin n → Op D.output) (hA : ∀ i j, A i j ∈ memoryAlgebra D Q) (hb : matrixBound A) :
    ∃ Z : Fin n → Fin n → Op (StationCountRegister (Fin k.s → StationPairLabel U.layout Q)),
      matrixBound Z ∧ ∀ i j, F.split.left.pull (Z i j) = D.blockRead (A i j) r := by
  let rest := F.restSplit.pair (stationCountBasis _ (stationMemoryBlock_base U.layout Q)) u
  let V := pairWith F.split rest
  let W := pairWith (swapLegs D.record) (ket r)
  have hRest : ‖rest‖ = 1 := by
    change ‖F.restSplit.pair (stationCountBasis _ (stationMemoryBlock_base U.layout Q)) u‖ = 1
    rw [pairNorm, (stationCountBasis _).orthonormal.1, hu, one_mul]
  have hKet : ‖ket r‖ = 1 := by
    rw [← stationRegisterBasis_ket]
    exact (stationRegisterBasis _).orthonormal.1 r
  have hV (v : (StationCountRegister (Fin k.s → StationPairLabel U.layout Q)).E) :
      ‖V v‖ = ‖v‖ := by
    change ‖F.split.pair v rest‖ = ‖v‖
    rw [pairNorm, hRest, mul_one]
  have hW (v : D.lab.equipment.E) : ‖W v‖ = ‖v‖ := by
    change ‖D.record.pair (ket r) v‖ = ‖v‖
    rw [pairNorm, hKet, one_mul]
  have hRead (X : Op D.output) : sandwich W X = D.blockRead X r := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro z
    rw [sandwichEntry, D.blockSpec]
    rfl
  let Z := fun i j => sandwich V (sandwich W (A i j))
  refine ⟨Z, stationPairMatrix_sandwich V hV _ (stationPairMatrix_sandwich W hW A hb), ?_⟩
  intro i j
  obtain ⟨B, hB⟩ := stationPairBlock D Q F u hu r (A i j) (hA i j)
  have hZ : Z i j = B := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro z
    change ⟪z, sandwich V (sandwich W (A i j)) y⟫_ℂ = _
    rw [hRead, ← hB, sandwichEntry]
    change ⟪F.split.pair z rest, F.split.left.pull B (F.split.pair y rest)⟫_ℂ = _
    rw [F.split.first, F.split.inner, inner_self_eq_norm_sq_to_K, hRest]
    simp
  rw [hZ, hB]

private theorem stationPairMatrix_change (A : Layout k) (Q : Mask)
    (a : A.Ports → ℕ) (y : A.Keys → Bool)
    (i : {p : A.Ports // ¬ A.inMask Q p}) (m : ℕ) :
    stationPairIndex A Q (changeNumber a i.val m, y) =
      ((stationPairIndex A Q (a,y)).1,
        (changeNumber (stationPairIndex A Q (a,y)).2.1 i m, (stationPairIndex A Q (a,y)).2.2)) := by
  apply Prod.ext
  · rw [stationPairIndex_part, stationPairIndex_part]
    funext j
    apply Prod.ext
    · funext p
      have hp : (p.1,j,p.2.val) ≠ i.val := fun h =>
        i.property (h ▸ p.2.property)
      change changeNumber a i.val m (p.1,j,p.2.val) = a (p.1,j,p.2.val)
      exact @Function.update_of_ne _ _ (Classical.decEq _) _ _ hp m a
    · rfl
  · apply Prod.ext
    · funext p
      change changeNumber a i.val m p.val = changeNumber (fun p => a p.val) i m p
      by_cases hp : p = i
      · subst p
        simp only [changeNumber, Function.update_self]
      · have hVal : p.val ≠ i.val := fun h => hp (Subtype.ext h)
        exact (@Function.update_of_ne _ _ (Classical.decEq _) _ _ hVal m a).trans
          (@Function.update_of_ne _ _ (Classical.decEq _) _ _ hp m (fun p => a p.val)).symm
    · rfl

private theorem stationPairMatrix_move (A : Layout k) (Q : Mask)
    {H : Hilbert} {V : Columns H (RegisterIndex A)}
    (F : StationColumnFactor V (stationPairIndex A Q))
    (i : {p : A.Ports // ¬ A.inMask Q p}) (n m : ℕ) :
    stationNumberMove V i.val n m =
      F.split.right.pull (stationNumberMove
        (stationSplitColumns F.restSplit (stationCountBasis (StationPairRest A Q))) i n m) := by
  let e := stationPairIndex A Q
  let Vrest := stationSplitColumns F.restSplit (stationCountBasis (StationPairRest A Q))
  let X := stationNumberMove Vrest i n m
  apply onTotal (stationColumns_total V)
  rintro ⟨⟨a,y⟩,v⟩
  change stationNumberMove V i.val n m (V.V (a,y) v) = F.split.right.pull X (V.V (a,y) v)
  rw [stationNumberMove_apply]
  conv_rhs => rw [← F.column (a,y) v, F.split.second]
  have hMove : X (F.restSplit.pair (stationCountBasis _ (e (a,y)).2) v) =
      if a i.val = n then
        F.restSplit.pair
          (stationCountBasis _ (changeNumber (e (a,y)).2.1 i m, (e (a,y)).2.2)) v
      else 0 :=
    stationNumberMove_apply Vrest i n m (e (a,y)).2.1 (e (a,y)).2.2 v
  rw [hMove]
  by_cases hn : a i.val = n
  · rw [ite_eq_left hn, ite_eq_left hn, ← F.column (changeNumber a i.val m,y) v,
      stationPairMatrix_change]
  · rw [ite_eq_right hn, ite_eq_right hn]
    exact ((pairWith (swapLegs F.split) _).map_zero).symm

/-- A number move in a disjoint mask acts on the other leg of the split. -/
theorem stationPairCommute (D : Reader w S U T) (Q R : Mask) (h : Disjoint Q R)
    (F : StationColumnFactor D.ports (stationPairIndex U.layout Q))
    (Z : Op (StationCountRegister (Fin k.s → StationPairLabel U.layout Q)))
    (X : Op D.lab.equipment)
    (hX : ∀ Y : Op D.lab.equipment,
      (∀ i : U.layout.Ports, U.layout.inMask R i → ∀ a b, Commute Y (stationNumberMove D.ports i a b)) →
      Commute Y X) :
    Commute (F.split.left.pull Z) X := by
  apply hX
  intro i hi a b
  have hOutside : ¬ U.layout.inMask Q i := fun hq => Finset.disjoint_left.mp h hq hi
  rw [stationPairMatrix_move U.layout Q F ⟨i,hOutside⟩ a b]
  exact split_commute F.split _ _

end QG.Scalar.Measurements.Stations
