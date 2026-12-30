import QG.Scalar.Measurements.Stations.Readout.StationSharpPrefixReturn
import QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns

/-! The two equipment cuts implement the total-number compression of the returned exchange. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness
open QG.Canonical.StationFlags

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}
  {ι Key : Type} {lab : Apparatus x} {T : OscFrame w ι}
  {R : Columns lab.equipment (StationNumberLabel ι Key)}
  {I : Finset ι} {key : Key} {F : Unitary lab.H lab.H}
  {G : ℝ → AxisIndex ↥I → Amp}

theorem stationWeylProjection (D : Return lab T I G) (hF : Sharp lab T R I key F)
    (cap : ℕ) (A : Op lab.H)
    (ha : ∀ a b y u v, let z := lab.split.pair (T.V a u) (R.V (b,y) v)
      A z = if (∑ j ∈ I, a j) ≤ cap ∧ (∑ j ∈ I, b j) ≤ cap then F z else 0) :
    let P := stationColumnProjection R {b | (∑ j ∈ I, b.1 j) ≤ cap}
    let Q := lab.split.right.pull P
    ‖Q‖ ≤ 1 ∧
    (∀ i : ↥I, ∀ v, lab.split.right.pull (stationColumnProjection R {b | b.1 i.val ≤ cap})
      (Q v) = Q v) ∧
    pullOp D.identify A = Q * unitaryOp (stationPrefixReturned D F) * Q := by
  intro P Q
  have hColumn (s : Set (StationNumberLabel ι Key)) (a b : ι → ℕ) (y : Key → Bool)
      (u : T.rem.E) (v : R.rem.E) :
      lab.split.right.pull (stationColumnProjection R s) (lab.split.pair (T.V a u) (R.V (b,y) v)) =
        if (b,y) ∈ s then lab.split.pair (T.V a u) (R.V (b,y) v) else 0 := by
    rw [lab.split.second, stationColumnProjection_apply]
    split
    · rfl
    · exact (pairWith (QG.Scalar.Records.swapLegs lab.split) (T.V a u)).map_zero
  have hCut (a b : ι → ℕ) (y : Key → Bool) (u : T.rem.E) (v : R.rem.E) :
      Q (lab.split.pair (T.V a u) (R.V (b,y) v)) =
        if (∑ j ∈ I, b j) ≤ cap then lab.split.pair (T.V a u) (R.V (b,y) v) else 0 := by
    let s : Set (StationNumberLabel ι Key) := {b | (∑ j ∈ I, b.1 j) ≤ cap}
    have h := hColumn s a b y u v
    by_cases hb : (∑ j ∈ I, b j) ≤ cap
    · rw [ite_eq_left hb]
      exact h.trans (ite_eq_left (show (b,y) ∈ s from hb))
    · rw [ite_eq_right hb]
      exact h.trans (ite_eq_right (show (b,y) ∉ s from hb))
  refine ⟨(pullNorm lab.split.right.toOperation P).trans (stationColumnProjection_norm _ _), ?_, ?_⟩
  · intro i
    let Qi := lab.split.right.pull (stationColumnProjection R {b | b.1 i.val ≤ cap})
    have hPort : Qi * Q = Q := by
      apply onTotal (stationPairColumn_total lab.split T.toColumns R)
      rintro ⟨⟨a,b,y⟩,u,v⟩
      let z := lab.split.pair (T.V a u) (R.V (b,y) v)
      change Qi (Q z) = Q z
      rw [show Q z = _ from hCut a b y u v]
      by_cases hb : (∑ j ∈ I, b j) ≤ cap
      · have hi : b i.val ≤ cap :=
          (Finset.single_le_sum (fun j _ => Nat.zero_le (b j)) i.property).trans hb
        rw [ite_eq_left hb]
        let si : Set (StationNumberLabel ι Key) := {b | b.1 i.val ≤ cap}
        exact (hColumn si a b y u v).trans (ite_eq_left (show (b,y) ∈ si from hi))
      · rw [ite_eq_right hb, map_zero]
    exact fun v => DFunLike.congr_fun hPort v
  · have hCompress : A = Q * unitaryOp F * Q := by
      apply onTotal (stationPairColumn_total lab.split T.toColumns R)
      rintro ⟨⟨a,b,y⟩,u,v⟩
      let z := lab.split.pair (T.V a u) (R.V (b,y) v)
      have hAfter : Q (F z) = if (∑ j ∈ I, a j) ≤ cap then F z else 0 := by
        have hSwap : (∑ j ∈ I, maskReplace b a I j) = ∑ j ∈ I, a j :=
          Finset.sum_congr rfl fun j hj => ite_eq_left hj
        rw [show F z = _ from hF a b y u v, hCut, hSwap]
      change A z = Q (F (Q z))
      rw [ha, show Q z = _ from hCut a b y u v]
      by_cases hb : (∑ j ∈ I, b j) ≤ cap
      · simp only [hb, and_true, ite_true]
        exact hAfter.symm
      · simp only [hb, and_false, ite_false, map_zero]
    have hMul (B C : Op lab.H) :
        pullOp D.identify (B * C) = pullOp D.identify B * pullOp D.identify C := by
      apply ContinuousLinearMap.ext
      intro v
      change D.identify.symm (B (C (D.identify v))) =
        D.identify.symm (B (D.identify (D.identify.symm (C (D.identify v)))))
      rw [D.identify.apply_symm_apply]
    rw [hCompress, hMul, hMul, stationPrefixReturned_op, show pullOp D.identify Q = Q from D.equipment P]

end QG.Scalar.Measurements.Stations
