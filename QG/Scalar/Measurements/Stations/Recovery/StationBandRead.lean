import QG.Scalar.Measurements.Stations.Recovery.StationSingleBand
import QG.Scalar.Measurements.Stations.Recovery.StationProductSplit
import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorBasis

/-! One bandwise read on the entire number space, with its missing-word labels. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Spectral QG.Canonical.StationRows
open scoped Classical InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {N : ℕ} {k : Scale N} {Q : Mask} {C : Encoder}

/-- Each number label has one syndrome index per band. Every local
basis vector, including those outside the letter planes, has its own
logical label and syndrome, independent of the other bands. -/
structure StationBandRead (C : Encoder) (k : Scale N) (Q : Mask) where
  basis : HilbertBasis (StationBandBits k × ℕ) ℂ (StationCountRegister (StationBandNumbers k Q)).E
  split : Split (Logical k) (StationCountRegister (Fin k.s → ℕ)) (SurvivorNumber k Q)
  product : ∀ i m y, ⟪stationCountBasis _ y, split.pair (ket i) (stationCountBasis _ m)⟫_ℂ =
    ∏ j, ⟪stationCountBasis _ (stationBandList k Q y j), basis (stationBandBits k i j, m j)⟫_ℂ
  index : Missing (stationSingleScale k) Q ↪ ℕ
  column : ∀ i m, split.pair (ket i)
      (stationCountBasis _ (fun j => index (stationBandMissing k Q m j))) =
    survivorNumberCol C Q i m

theorem stationBandRead_exists (C : Encoder) (hC : FiveCode C) (k : Scale N)
    (Q : Mask) (hQ : Q.card = 3) : Nonempty (StationBandRead C k Q) := by
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0 < Q.card by rw [hQ]; decide)
  let p : k.Places := (⟨0,k.usable.2.2.1⟩,⟨0,k.usable.2.2.2⟩)
  let port : StationBandPorts k Q := ⟨(p,0,d),hd⟩
  let : Infinite (StationBandNumbers k Q) :=
    Infinite.of_injective (fun n : ℕ => fun _ : StationBandPorts k Q => n)
      (fun _ _ h => congrFun h port)
  let k₁ := stationSingleScale k
  obtain ⟨m,hm⟩ := Countable.exists_injective_nat (Missing k₁ Q)
  let f : Missing k₁ Q ↪ ℕ := ⟨m,hm⟩
  let v (t : StationBandBits k × Missing k₁ Q) :=
    survivorNumberCol (k := k₁) C Q t.1 t.2
  obtain ⟨B,hB⟩ := stationSurvivorBasis f v (survivorNumberCol_orthonormal (k := k₁) C hC Q hQ)
  obtain ⟨J,hJ⟩ := stationProductSplit (stationBandBits k) (stationBandList k Q) B
  refine ⟨⟨B,J,hJ,f,?_⟩⟩
  intro i s
  apply eqByTotal (basisTotal (stationCountBasis (SurvivorPorts k Q → ℕ)))
  intro y
  rw [hJ, stationBandEntry]
  exact Finset.prod_congr rfl fun j _ => congrArg
    (fun z => ⟪stationCountBasis _ (stationBandList k Q y j),z⟫_ℂ)
    (hB (stationBandBits k i j) (stationBandMissing k Q s j))

theorem StationBandRead.entry (R : StationBandRead C k Q) (X : Op (Logical k))
    (i j : k.Places → Shares.String k.s) (m : Missing k Q) :
    ⟪survivorNumberCol C Q i m,R.split.left.pull X (survivorNumberCol C Q j m)⟫_ℂ =
      ⟪ket i, X (ket j)⟫_ℂ := by
  rw [← R.column, ← R.column, R.split.first, R.split.inner, stationBasis_inner, ite_eq_left rfl, mul_one]

end QG.Scalar.Measurements.Stations
