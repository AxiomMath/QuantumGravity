import QG.Scalar.Measurements.Stations.Writing.StationCountBridge
import QG.Scalar.Measurements.Stations.Pulses.StationMomentBridge
import QG.Scalar.Measurements.Stations.Pulses.StationPulseCounts

/-! Bounded count intertwining from the common tested axes of two stocks. -/

noncomputable section
open scoped Classical InnerProductSpace

open QG.ScalarModel QG.Recognition QG.Witness QG.Canonical.StationFlags

set_option autoImplicit false

namespace QG.Scalar.Measurements.Stations

/-- One bridge compares the installed columns and commutes with all bounded
number moves at ports whose two tests use the same axis coefficients. -/
theorem stationAxesBridge {ι κ Key : Type} [Fintype ι] {I H K K' Y : Hilbert}
    (T : Columns H (StationNumberLabel κ Key)) (J : Split H K Y) (J' : Split H K' Y)
    (hJ : ∀ X, J.left.pull X = J'.left.pull X)
    (A B : (ι → ℕ) → Iso I Y)
    (ha : ∀ m n, m ≠ n → ∀ x y, ⟪A m x,A n y⟫_ℂ = 0)
    (hb : ∀ m n, m ≠ n → ∀ x y, ⟪B m x,B n y⟫_ℂ = 0)
    (R S : AxisIndex ι → Module.End ℂ Y.E)
    (hR : StationMomentLadder (fun n => A n) R)
    (hS : StationMomentLadder (fun n => B n) S)
    (U V : Unitary Y Y) (keep : κ → Prop)
    (test : ∀ i, keep i → ∃ L : Finset κ, i ∈ L ∧
      ∃ P : Matrix (AxisIndex ι) (AxisIndex ↥L) ℝ,
        StationCountAxes T J L (stationMomentCore (fun n => A n)) R U P ∧
        StationCountAxes T J' L (stationMomentCore (fun n => B n)) S V P) :
    ∃ D : Op Y,
      (∀ n v, D (U (A n v)) = V (B n v)) ∧
      (∀ n v, D.adjoint (V (B n v)) = U (A n v)) ∧
      ∀ i, keep i → ∀ n m, Commute D (J.left.pull (stationNumberMove T i n m)) := by
  obtain ⟨D,hDA,hDB,hWeak⟩ := stationMomentBridge A B ha hb R S hR hS U V
  refine ⟨D,hDA,hDB,?_⟩
  intro i hi
  obtain ⟨L,hL,P,hA,hB⟩ := test i hi
  let j : ↥L := ⟨i,hL⟩
  have hMoves := stationCountBridge T J J' i D (by
    intro s n m y z a b a' b'
    apply hWeak (P.col (j,s))
    · intro u hu
      exact hA u hu j s n y a b
    · intro u hu
      exact hB u hu j s m z a' b')
  intro n m
  have h := hMoves n m
  rw [← hJ] at h
  exact h.symm

end QG.Scalar.Measurements.Stations
