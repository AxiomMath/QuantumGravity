import QG.Scalar.Measurements.Stations.Recovery.StationBandLogicalMove
import QG.Scalar.Measurements.Stations.Pulses.StationPortInside
import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorReceiver

/-! The full decoder test factors into band tests after the passive undo. -/

noncomputable section
open scoped Classical InnerProductSpace BigOperators

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.RecordTape QG.Recognition QG.Witness QG.Canonical.StationRows
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem stationBandPortTest {N : ℕ} {k : Scale N} {Q : Mask}
    (B : HilbertBasis (StationBandBits k × ℕ) ℂ (StationCountRegister (StationBandNumbers k Q)).E)
    (J : Split (Logical k) (StationCountRegister (Fin k.s → ℕ)) (SurvivorNumber k Q))
    (hJ : ∀ i m y, ⟪stationCountBasis _ y, J.pair (ket i) (stationCountBasis _ m)⟫_ℂ =
      ∏ j, ⟪stationCountBasis _ (stationBandList k Q y j), B (stationBandBits k i j, m j)⟫_ℂ)
    {A : Layout k} {H : Hilbert} (T : Columns H (RegisterIndex A))
    (F : StationColumnFactor T (survivorReceiverIndex A Q))
    (U : Unitary H H) (hU : PassiveUndo A T Q U) :
    let e := stationBandBits k
    let test := fun X => pullOp U (F.split.left.pull (J.left.pull X))
    let unit := fun j a b => test (stationLogicalUnit e j a b)
    (∀ i h, test (mu i h) =
      ((Finset.univ : Finset (Fin k.s)).toList.map fun j => unit j (e i j) (e h j)).prod) ∧
    (∀ j a b, ∀ C : Op H,
      (∀ t : A.Ports, t.2.1 = j → ∀ n m, Commute C (stationNumberMove T t n m)) →
      Commute C (unit j a b)) := by
  intro e test unit
  have hOne : test 1 = 1 := by
    simp only [test, Channel.total, unitPull]
  have hPull (X Y : Op H) : pullOp U (X * Y) = pullOp U X * pullOp U Y := by
    apply ContinuousLinearMap.ext
    intro x
    change U.symm (X (Y (U x))) = U.symm (X (U (U.symm (Y (U x)))))
    rw [U.apply_symm_apply]
  have hMul (X Y : Op (Logical k)) : test (X * Y) = test X * test Y := by
    simp only [test, ← stationLeft_mul, hPull]
  constructor
  · intro i h
    rw [← stationLogicalUnits e i h]
    have hProd (l : List (Fin k.s)) :
        test ((l.map fun j => stationLogicalUnit e j (e i j) (e h j)).prod) =
          (l.map fun j => unit j (e i j) (e h j)).prod := by
      induction l with
      | nil => exact hOne
      | cons j l ih => rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, hMul, ih]
    exact hProd (Finset.univ : Finset (Fin k.s)).toList
  · intro j a b C hC
    let e₀ := survivorWrittenPort A Q
    let g := stationBandPort k Q j
    let F₀ : StationColumnFactor T (stationPortIndex A e₀) := F
    obtain ⟨G⟩ := stationColumnFactor_exists T (stationPortIndex A (g.trans e₀))
    obtain ⟨X,hX⟩ := stationBandLogicalMove B J hJ j a b
    let Y : Op (StationCountRegister (SurvivorPorts k Q → ℕ)) :=
      J.left.pull (stationLogicalUnit e j a b)
    have hInside : F₀.split.left.pull Y = G.split.left.pull X := by
      refine stationPortInside (ρ := SurvivorPorts k Q) (σ := StationBandPorts k Q)
        T e₀ g F₀ G Y X (fun y z => ?_)
      have h := hX y z
      by_cases hz : ∀ r, r ∉ Set.range (stationBandPort k Q j) → y r = z r
      · simpa only [g, ite_eq_left hz] using h
      · simpa only [g, ite_eq_right hz] using h
    change Commute C (pullOp U (F₀.split.left.pull Y))
    rw [hInside]
    have hBand (t : StationBandPorts k Q) : ((g.trans e₀) t).2.1 = j := rfl
    exact stationNumberLocal T (g.trans e₀) G U hU j hBand X C hC

end QG.Scalar.Measurements.Stations
