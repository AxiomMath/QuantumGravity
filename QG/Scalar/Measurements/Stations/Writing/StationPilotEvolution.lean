import QG.Scalar.Measurements.Stations.Writing.StationJointProduct
import QG.Scalar.Measurements.Stations.Writing.StationCopyDeriv
import QG.Scalar.Measurements.Stations.Writing.StationCopyDrive
import QG.Scalar.Measurements.Stations.Writing.StationCopyLab
import QG.Scalar.Measurements.Stations.Cells.StationColumnEvolution

/-! Propagate a pilot command's Weyl cost and change through its installed evolutions. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Witness
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)

set_option autoImplicit false

private theorem stationPilotSolution_lift {H K Y : Hilbert} (J₀ : Split H K Y)
    (G : ℝ → Op H) (U : ℝ → Unitary H H) {a B : ℝ}
    (hU : StationSolution G a U) (hB : ∀ s, ‖G s‖ ≤ B) :
    StationSolution (fun s => J₀.left.pull (G s)) a (fun s => stationPrefixIdleLift J₀ (U s)) := by
  have hOne : unitaryOp (U a) = 1 := ContinuousLinearMap.ext hU.1
  have hLift : unitaryOp (stationPrefixIdleLift J₀ (U a)) = 1 := by
    rw [stationPrefixIdleLift_op, hOne, J₀.left.total]
  exact ⟨fun v => DFunLike.congr_fun hLift v,
    (stationCopyDerivative J₀ U G ((norm_nonneg _).trans (hB a)) hB hU.2).2⟩

theorem stationPilotEvolution {c : Constants} {x : Realized c} {K Y : Hilbert}
    (P Q : StationCopy x) (R : Split x.H K Y) (G : ℝ → Op x.H)
    (U : ℝ → Unitary x.H x.H) {a b B M δ : ℝ}
    (hU : StationSolution G a U) (hB : ∀ s, ‖G s‖ ≤ B)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hc : ∀ s ∈ Set.Icc a b, StationWeylCost (originalSectors x) R (R.left.pull (G s)) M)
    (hd : ∀ s ∈ Set.Icc a b, StationColumnChange x R
      ((P.install R).left.pull (R.left.pull (G s)))
      ((Q.install R).left.pull (R.left.pull (G s))) δ)
    (t : ℝ) (ht : t ∈ Set.Icc a b) :
    let A := R.left.pull (P.J.left.pull (unitaryOp (U t)))
    let D := R.left.pull (Q.J.left.pull (unitaryOp (U t)))
    StationWeylCost (originalSectors x) R A ((t-a)*M) ∧
    StationColumnChange x R A D ((t-a)*δ*(1+(t-a)*M)) := by
  dsimp only
  let F (s : ℝ) := R.left.pull (G s)
  let V (s : ℝ) := stationPrefixIdleLift R (U s)
  let W (C : StationCopy x) (s : ℝ) := stationPrefixIdleLift (C.install R) (V s)
  let Fcopy (C : StationCopy x) (s : ℝ) := (C.install R).left.pull (F s)
  have hV : StationSolution F a V := stationPilotSolution_lift R G U hU hB
  have hF (s : ℝ) : ‖F s‖ ≤ B := (pullNorm R.left.toOperation _).trans (hB s)
  have hW (C : StationCopy x) : StationSolution (Fcopy C) a (W C) :=
    stationPilotSolution_lift (C.install R) F V hV hF
  have hLift (C : StationCopy x) :
      unitaryOp (W C t) = R.left.pull (C.J.left.pull (unitaryOp (U t))) := by
    simp only [W, V, stationPrefixIdleLift_op, C.field]
  rw [← hLift P, ← hLift Q]
  refine ⟨?_, StationColumnChange.evolve (W P) (W Q) (Fcopy P) (Fcopy Q)
    hM hδ (hW P).1 (hW Q).1 (fun s _ => (hW P).2 s) (fun s _ => (hW Q).2 s)
    (fun s hs => P.cost R (hc s hs)) hd t ht⟩
  rw [show unitaryOp (W P t) = (P.install R).left.pull (unitaryOp (V t)) from
    stationPrefixIdleLift_op (P.install R) (V t)]
  exact P.cost R (StationWeylCost.evolve V F hM hV.1 (fun s _ => hV.2 s) hc t ht).1

end QG.Scalar.Measurements.Stations
