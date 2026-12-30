import QG.Scalar.Fields.Peierls.WaitAuxiliaryTimeDerivative
import QG.Scalar.Fields.Peierls.WaitCausalMultiplierCarrier
import QG.Scalar.Fields.Peierls.WaitMultiplierSliceFormula
import QG.Scalar.Fields.Peierls.WaitMultiplierRealization
import QG.Scalar.Fields.Peierls.WaitRestoredSpatialChart

/-! Strong lapse and shift representatives of the exact restored causal slice. -/

noncomputable section

open Matrix Set
open scoped ContDiff ENNReal Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Canonical Canonical.BH.RegularFlow QG.Geometry
open QG.Scalar.Geometry QG.Scalar.Geometry.ADM QG.Scalar.Geometry.Dirichlet
open private wait_regularADM from QG.Scalar.Fields.Peierls.WaitCausalCanonicalSlots
open private auxiliarySlot_jet position_jet from QG.Scalar.Geometry.Dirichlet.StationaryRateJets

set_option maxHeartbeats 1600000

/-- With the stationary background spatial determinant bounded away from
zero, the exact restored causal variation has strong lapse and shift
representatives at the same date, smooth in the spatial variables. -/
theorem wait_restored_multiplierSlots {c : Constants} {x : Realized c} (B : StationaryEnergy c)
    (e : Canonical.Background x) (hRadius : e.radius ≤ B.radius) (hLift : e.lift = B.lift)
    {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length)
    {J ret adv : Source}
    (hr : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J ret true)
    (ha : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J adv false)
    (hrCarry : WaitSpatialCarrier d i ret) (haCarry : WaitSpatialCarrier d i adv)
    {u : ℝ → Potential 2} (hu : ContDiffOn ℝ ∞ u (interior d i))
    (hOrbit : ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => auxShift p.2 ((0,u p.1) : Auxiliary 2))
      (interior d i ×ˢ univ)) {t : ℝ} (ht : t ∈ interior d i)
    (hdet : ∃ ε > 0, ∀ r, ε ≤ (waitSpatialMetric e d i (t,r)).det) :
    let W := Null.movePoints (Canonical.waitMetric e d i) (Canonical.waitScalar e d i)
      (ret - adv) (wait_flatGaugeCorrectionVector e d i u)
    let H := waitSpatialMetric e d i
    let N := waitLapse e d i
    let V := fun j p => waitShift e d i p j
    ∃ w : Auxiliary 2,
      (∀ r, (realizeAux w).2.1 r = boundaryLapseVariation N V W.1 (t,r)) ∧
      (∀ j r, (realizeAux w).2.2 j r = boundaryShiftVariation H V W.1 j (t,r)) ∧
      ContDiff ℝ ∞ (realizeAux w).2.1 ∧ ∀ j, ContDiff ℝ ∞ ((realizeAux w).2.2 j) := by
  intro W H N V
  let y := Canonical.segment e d i t
  let b (s : ℝ) : Auxiliary 2 := (0,u s)
  let m : Function4 := fun p => (realizeAux (b p.1)).2.1 p.2
  let Y : Axis → Function4 := fun k p => (realizeAux (b p.1)).2.2 k p.2
  let A (r : Space3) := boundaryLapseVariation N V (ret - adv).1 (t,r)
  let D (j : Axis) (r : Space3) := boundaryShiftVariation H V (ret - adv).1 j (t,r)
  have hOpen : IsOpen (interior d i) := isOpen_Ioo
  have hBD : DifferentiableAt ℝ b t := by
    have h : ContDiffOn ℝ ∞ b (interior d i) := contDiffOn_const.prodMk hu
    exact (h.contDiffAt (hOpen.mem_nhds ht)).differentiableAt (by simp)
  have hTimeOrbit := auxShift_timeDerivative_smooth (b := b) hOpen hOrbit ht hBD
  have hT₀ := (spatialJets_realizeAux_of_translation hTimeOrbit (true, none)).1 0
  have hTi (j : Axis) := (spatialJets_realizeAux_of_translation hTimeOrbit (true, some j)).1 0
  have hAt (r : Space3) := (hOpen.prod isOpen_univ).mem_nhds
    (show (t,r) ∈ interior d i ×ˢ (univ : Set Space3) from ⟨ht,mem_univ _⟩)
  have hm (r : Space3) : DifferentiableAt ℝ m (t,r) :=
    ((contDiffOn_flatGaugeMultiplier (u := u) hOrbit none).contDiffAt (hAt r)).differentiableAt (by simp)
  have hY (j : Axis) (r : Space3) : DifferentiableAt ℝ (Y j) (t,r) :=
    ((contDiffOn_flatGaugeMultiplier (u := u) hOrbit (some j)).contDiffAt (hAt r)).differentiableAt (by simp)
  have hGaugeOrbit := waitGauge_multiplierOrbit_slice (u := u) hOrbit ht
  have hS₀ := spatialJets_realizeAux_of_translation hGaugeOrbit (true, none)
  have hSi (j : Axis) := spatialJets_realizeAux_of_translation hGaugeOrbit (true, some j)
  have hSeg := segment_branch e hd hi ht
  have hy : inBall B.radius y := ⟨hSeg.ball.1, hSeg.ball.2.trans_le hRadius⟩
  have hU := auxiliarySlot_jet B hy hSeg.smooth (false, none)
  have hBgN := auxiliarySlot_jet B hy hSeg.smooth (true, none)
  have hBgV (j : Axis) := auxiliarySlot_jet B hy hSeg.smooth (true, some j)
  let a := B.lift y
  have eN : (fun r : Space3 => N (t,r)) = (1 + a.2.1) := by
    change (fun r : Space3 => 1 + (e.lift y).2.1 r) = 1 + a.2.1
    rw [hLift]
    rfl
  have eV (j : Axis) : (fun r : Space3 => V j (t,r)) = a.2.2 j := by
    simp only [V, waitShift, hLift, a, y]
  have eH : (fun r : Space3 => H (t,r)) = spatialMetric c y a := by
    simp only [H, waitSpatialMetric, hLift, a, y]
  have hH (j k : Axis) : SpatialLpJets ∞ 3 (fun r : Space3 => H (t,r) j k) := by
    rw [show (fun r : Space3 => H (t,r) j k) = (fun r => spatialMetric c y a r j k) from
      congrArg (fun f : Space3 → Mat3 => fun r => f r j k) eH]
    change SpatialLpJets ∞ 3 (fun r => (1 + a.1.1 r) * kr j k + c.kappa * position y (tt j k) r)
    simpa only [auxiliarySlot, mul_comm (kr j k)] using
      (((SpatialLpJets.constant 3 1).add (hU.1 3)).scale (kr j k)).add
        ((position_jet hSeg.smooth (tt j k) 3).scale c.kappa)
  obtain ⟨ε,hε,hεH⟩ := hdet
  have hInv := (metricCoefficientJets hH hε hεH).1
  have hN (s : ℕ) : SpatialLpJets ∞ s (fun r : Space3 => N (t,r)) := by
    rw [eN]
    exact (SpatialLpJets.constant s 1).add (hBgN.1 s)
  have hV (j : Axis) (s : ℕ) : SpatialLpJets ∞ s (fun r : Space3 => V j (t,r)) := by
    rw [eV]
    exact hBgV j |>.1 s
  have hNd (j : Axis) : SpatialLpJets 2 3 (partialD (fun r : Space3 => N (t,r)) j) := by
    rw [eN, show partialD (1 + a.2.1) j = partialD a.2.1 j from funext fun r =>
      DFunLike.congr_fun (((hBgN.1 0).smooth 1).differentiable one_ne_zero r
        |>.hasFDerivAt.const_add (1 : ℝ)).fderiv (axis j)]
    exact hBgN.2 j 3
  have hVd (j k : Axis) : SpatialLpJets 2 3 (partialD (fun r : Space3 => V j (t,r)) k) := by
    rw [eV]
    exact (hBgV j).2 k 3
  have h₂ := gaugeMultiplier_spatialRemainderJets (hN 3) (hS₀.1 3)
    (fun j => hV j 3) (fun j => (hSi j).1 3) hInv hNd (fun j => hS₀.2 j 3)
    hVd (fun j k => (hSi j).2 k 3)
  have hTop := gaugeMultiplier_spatialRemainderJets (hN 0) (hS₀.1 0)
    (fun j => hV j 0) (fun j => (hSi j).1 0) (fun j k => (hInv j k).lower (by decide))
    (fun j => (hN 1).diff j) (fun j => (hS₀.1 1).diff j)
    (fun j k => (hV j 1).diff k) (fun j k => ((hSi j).1 1).diff k)
  obtain ⟨hA,hD⟩ := wait_causalDifference_compact_multipliers e hd hi hr ha hrCarry haCarry ht
  obtain ⟨wN,hwN⟩ := exists_scalar_multiplierVariation (slot (true, none) (deriv b t))
    h₂.1 hTop.1.value hA.1 hA.2
  choose wV hwV using fun j => exists_scalar_multiplierVariation (slot (true, some j) (deriv b t))
    (h₂.2 j) (hTop.2 j).value (hD j).1 (hD j).2
  let w : Auxiliary 2 := (0,wN,assembleVector wV)
  have he₀ (r : Space3) : (realizeAux w).2.1 r = scalarValue r wN := rfl
  have hei (j : Axis) (r : Space3) : (realizeAux w).2.2 j r = scalarValue r (wV j) := by
    change scalarValue r (vectorComponent j (assembleVector wV)) = _
    rw [vectorComponent_assembleVector]
  have hADM (r : Space3) : RegularADM H N V (t,r) := wait_regularADM e hd hi ht
  have hG (r : Space3) := flatGaugeVector_lapse_shift_slice (hADM r) (hm r) (fun j => hY j r)
  let M := Null.lie (admMetric H N V) (flatGaugeVector N m V Y)
  have hAdd (r : Space3) := boundaryMultiplierVariation_add H N V (ret - adv).1 M (t,r)
  have hW : W.1 = (ret - adv).1 + M := rfl
  have hTime₀ (r : Space3) : d4 m 0 (t,r) = scalarValue r (slot (true, none) (deriv b t)) :=
    d4_auxiliarySlot_timeDerivative (b := b) hOpen hOrbit ht hBD (true,none) r
  have hTimei (j : Axis) (r : Space3) :
      d4 (Y j) 0 (t,r) = scalarValue r (slot (true, some j) (deriv b t)) :=
    d4_auxiliarySlot_timeDerivative (b := b) hOpen hOrbit ht hBD (true,some j) r
  refine ⟨w,fun r => ?_,fun j r => ?_,?_,fun j => ?_⟩
  · rw [he₀, hwN, hW, (hAdd r).1]
    change _ = A r + boundaryLapseVariation N V M (t,r)
    rw [(hG r).1, hTime₀]
    exact add_comm _ _
  · rw [hei, hwV, hW, (hAdd r).2 j]
    change _ = D j r + boundaryShiftVariation H V M j (t,r)
    rw [(hG r).2 j, hTimei]
    exact add_comm _ _
  · rw [funext he₀, funext hwN]
    exact ((contDiff_infty.mpr hT₀.smooth).add (contDiff_infty.mpr h₂.1.smooth)).add hA.1
  · rw [funext (hei j), funext (hwV j)]
    exact ((contDiff_infty.mpr (hTi j).smooth).add
      (contDiff_infty.mpr (h₂.2 j).smooth)).add (hD j).1

end QG.Scalar.Fields
