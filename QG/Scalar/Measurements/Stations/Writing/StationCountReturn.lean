import QG.Scalar.Measurements.Stations.Pulses.StationPulseCounts
import QG.Scalar.Measurements.Stations.Pulses.StationPredictionReaderIdle
import QG.Scalar.Measurements.Stations.Writing.StationCopyBattery

/-! Equipment count tests through the returned exchange and battery wait. -/

noncomputable section
open scoped Classical InnerProductSpace Matrix

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Spectral QG.Boson
open QG.Canonical.StationFlags
open QG.Scalar.Records (split_commute)
open private stationPrefixWave_bounded from QG.Scalar.Measurements.Stations.Pulses.StationPredictionReaderIdle

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}
  {κ Key : Type} {lab : Apparatus x} {T : OscFrame w κ}
  {R : Columns lab.equipment (StationNumberLabel κ Key)}
  {I : Finset κ} {key : Key} {F : Unitary lab.H lab.H}
  {G : ℝ → AxisIndex ↥I → Amp} {K Y H Z : Hilbert}

/-- The bounded equipment quadrature differentiates after the waited exchange. -/
theorem stationCountForward (J : Split lab.H K Y)
    (D : Return lab T I G)
    (hF : StationSharpColumns (T := T) (R := R) (I := I) (key := key) F)
    (j : AxisIndex ↥I) (hf : Amplitude (G 0 j)) {L a t : ℝ}
    (hB : ∀ m j, Commute (unitaryOp (stationCopyBattery lab L a t))
      (lab.split.right.pull (stationBoundedQuadrature R m j)))
    (hA : ∀ m i, Commute (unitaryOp (stationCopyBattery lab L a t))
      (lab.split.right.pull (stationColumnProjection R {b | b.1 i ≤ m})))
    (cap : ℕ) (v : Y.E)
    (hv : J.left.pull (lab.split.right.pull
      (stationColumnProjection R {b | b.1 j.1.val ≤ cap})) v = v) :
    let W := stationCopyBattery lab L a t
    let U := stationPrefixIdleLift J ((W.trans (stationPrefixReturned D F)).trans W.symm)
    HasDerivAt (fun s => J.left.pull (stationPrefixOrbit lab (G 0 j) s) (U v))
      (Complex.I • U (J.left.pull
        (lab.split.right.pull (stationBoundedQuadrature R cap (j.1.val,j.2))) v)) 0 := by
  intro W U
  let WJ := stationPrefixIdleLift J W
  let FJ := stationPrefixIdleLift J (stationPrefixReturned D F)
  let A := J.left.pull (lab.split.right.pull
    (stationColumnProjection R {b | b.1 j.1.val ≤ cap}))
  let B := J.left.pull (lab.split.right.pull
    (stationBoundedQuadrature R cap (j.1.val,j.2)))
  let O (s : ℝ) := J.left.pull (stationPrefixOrbit lab (G 0 j) s)
  have hWA : Commute (unitaryOp WJ) A := by
    rw [stationPrefixIdleLift_op]
    exact stationPrefixIdle_commute J (hA cap j.1.val)
  have hWB : Commute (unitaryOp WJ) B := by
    rw [stationPrefixIdleLift_op]
    exact stationPrefixIdle_commute J (hB cap (j.1.val,j.2))
  have hv' : A (WJ v) = WJ v :=
    (DFunLike.congr_fun hWA.eq v).symm.trans (congrArg WJ hv)
  have hU (z : Y.E) : U z = WJ.symm (FJ (WJ z)) := by
    apply WJ.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    have hOp : unitaryOp WJ * unitaryOp U = unitaryOp FJ * unitaryOp WJ := by
      apply onTotal (pairTotal J)
      rintro ⟨p,e⟩
      simp only [WJ, U, FJ, mul_apply_eq_comp, stationPrefixIdleLift_op, J.first]
      change J.pair (W (W.symm (stationPrefixReturned D F (W p)))) e =
        J.pair (stationPrefixReturned D F (W p)) e
      rw [LinearIsometryEquiv.apply_symm_apply]
    exact DFunLike.congr_fun hOp z
  have hOrbit (s : ℝ) (z : Y.E) : WJ.symm (O s z) = O s (WJ.symm z) := by
    have hComm : Commute (O s) (unitaryOp WJ) := by
      rw [stationPrefixIdleLift_op]
      apply stationPrefixIdle_commute J
      rw [stationPrefixOrbit_op, stationCopyBattery_op]
      exact split_commute lab.split _ _
    have he : O s (WJ (WJ.symm z)) = WJ (O s (WJ.symm z)) :=
      DFunLike.congr_fun hComm.eq (WJ.symm z)
    rwa [LinearIsometryEquiv.apply_symm_apply, ← WJ.symm_apply_eq] at he
  have hDeriv := stationPredictionReaderIdle_axis J D hF j hf cap (WJ v) hv'
  let N := WJ.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hMoved := (N.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hDeriv
  change HasDerivAt (fun s => WJ.symm (O s (FJ (WJ v))))
    (WJ.symm (Complex.I • FJ (B (WJ v)))) 0 at hMoved
  have hBv : WJ (B v) = B (WJ v) := DFunLike.congr_fun hWB.eq v
  rw [map_smul, ← hBv, ← hU] at hMoved
  apply hMoved.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro s
  change O s (U v) = WJ.symm (O s (FJ (WJ v)))
  rw [hU, hOrbit]

/-- Test the incoming field derivative against the waited equipment columns. -/
theorem stationCountReturn (J : Split lab.H K Y) (Q : Split lab.equipment H Y)
    (hQ : ∀ O, Q.left.pull O = J.left.pull (lab.split.right.pull O))
    (D : Return lab T I G)
    (hF : StationSharpColumns (T := T) (R := R) (I := I) (key := key) F)
    (hg : ∀ j, Amplitude (G 0 j)) {L a t : ℝ}
    (hB : ∀ m j, Commute (unitaryOp (stationCopyBattery lab L a t))
      (lab.split.right.pull (stationBoundedQuadrature R m j)))
    (hA : ∀ m i, Commute (unitaryOp (stationCopyBattery lab L a t))
      (lab.split.right.pull (stationColumnProjection R {b | b.1 i ≤ m})))
    {ι : Type} [Fintype ι] (E : Submodule ℂ Z.E) (S : AxisIndex ι → Module.End ℂ Z.E)
    (V : Unitary Z Y) (P : Matrix (AxisIndex ι) (AxisIndex ↥I) ℝ)
    (hv : ∀ u ∈ E, ∀ j, HasDerivAt
      (fun s => J.left.pull (stationPrefixOrbit lab (G 0 j) s) (V u))
      (Complex.I • V (stationMomentAxis S (P.col j) u)) 0) :
    let W := stationCopyBattery lab L a t
    let U := stationPrefixIdleLift J ((W.trans (stationPrefixReturned D F)).trans W.symm)
    (∀ v, U (U v) = v) → StationCountAxes R Q I E S (V.trans U) P := by
  intro W U hU u hu j s n y a' b
  let k : AxisIndex ↥I := (j,s)
  let z := Q.pair (R.V (n,y) a') b
  let cap := n j.val
  let A := J.left.pull (lab.split.right.pull
    (stationColumnProjection R {l | l.1 j.val ≤ cap}))
  let B := J.left.pull (lab.split.right.pull (stationBoundedQuadrature R cap (j.val,s)))
  have hCap : A z = z := by
    dsimp only [A, z]
    rw [← hQ, Q.first, stationColumnProjection_apply]
    simp only [Set.mem_ofPred_eq, cap, le_refl, ite_true]
  have hQuad : B z =
      stationMomentStep s (n j.val) true • Q.pair (R.V (changeNumber n j.val (n j.val+1),y) a') b +
      stationMomentStep s (n j.val) false • Q.pair (R.V (changeNumber n j.val (n j.val-1),y) a') b := by
    dsimp only [B, z]
    rw [← hQ, Q.first, stationBoundedQuadrature_apply]
    simp only [cap, le_refl, ite_true]
    change pairWith Q b _ = _
    cases s <;>
      simp [stationMomentStep, ← Complex.coe_smul, smul_smul, sub_eq_add_neg]
    all_goals rfl
  have hTest := stationCountForward J D hF k (hg k) hB hA cap z hCap
  obtain ⟨X,hX⟩ := stationPrefixWave_bounded w lab (hg k)
  obtain ⟨Y',hY',_⟩ := stationSpectrumOnLeft J X
  have hOrbit (s' : ℝ) (v : Y.E) :
      J.left.pull (stationPrefixOrbit lab (G 0 k) s') v = stationWave Y' s' v := by
    change _ = Y'.bounded (wave s') v
    rw [hY', hX]
  have hGraph {p q : Y.E} (h : HasDerivAt
      (fun s' => J.left.pull (stationPrefixOrbit lab (G 0 k) s') p) (Complex.I • q) 0) :
      Graph Y'.operator p q :=
    ((stationWave_stone Y').2 _ _).mp
      (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s' => (hOrbit s' p).symm))
  have hInner : ⟪B z,U (V u)⟫_ℂ = ⟪z,U (V (stationMomentAxis S (P.col k) u))⟫_ℂ := calc
    _ = ⟪U (B z),V u⟫_ℂ := by
      simpa only [hU] using (U.inner_map_map (B z) (U (V u))).symm
    _ = ⟪U z,V (stationMomentAxis S (P.col k) u)⟫_ℂ :=
      symmetricPair (realSymmetric Y' (f := id) measurable_id)
        (hGraph (show HasDerivAt _ (Complex.I • U (B z)) 0 from hTest)) (hGraph (hv u hu k))
    _ = _ := by
      simpa only [hU] using (U.inner_map_map (U z) (V (stationMomentAxis S (P.col k) u))).symm
  simpa only [hQuad, z, k, LinearIsometryEquiv.trans_apply] using hInner

end QG.Scalar.Measurements.Stations
