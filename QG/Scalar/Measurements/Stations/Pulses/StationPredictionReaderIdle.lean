import QG.Scalar.Measurements.Stations.Readout.StationSharpPrefixDerivative
import QG.Scalar.BlackHoles.Records.Memory.Triangle

/-! Joint graph transport through a reader with the entire writer register
retained on the idle leg. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Boson QG.Recognition QG.Witness QG.Spectral
open QG.Canonical.StationFlags QG.Scalar.Fields
open QG.Scalar.Integration (splitUnitary splitUnitary_pair)
open private pair_left_total from QG.Scalar.BlackHoles.Records.Memory.Triangle
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn
open private stationOrdinaryLift_op from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x}
  {ι Key : Type} {lab : Apparatus x} {T : OscFrame w ι}
  {R : Columns lab.equipment (StationNumberLabel ι Key)}
  {I : Finset ι} {key : Key} {F : Unitary lab.H lab.H}
  {G : ℝ → AxisIndex ↥I → Amp} {K Y E : Hilbert}

def stationPrefixIdleLift {JH : Hilbert} (J : Split JH K Y) (U : Unitary JH JH) : Unitary Y Y :=
  splitUnitary J U (LinearIsometryEquiv.refl ℂ _)

theorem stationPrefixIdleLift_op {JH : Hilbert} (J : Split JH K Y) (U : Unitary JH JH) :
    unitaryOp (stationPrefixIdleLift J U) = J.left.pull (unitaryOp U) := by
  apply onTotal (pairTotal J)
  rintro ⟨a,b⟩
  change stationPrefixIdleLift J U (J.pair a b) = _
  rw [stationPrefixIdleLift, splitUnitary_pair, J.first]
  rfl

theorem stationPrefixIdle_commute {JH : Hilbert} (J : Split JH K Y) {A B : Op JH} (h : Commute A B) :
    Commute (J.left.pull A) (J.left.pull B) := by
  show J.left.pull A * J.left.pull B = J.left.pull B * J.left.pull A
  rw [stationLeft_mul, stationLeft_mul, h.eq]

/-- Choose an auxiliary split realization of the same ordinary orbit
when the stationary equipment spectrum is irrelevant to the derivative. -/
def stationPrefixOrbitApparatus (J : Split x.H E Y) : Apparatus x :=
  let d := (exists_hilbertBasis ℂ E.E).choose_spec.choose
  QG.Scalar.Integration.apparatus J (basisSpectrum d (fun _ => 0))
    ((basisDiagonal d (fun _ => (0 : ℝ))).nonnegative (basisTotal d) fun _ => le_rfl)

private theorem stationPrefixWave_bounded (w : Field x) (lab : Apparatus x) {f : Amp}
    (hf : Amplitude f) : ∃ A : Spectrum lab.H,
    ∀ t, A.bounded (wave t) = stationPrefixOrbit lab f t := by
  obtain ⟨A,hA,_⟩ := stationSpectrumOnLeft lab.split (w.freeΦ (Real.sqrt 2 • f))
  refine ⟨A, fun t => ?_⟩
  rw [hA, stationPrefixOrbit_op]
  congr 1
  rw [mul_comm (Real.sqrt 2) t, mul_smul]
  exact ContinuousLinearMap.ext fun v => ((w.ordinary _ (line_valid hf (Real.sqrt 2))).1 t v).symm

theorem stationPredictionReaderIdle_axis (J : Split lab.H K Y)
    (D : Return lab T I G)
    (hF : StationSharpColumns (T := T) (R := R) (I := I) (key := key) F)
    (j : AxisIndex ↥I) (hf : Amplitude (G 0 j)) (cap : ℕ) (v : Y.E)
    (hv : J.left.pull (lab.split.right.pull
      (stationColumnProjection R {b | b.1 j.1.val ≤ cap})) v = v) :
    HasDerivAt (fun t => J.left.pull (stationPrefixOrbit lab (G 0 j) t)
      (stationPrefixIdleLift J (stationPrefixReturned D F) v))
      (Complex.I • stationPrefixIdleLift J (stationPrefixReturned D F)
        (J.left.pull (lab.split.right.pull (stationBoundedQuadrature R cap (j.1.val,j.2))) v)) 0 := by
  let Q := lab.split.right.pull (stationColumnProjection R {b | b.1 j.1.val ≤ cap})
  let B := lab.split.right.pull (stationBoundedQuadrature R cap (j.1.val,j.2))
  let U := stationPrefixReturned D F
  let V := stationPrefixIdleLift J U
  obtain ⟨A,hA⟩ := stationPrefixWave_bounded w lab hf
  obtain ⟨Z,hZ,hPair⟩ := stationSpectrumOnLeft J A
  have hCol (p : lab.H.E) (e : K.E) (hp : Q p = p) :
      Graph Z.operator (J.pair (U p) e) (J.pair (U (B p)) e) := by
    apply hPair
    apply ((stationWave_stone A).2 _ _).mp
    apply (stationPrefixReturned_axis_derivative D hF j cap p hp).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun t =>
      DFunLike.congr_fun (hA t) (U p)
  have hGraph := stationGraph_onTotal (A := Z)
    (pair_left_total (stationPairColumn_total lab.split T.toColumns R) J)
      ((unitaryOp V).comp (J.left.pull Q))
      ((unitaryOp V).comp ((J.left.pull B).comp (J.left.pull Q))) ?_ v
  · change Graph Z.operator (V (J.left.pull Q v))
      (V (J.left.pull B (J.left.pull Q v))) at hGraph
    rw [show J.left.pull Q v = v from hv] at hGraph
    apply (((stationWave_stone Z).2 _ _).mpr hGraph).congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro t
    change J.left.pull (stationPrefixOrbit lab (G 0 j) t) (V v) = Z.bounded (wave t) (V v)
    rw [hZ, hA]
  · rintro ⟨⟨⟨a,b,y⟩,u,z⟩,e⟩
    let p := lab.split.pair (T.V a u) (R.V (b,y) z)
    change Graph Z.operator (V (J.left.pull Q (J.pair p e)))
      (V (J.left.pull B (J.left.pull Q (J.pair p e))))
    rw [J.first, J.first]
    have hp : Q p = if b j.1.val ≤ cap then p else 0 := by
      change lab.split.right.pull (stationColumnProjection R {b | b.1 j.1.val ≤ cap})
        (lab.split.pair (T.V a u) (R.V (b,y) z)) = _
      rw [lab.split.second, stationColumnProjection_apply]
      simp only [Set.mem_ofPred_eq]
      change pairWith (QG.Scalar.Records.swapLegs lab.split) (T.V a u) _ = _
      split_ifs
      · rfl
      · exact map_zero (pairWith (QG.Scalar.Records.swapLegs lab.split) (T.V a u))
    by_cases hb : b j.1.val ≤ cap
    · have h := hp.trans (ite_eq_left hb)
      rw [h]
      change Graph Z.operator (stationPrefixIdleLift J U (J.pair p e))
        (stationPrefixIdleLift J U (J.pair (B p) e))
      simp only [stationPrefixIdleLift, splitUnitary_pair]
      exact hCol p e h
    · rw [hp, ite_eq_right hb, map_zero]
      change Graph Z.operator (V (pairWith J e 0)) (V (pairWith J e 0))
      rw [map_zero, map_zero]
      exact graphMem.mpr (Z.operator.graph.zero_mem)

end QG.Scalar.Measurements.Stations
