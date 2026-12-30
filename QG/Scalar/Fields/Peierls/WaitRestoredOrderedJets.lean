import QG.Scalar.Fields.Peierls.WaitOrderedRateJets
import QG.Scalar.Fields.Peierls.WaitGaugeRestoredSpectrum

/-! Ordered spatial L² jets of the exact restored Legendre direction. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace QG.Scalar.Fields

open ScalarModel Canonical Canonical.BH.RegularFlow QG.Geometry QG.Geometry.Hamiltonian
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private auxiliarySlot_jet position_jet position_gradient_jet velocity_jet metric_gradient_jet momentum_jet
  from QG.Scalar.Geometry.Dirichlet.StationaryRateJets
open private smoothCompact_spatialJets from QG.Scalar.Fields.Peierls.WaitGaugeRestoredJets

set_option maxHeartbeats 1600000

private theorem orderedRateJetBounds_of_stationary {c : Constants} (B : StationaryEnergy c)
    {y : Amp} (hy : inBall B.radius y) (hs : SmoothEnergy y) (n : ℕ)
    {b : Auxiliary 2} (hb : ContDiff ℝ ∞ (fun r : Space3 => auxShift r b))
    (hdet : ∃ ε > 0, ∀ x, ε ≤ (spatialMetric c y (B.lift y) x).det) :
    let a := B.lift y
    let z := Energy.data y
    let p := Energy.potentials a
    OrderedRateJetBounds n (z.metric c p) (z.momentum c p)
      (realizeAux b).2.1 (realizeAux b).2.2 z.pi (partialD z.phi) := by
  intro a z p
  have hu := auxiliarySlot_jet B hy hs (false, none)
  have hY (i : Axis) := auxiliarySlot_jet B hy hs (false, some i)
  have hN := spatialJets_realizeAux_of_translation hb (true, none)
  have hV (i : Axis) := spatialJets_realizeAux_of_translation hb (true, some i)
  refine ⟨?_,?_,?_,hN.1 _,fun i j => (hN.2 j (n + 1)).diff i,fun i => (hV i).1 _,
    fun i j => (hV i).2 j _,?_,?_,(velocity_jet hs sc (n + 1)).1,(velocity_jet hs sc n).2,
    fun i => position_gradient_jet hs sc i (n + 1),fun i => (position_jet hs sc (n + 1)).diff i⟩
  · intro i j
    change SpatialLpJets ∞ (n + 1) (fun x => (1 + a.1.1 x) * kr i j + c.kappa * position y (tt i j) x)
    simpa only [a, auxiliarySlot, mul_comm (kr i j)] using
      (((SpatialLpJets.constant (n + 1) 1).add (hu.1 (n + 1))).scale (kr i j)).add
        ((position_jet hs (tt i j) (n + 1)).scale c.kappa)
  · intro k i j
    rw [Energy.metric_data]
    exact metric_gradient_jet hs (hu.1 (n + 1 + 1)) (hu.2 k (n + 1))
  · rwa [Energy.metric_data]
  · rw [Energy.momentum_data]
    exact fun i j => momentum_jet (fun i j => (hY i).2 j (n + 1)) (velocity_jet hs (tt i j) (n + 1)).1
  · rw [Energy.momentum_data]
    exact fun i j => momentum_jet (fun i j => ((hY i).1 (n + 1)).diff j) (velocity_jet hs (tt i j) n).2

/-- The compact causal slots and the canonical gauge generator yield
arbitrary-order jets at each fixed interior date, on spatial Lebesgue measure. -/
theorem wait_causalDifferenceRestored_orderedJets {c : Constants} {x : Realized c}
    (B : StationaryEnergy c) (e : Canonical.Background x) (hRadius : e.radius ≤ B.radius)
    (hLift : e.lift = B.lift) {d : History} {i : ℕ} (hd : Canonical.Regular e d)
    (hi : i < d.length) {J ret adv : Source}
    (hr : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J ret true)
    (ha : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J adv false)
    (hrCarry : WaitSpatialCarrier d i ret) (haCarry : WaitSpatialCarrier d i adv)
    {u : ℝ → Potential 2}
    (hu : ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => auxShift p.2 ((0,u p.1) : Auxiliary 2))
      (interior d i ×ˢ univ)) {t : ℝ} (ht : t ∈ interior d i)
    (hdet : ∃ ε > 0, ∀ x, ε ≤ (spatialMetric c (Canonical.segment e d i t)
      (e.lift (Canonical.segment e d i t)) x).det) (n : ℕ) :
    let g := Canonical.waitMetric e d i
    let φ := Canonical.waitScalar e d i
    let W := Null.movePoints g φ (ret - adv) (wait_flatGaugeCorrectionVector e d i u)
    let Z (x : Space3) := boundaryLegendreDirection c g φ W (t,x)
    (∀ j k, SpatialLpJets 2 (n + 1) (fun r => (Z r).metric j k)) ∧
    (∀ j k, SpatialLpJets 2 n (fun r => (Z r).momentum j k)) ∧
    SpatialLpJets 2 (n + 1) (fun r => (Z r).phi) ∧
    SpatialLpJets 2 n (fun r => (Z r).pi) := by
  intro g φ W Z
  let y := Canonical.segment e d i t
  let z := Energy.data y
  let b : Auxiliary 2 := (0,u t)
  let p := Energy.potentials (B.lift y)
  let V := generator c z p (realizeAux b).2.1 (realizeAux b).2.2
  let U (r : Space3) := boundaryLegendreDirection c g φ (ret - adv) (t,r)
  have hBr := segment_branch e hd hi ht
  have hy : inBall B.radius y := ⟨hBr.ball.1,hBr.ball.2.trans_le hRadius⟩
  have hdet' : ∃ ε > 0, ∀ x, ε ≤ (spatialMetric c y (B.lift y) x).det := by
    simpa only [hLift] using hdet
  have hRate := orderedRateJetBounds_of_stationary B hy hBr.smooth n
    (waitGauge_multiplierOrbit_slice hu ht) hdet'
  obtain ⟨hVm,hVp,hVφ,hVπ⟩ := orderedHamiltonianRateJets c z p
    (realizeAux b).2.1 (realizeAux b).2.2 hRate
  obtain ⟨hUm,hUp,hUφ,hUπ,K,hK,h₀⟩ :=
    wait_causalDifferenceLegendre_compact e hd hi hr ha hrCarry haCarry ht
  have hMem {f : Function3} {m : ℕ} (hf : ContDiff ℝ ∞ f) (h : ∀ r ∉ K, f r = 0) :
      SpatialLpJets 2 m f := smoothCompact_spatialJets hf (HasCompactSupport.intro hK h)
  have hSplit (r : Space3) : Z r = addCanonicalDirection (U r) (V r) := by
    simpa only [hLift] using wait_restoredLegendreDirection_eq_add_generator e hd hi hr ha hu ht r
  refine ⟨fun j k => ?_,fun j k => ?_,?_,?_⟩
  · have he := funext fun r => congrArg (fun q : Direction => q.metric j k) (hSplit r)
    rw [he]
    exact (hMem (hUm j k) (fun r hrK => congrArg (fun q : Direction => q.metric j k) (h₀ r hrK))).add (hVm j k)
  · have he := funext fun r => congrArg (fun q : Direction => q.momentum j k) (hSplit r)
    rw [he]
    exact (hMem (hUp j k) (fun r hrK => congrArg (fun q : Direction => q.momentum j k) (h₀ r hrK))).add (hVp j k)
  · rw [funext fun r => congrArg Direction.phi (hSplit r)]
    exact (hMem hUφ (fun r hrK => congrArg Direction.phi (h₀ r hrK))).add hVφ
  · rw [funext fun r => congrArg Direction.pi (hSplit r)]
    exact (hMem hUπ (fun r hrK => congrArg Direction.pi (h₀ r hrK))).add hVπ

end QG.Scalar.Fields
