import QG.Scalar.Measurements.Stations.Variation.StationMomentumADM
import QG.Scalar.Measurements.Stations.Variation.StationMomentumBackground
import QG.Scalar.Measurements.Stations.Variation.StationMomentumCancellation
import QG.Scalar.Measurements.Stations.Variation.StationMomentumCoefficients

/-! Original time-radius curl of the physical metric probe on the equator. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open Geometry.Dirichlet (StationaryEnergy)
open private singletonPsi singletonLapse from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- The shift variation drops out of the antisymmetric derivative.
The surviving mixed term uses the full momentum rate of the same label. -/
theorem stationMomentum_curl {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {b τ : ℝ} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (w : Label) (H : Harmonics) (m : ModeIndex) (hm : m.type = .odd)
    {r : ℝ} (hr : 0 < r) :
    let D := P.realize hχ hz
    let h := (faceWardVariation D w).1
    let ψ := singletonPsi e z
    let T := stationMomentumScale ψ * stationMomentumTemporal H m h
    let R := stationMomentumScale ψ * stationMomentumRadial H m h
    DifferentiableAt ℝ T (0,r) ∧ DifferentiableAt ℝ R (0,r) ∧
      fderiv ℝ T (0,r) (0,1) - fderiv ℝ R (0,r) (1,0) =
        -(2 * singletonLapse e z (0,r) * c.gamma * ψ (0,r)^2) *
          stationChangeMixed H m (stationMomentumRate E z w) r / (r * ψ (0,r)^4) := by
  intro D h ψ T R
  let k : Function3 := fun y => spatialBlock (D.g (0,y)) 0 0
  let N : Function3 := fun y => Real.sqrt (-D.g (0,y) 0 0)
  let U : Metric3 := fun x => Matrix.of fun i j => d4 (fun q => h q i.succ j.succ) 0 (0,x)
  obtain ⟨hBase,hRad⟩ := stationMomentum_background P hχ hz
  obtain ⟨V,hV,hShift,hVelocity⟩ := stationMomentum_adm D E hLift hRadius w k N hBase
  let C := 2 * singletonLapse e z (0,r) * c.gamma * ψ (0,r)^2
  let f (y : Space3) := ∑ l : Axis, V l y * partialD k l y
  have hτ := P.future_mem.1.trans P.future_mem.2
  have h₀ : (0:ℝ) ∈ Ioo (-τ) τ := ⟨neg_lt_zero.mpr hτ,hτ⟩
  have hp : ((0:ℝ),r) ∈ Ioo (-τ) τ ×ˢ univ := ⟨h₀, mem_univ _⟩
  obtain ⟨hψ,_,_,_,_,_,hPos,_⟩ := seedRaw_regularFields hχ hz P.regular
  have hψr : 0 < ψ (0,r) := (hPos (0,r) hp).1
  have hU (n : Angle) (i j : Axis) :
      let y := r • n.val
      U y i j = C * stationMomentumRate E z w y i j + (f y * kr i j +
        ψ (0,r)^4 * (partialD (V j) i y + partialD (V i) j y)) := by
    intro y
    obtain ⟨hk,hN⟩ := (hRad r hr).2 n
    have he : k y = (ψ (0,r)^2)^2 := hk.trans (by ring)
    have hv := hVelocity y _ (sq_pos_of_pos hψr) he i j
    rw [show N y = _ from hN,show k y = _ from hk] at hv
    exact hv
  have hCancel := stationMomentum_cancellation H m hm V hV
    (stationMomentumRate E z w) (stationMomentum_continuous E z w) U f hr (pow_pos hψr 4) hU
  have hT (s : ℝ) (hs : 0 < s) (n : Angle) (j : Axis) :
      h (0,s • n.val) 0 j.succ = ψ (0,s)^4 * V j (s • n.val) :=
    (hShift _ j).trans (congrArg (· * V j (s • n.val)) ((hRad s hs).2 n).1)
  obtain ⟨ht,hd,hCurl⟩ := stationMomentum_coefficients H m hm h isOpen_Ioo h₀
    (fun i j => (stationMomentum_ward D E hLift hRadius w i j).of_le (by simp)) ψ hr
    ((hψ.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)).differentiableAt (by simp))
    hψr (hRad r hr).1 V hT hCancel
  refine ⟨ht,hd,hCurl.trans ?_⟩
  change (stationChangeMixed H m U r - C * stationChangeMixed H m (stationMomentumRate E z w) r) /
      (r * ψ (0,r)^4) - stationChangeMixed H m U r / (r * ψ (0,r)^4) =
    -C * stationChangeMixed H m (stationMomentumRate E z w) r / (r * ψ (0,r)^4)
  ring

end QG.Scalar.Measurements.Stations
