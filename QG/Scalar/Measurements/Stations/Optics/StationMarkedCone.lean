import QG.Scalar.Measurements.Stations.Ward.StationMarkedWard
import QG.Scalar.Measurements.Stations.Optics.StationOpticalArc
import QG.Scalar.Measurements.Stations.Optics.StationOpticalCoordinate
import QG.Scalar.Measurements.Stations.Optics.StationOpticalCurve
import QG.Scalar.Measurements.Stations.Optics.StationOpticalTerms
import QG.Scalar.Measurements.Stations.Waves.StationWaveBase

/-! The physical cone and its affine Ward test for any member of a registered box. -/

noncomputable section

open Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null QG.Scalar.Laboratory QG.Scalar.Fields
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private stationFluxAffine_image from QG.Scalar.Measurements.NullFaces.Flux.StationFluxAffine

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- Both optical faces can be tested separately at the given density.
The same label, mode normalization and positive rank are available
on the chart covering the entire cone. -/
theorem SeedBox.markedCone {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ ε : ℝ} {p : Param}
    (B : SeedBox e hχ b τ p) {θ : Param} (hθ : θ ∈ closedBall p B.r) (hb : 2*b < ε)
    {F : QuotientPoint → QuotientPoint}
    (A : StationOpticalSlice τ ε (singletonPsi e (B.z θ)) (singletonLapse e (B.z θ))
      (seedUpper_speed (singletonPsi e (B.z θ)) (singletonLapse e (B.z θ))
        (singletonShift e (B.z θ))) F)
    {u v : QuotientPoint → ℝ} (hu : ContDiffOn ℝ ∞ u (stationOpticalSquare ε))
    (hv : ContDiffOn ℝ ∞ v (stationOpticalSquare ε))
    (hEq : stationOpticalEquation e (B.z θ) ε F u v)
    {T : Amp → FaceAffineL2 (B.D θ).B} (hT : FlightWardOn (B.D θ) hχ θ τ T) :
    let D := B.D θ
    let Q := fun q : QuotientPoint =>
      (A.K (q.1+q.2)-A.K b,stationOpticalRadius e (B.z θ) F q)
    ∃ (P : SeedDiamondRawInputs e (B.z θ) τ b) (hz : Seed c χ θ (B.z θ)) (X : ℝ → ℝ),
      let E := P.realize hχ hz
      P.q = A.raw b ∧ StationProbeChart P b 0 Q u v ∧ Q (0,b) = (0,P.rim) ∧
      Strict E B.C true ∧ EqOn D.affine E.affine (Icc 0 D.rim) ∧
      StationWaveCone 0 b E.B X u v ∧
      (∀ s ∈ Ioo 0 E.B, X s ∈ Ioo 0 b ∧ ∃ r ∈ Ioo 0 E.rim,
        E.affine r = s ∧ Q (b-X s,X s) = (0,r)) ∧
      D.B = E.B ∧ ∃ U : Amp → FaceAffineL2 E.B, HEq T U ∧
        FlightWardRead P hχ hz U ∧ ∀ (I : Band) (M : ℝ),
          FlightConeEnergy c I M E.regular.2.2.2.2.2.2.1 U ↔
            FlightConeEnergy c I M D.regular.2.2.2.2.2.2.1 T := by
  intro D Q
  have hmem := B.covers hθ
  obtain ⟨P₀,hz,_⟩ := B.raw θ hmem
  obtain ⟨S,_⟩ := B.spherical θ
  have hSmall : b < ε := by linarith only [P₀.radius_pos,hb]
  obtain ⟨P,hq,h⟩ := A.probe hχ hz P₀.regular S (B.slab θ) P₀.radius_pos
    (le_refl (0:ℝ)) (by simpa only [sub_zero] using hSmall) hEq
  let E := P.realize hχ hz
  obtain ⟨clock,strict,ward⟩ := A.marked hχ hz D (B.strict.2 θ hθ) hb
    (B.stationOpticalArc hmem) P hq hT
  obtain ⟨X,hMono,hSmooth,hTip,hRim,hCut,_⟩ := A.affine hχ hz P hSmall
  refine ⟨P,hz,X,hq,h,?_,strict,clock,?_,?_,ward⟩
  · have hx := A.equator b ⟨(neg_lt_zero.mpr A.width).trans P.radius_pos,hSmall⟩
    simp only [Q,zero_add,sub_self,stationOpticalRadius,hx,P.areal_rim]
  · refine ⟨E.regular.2.2.2.2.2.2.1,hMono,hSmooth,hTip,by rwa [sub_zero],?_⟩
    refine ⟨stationOpticalSquare ε,isOpen_Ioo.prod isOpen_Ioo,?_,hu,hv⟩
    intro q ht hd hr
    exact ⟨⟨(neg_lt_zero.mpr A.width).trans_le ht,by linarith⟩,
      ⟨(neg_lt_zero.mpr A.width).trans_le hr,by linarith⟩⟩
  intro s hs
  rw [← stationFluxAffine_image E] at hs
  obtain ⟨r,hr,rfl⟩ := hs
  obtain ⟨hx,hR⟩ := hCut r hr
  refine ⟨hx,r,hr,rfl,Prod.ext ?_ hR⟩
  simp only [Q,sub_add_cancel,sub_self]

end QG.Scalar.Measurements.Stations
