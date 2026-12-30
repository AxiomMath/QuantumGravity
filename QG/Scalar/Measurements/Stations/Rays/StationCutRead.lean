import QG.Scalar.Measurements.Stations.Rays.StationCutFlatReading
import QG.Scalar.Measurements.Stations.Rays.StationCutWardReading
import QG.Scalar.Measurements.Stations.Rays.StationJoinedTestCut
import QG.Scalar.Measurements.Stations.Rays.StationJoinedForm
import QG.Scalar.Measurements.Stations.Ward.StationWardField

/-! The two physical readings on matched Cauchy cuts with zero exterior. -/

noncomputable section

open Metric Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped InnerProductSpace ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields
open Barriers (modes)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

variable {u v : QuotientPoint → ℝ} {S : Finset ModeIndex} {P : Finset StationPolarIndex}

/-- Flat Cauchy data before any cap test. The physical angular trace includes
the factor √ℏ from the dimensionless master convention. -/
def StationFlatCutRead (c : Constants) (I : Band) {d : ℝ}
    (f : Amp) (x : StationCutList d S P) : Prop :=
  ∃ U, Canonical.FlatCone.RaysAt c I f U ∧ ∃ W : Profile, ∃ Y : StationFlatCap d W,
    x = Y.cut S P ∧ ∀ j, ∀ r ∈ Ioo (0:ℝ) d,
      Real.sqrt c.hbar * deriv (W j) r = deriv (Canonical.FlatCone.profile c modes f U j) r

/-- Curved Cauchy data of the given Ward displacement. The integral identity
selects the prescribed density on the whole interval, independently of S and P. -/
def StationRankCone.CutRead (C : StationRankCone D B θ u v H)
    (f : Amp) (x : StationCutList b S P) : Prop :=
  let E := C.P.realize hχ C.hz
  let hd := C.cone.length
  ∃ w : Label, amplitude c.hbar w = f ∧
    ∃ J R A, Green c E.g E.field E.slab J R true ∧ Green c E.g E.field E.slab J A false ∧
      A-R = faceWardVariation E w ∧ ∃ V : SeedMasterMove C.P hχ C.hz (A-R),
      ∃ Y : StationCapField C (V.read modes), x = Y.cut S P ∧
      ∀ (G : Profile) (s : Finset ModeIndex) (hG : smoothList G (Ioo 0 E.B)),
        Function.support G ⊆ ↑s →
        (∑ j ∈ s, ∫ t in (0:ℝ)..E.B, G j t * deriv (V.read modes j) t) =
          ⟪facePosition hd (faceEnergyDomain_smooth (positive := true) hd hG),C.U f⟫_ℝ

/-- Choose all the Ward cuts with one physical response per annular probe. -/
theorem StationRankCone.cutReads (C : StationRankCone D B θ u v H) (f : Amp)
    (hf : Annular f) :
    ∃ W : Profile, ∃ Y : StationCapField C W,
      ∀ S P, C.CutRead f (Y.cut S P) := by
  obtain ⟨w,hw,J,R,A,hR,hA,hV,V,hWard⟩ := C.ward f hf
  obtain ⟨X,_⟩ := C.wardField hR hA V
  exact ⟨_,X,fun _ _ => ⟨w,hw,J,R,A,hR,hA,hV,V,X,rfl,hWard⟩⟩

theorem StationRankBox.cutPairings (R : StationRankBox D B)
    (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    (I : Band) :
    let E := C.P.realize hχ C.hz
    ∀ (G : Profile) (s : Finset ModeIndex) (hG : smoothList G (Ioo 0 E.B)),
      Function.support G ⊆ ↑s →
      ∃ (S : Finset ModeIndex) (P : Finset StationPolarIndex),
        (∀ j ∈ S, j.type = .odd ∨ j.degree < 2) ∧
        ∃ T : StationMatchedCap C G, ∃ z : StationCutJoined C.cone.length false S P,
          z.val.1.val = T.flat.cut S P ∧ z.val.2 = 0 ∧
          ∀ w : StationCutJoined C.P.radius_pos true S P, w.val.1.val = T.curved.cut S P →
          w.val.2 = 0 → ∀ f, Annular f →
          (∀ X : StationCutJoined C.cone.length false S P, StationFlatCutRead c I f X.val.1.val →
            stationJoinedForm X z = -2 * (pairAmp f (stationFlatSum c I s G)).im) ∧
          (∀ Y : StationCutJoined C.P.radius_pos true S P, C.CutRead f Y.val.1.val → stationJoinedForm Y w =
            -2 * ⟪facePosition C.cone.length
              (faceEnergyDomain_smooth (positive := true) C.cone.length hG),C.U f⟫_ℝ) := by
  intro E G s hG hs
  obtain ⟨S,P,ho,_,_,hSplit⟩ := stationModePairs s
  obtain ⟨T,_,_,_,z,hz,hOut⟩ := R.testCut hθ C G hG S P
  refine ⟨S,P,ho,T,z,hz,hOut,?_⟩
  intro w hw hExt f hf
  constructor
  · intro X hX
    obtain ⟨U,hU,W,Y,hCut,hRead⟩ := hX
    rw [stationJoinedInside X z hOut,hz,hCut]
    exact Y.cut_reading C.cone.length hf hU hRead T.flat s hG hs S P hSplit
  · intro Y hY
    obtain ⟨_,_,_,_,_,_,_,_,V,Z,hCut,hRead⟩ := hY
    rw [stationJoinedInside Y w hExt,hw,hCut,← hRead G s hG hs]
    exact R.cut_reading hθ C Z T.curved s hG hs S P ho hSplit

end QG.Scalar.Measurements.Stations
