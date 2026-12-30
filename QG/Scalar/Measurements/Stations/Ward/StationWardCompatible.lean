import QG.Scalar.Measurements.Stations.Ward.StationWardMoveTests
import QG.Scalar.Measurements.Stations.Ward.StationMarkedWard
import QG.Scalar.Measurements.Stations.Optics.StationLaunchZeroMode

/-! The unrestricted Green master reading at an annular displacement
has the prescribed affine density for every choice of the Bondi move. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

open scoped InnerProductSpace
open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)
open Barriers (modes)

open private launchZero_variation_congr from QG.Scalar.Measurements.Stations.Optics.StationLaunchZeroMode
open private stationMarked_integral from QG.Scalar.Measurements.Stations.Ward.StationMarkedWard

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}
  {u v : QuotientPoint → ℝ} {C : StationRankCone D B θ u v H}

/-- Compare on the punctured face. The two original Green pairs
can differ since the Ward variation depends only on the amplitude. -/
theorem StationRankCone.MasterRead.compatible {f : Amp} (hf : Annular f)
    {Z : ModeIndex → QuotientPoint → ℝ} (read : C.MasterRead f Z) :
    ∃ (W : Profile) (Y : StationCapField C W), (∀ S P, C.CutRead f (Y.cut S P)) ∧
      ∀ q : QuotientPoint, 0 ≤ q.1 → q.1+q.2 ≤ b → 0 < q.2 →
        (∀ j : ModeIndex, j.type = .odd ∨ j.degree < 2 → Y.scalar j q = Z j q) ∧
        ∀ (m : StationPolarIndex) i, Y.polar m q i =
          Z (seedMasterHighPair m.1.property m.2 i) q := by
  obtain ⟨w,hw,J,R,A,hR,hA,hV,V,rfl⟩ := read
  obtain ⟨Y,matchY⟩ := C.wardField hR hA V
  obtain ⟨w₀,hw₀,_,R₀,A₀,_,_,hV₀,V₀,hRead⟩ := C.ward f hf
  let E := C.P.realize hχ C.hz
  have eq : A₀-R₀ = A-R :=
    hV₀.trans ((launchZero_variation_congr E (hw₀.trans hw.symm)).trans hV.symm)
  have agree (s : Source) (hs : s = A-R) (W : SeedMasterMove C.P hχ C.hz s) :
      ∀ j, EqOn (W.read modes j) (V.read modes j) (Ioo 0 E.B) := by
    subst s
    obtain ⟨_,_,_,same⟩ := stationMarkedRead C.P C.P hχ C.hz (fun _ _ => EventuallyEq.rfl) C.strict
    exact same hR hA W V modes
  refine ⟨_,Y,fun S P => ⟨w,hw,J,R,A,hR,hA,hV,V,Y,rfl,?_⟩,matchY⟩
  exact stationMarked_integral C.cone.length C.cone.length rfl C.U C.U HEq.rfl f
    (V₀.read modes) (V.read modes) (agree _ eq V₀) hRead

end QG.Scalar.Measurements.Stations
