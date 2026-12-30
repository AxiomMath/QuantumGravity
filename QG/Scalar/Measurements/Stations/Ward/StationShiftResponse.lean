import QG.Scalar.Measurements.NullFaces.Curvature.StationEvenShift
import QG.Scalar.Measurements.NullFaces.Curvature.StationShiftBondi
import QG.Scalar.Measurements.NullFaces.Curvature.StationShiftGauge
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeLeaf
import QG.Scalar.Measurements.Stations.Ward.StationWardLabel

/-! Translation of the actual Ward displacement between two concentric cones. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory QG.Canonical.Null
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

/-- Two independent choices of signed Green data for the same annular
probe agree in all master waves. The time shift also transports the
connection in the canonical momentum. -/
theorem stationShiftResponse {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z w : Label} {τ d b : ℝ} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ d) (E : SeedDiamondRawInputs e w τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (hw : Seed c χ θ w)
    (same : z = w) (L : SeedMasterLowChart P)
    {Q U : QuotientPoint → QuotientPoint} {s : ℝ} (p : QuotientPoint)
    (hQ : ∀ q, U q = ((Q q).1+s,(Q q).2))
    (hq : P.q =ᶠ[𝓝 (Q p)] fun a => E.q (a.1+s,a.2))
    (hP : Q p ∈ L.positive) (hE : U p ∈ (E.realize hχ hw).patch) :
    let D := P.realize hχ hz
    let F := E.realize hχ hw
    ∀ {J R A J' R' A' : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      Green c F.g F.field F.slab J' R' true → Green c F.g F.field F.slab J' A' false →
      ∀ {f g : Label}, amplitude c.hbar f = amplitude c.hbar g →
      A-R = faceWardVariation D f → A'-R' = faceWardVariation F g →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (W : SeedMasterMove E hχ hw (A'-R')),
        (∀ H j, V.wave true H j (Q p) = W.wave true H j (U p)) ∧
        ∀ l, stationPolarConnection P Q l p = stationPolarConnection E U l p := by
  subst w
  intro D F J R A J' R' A' hR hA hR' hA' f g hfg hV hW V W
  have hLabel := stationWardLabel c.quantum hfg
  subst g
  have hSource : A-R = A'-R' := hV.trans hW.symm
  have ha := L.patch hχ hz hP
  rw [hQ p] at hE
  obtain ⟨hk,hv,hφ⟩ := stationShiftFields D F ha hE hq
  refine ⟨?_,stationShiftConnection P E hQ hk hv hφ⟩
  intro H j
  rw [hQ p]
  by_cases hj : j.type = .odd
  · have heq := stationShiftCurl D F ha hE hq H j (A-R).1
    rw [hSource] at heq
    simp only [SeedMasterMove.wave,hj,ite_true]
    refine ((P.stationProbeLeaf hχ hz hR hA V H j hj) ha).symm.trans ?_
    rw [hSource]
    exact heq.trans ((E.stationProbeLeaf hχ hw hR' hA' W H j hj) hE)
  obtain ⟨regular,smooth,bondi⟩ := stationShiftBondi P E hχ hz hE hq hR' hA' W
  have sameMove : movePoints D.g D.field (A'-R') W.ξ = movePoints D.g D.field (A-R) W.ξ :=
    congrArg (fun h => movePoints D.g D.field h W.ξ) hSource.symm
  rw [sameMove] at regular bondi
  rw [stationShiftGauge P hχ hz L hP hR hA V W.ξ regular smooth bondi H j hj,
    seedMasterBondiWave_move W true H,hSource]
  exact stationEvenShift P E hχ hz hq hk hv hφ H _ j hj

end QG.Scalar.Measurements.Stations
