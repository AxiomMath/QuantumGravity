import QG.Scalar.Measurements.Stations.Rays.StationCapCompare
import QG.Scalar.Measurements.Stations.Rays.StationFlatCap

/-! Equal-trace canonical pairs on the curved cone and its scalar reference. -/

noncomputable section

open Metric Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped InnerProductSpace ContDiff Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields
open Barriers (modes)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

variable {u v : QuotientPoint → ℝ} {G W : Profile}

/-- The two fields have the same open affine trace and matching Cauchy values at the rim. -/
structure StationMatchedCap (C : StationRankCone D B θ u v H) (G : Profile) where
  curved : StationCapField C G
  flat : StationFlatCap (C.P.realize hχ C.hz).B G
  ordinary : ∀ j, j.type = .odd ∨ j.degree < 2 →
    curved.scalar j (0,b) = flat.field j (0,(C.P.realize hχ C.hz).B)
  coupled : ∀ m : StationPolarIndex, ∀ i, curved.polar m (0,b) i =
    flat.field (seedMasterHighPair m.1.property m.2 i) (0,(C.P.realize hχ C.hz).B)

/-- A smooth trace off the tip gives a matched pair, retaining no unused scalar or high pair. -/
theorem StationRankBox.matchTests (R : StationRankBox D B)
    (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    (G : Profile) (hG : ∀ j, ContDiff ℝ ∞ (G j) ∧ ∃ d > (0:ℝ), ∀ s < d, G j s = 0) :
    let E := C.P.realize hχ C.hz
    ∃ X : StationMatchedCap C G, (∀ j, X.flat.field j (0,E.B) = G j E.B) ∧
      (∀ j, G j = 0 → X.curved.scalar j = 0 ∧ X.flat.field j = 0) ∧
      ∀ m : StationPolarIndex, (∀ i, G (seedMasterHighPair m.1.property m.2 i) = 0) →
        X.curved.polar m = 0 := by
  intro E
  obtain ⟨Y,hOrd,hPair,hEmpty,hNone⟩ := R.fullTests hθ C G hG
  obtain ⟨T,hRim,hZero⟩ := StationFlatCap.tests C.cone.length G hG
  refine ⟨⟨Y,T,fun j hj => (hOrd j hj).trans (hRim j).symm,
    fun m i => (hPair m i).trans (hRim _).symm⟩,hRim,?_,hNone⟩
  exact fun j hj => ⟨hEmpty j hj,hZero j hj⟩

namespace StationMatchedCap

variable {C : StationRankCone D B θ u v H}

def diff (Y : StationMatchedCap C W) (T : StationMatchedCap C G) : StationMatchedCap C (W-G) where
  curved := Y.curved.diff T.curved
  flat := Y.flat.diff T.flat
  ordinary j hj := congrArg₂ (· - ·) (Y.ordinary j hj) (T.ordinary j hj)
  coupled m i := congrArg₂ (· - ·) (Y.coupled m i) (T.coupled m i)

/-- The full skew form is preserved through the rim. -/
theorem skew (Y : StationMatchedCap C W) (T : StationMatchedCap C G)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2) :
    Y.curved.form T.curved S P = Y.flat.form T.flat S P :=
  (Y.curved.skew T.curved S P ho).trans (StationFlatCap.skew C.cone.length Y.flat T.flat S P).symm

/-- Common energy bounds on this graph, valid also on differences of arbitrary matched pairs. -/
theorem energy (T : StationMatchedCap C G) {K : ℝ} (hK : 1 ≤ K) (h : C.CanonicalBound K)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2) :
    let I := T.curved.canonicalEnergy S P
    let J := T.flat.energy S P
    0 ≤ I ∧ 0 ≤ J ∧ I ≤ 9*K*J ∧ J ≤ K*I := by
  intro I J
  obtain ⟨hI,_,hIC,hCI⟩ := h T.curved S P ho
  obtain ⟨hJ,hJC,hCJ⟩ := T.flat.energyCompare C.cone.length S P
  exact ⟨hI,hJ,(hIC.trans (mul_le_mul_of_nonneg_left hCJ (zero_le_one.trans hK))).trans_eq
    (show K*(9*J) = 9*K*J by ring),hJC.trans hCI⟩

end StationMatchedCap
end QG.Scalar.Measurements.Stations
