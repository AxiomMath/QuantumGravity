import QG.Scalar.Measurements.Stations.Ward.StationWardPairing
import QG.Scalar.Measurements.Stations.Rays.StationScalarPairing

/-! The cap field of a signed Green displacement retains its physical master waves. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Topology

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

open private seedMaster_graphRegular from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphZero

/-- The signed displacement has a cap field agreeing with every master wave at positive radius. -/
theorem StationRankCone.wardField {u v : QuotientPoint → ℝ}
    (C : StationRankCone D B θ u v H) :
    let E := C.P.realize hχ C.hz
    ∀ {J R A : Source}, Green c E.g E.field E.slab J R true →
      Green c E.g E.field E.slab J A false →
      ∀ (V : SeedMasterMove C.P hχ C.hz (A-R)),
      ∃ Y : StationCapField C (V.read modes), ∀ q : QuotientPoint,
        0 ≤ q.1 → q.1+q.2 ≤ b → 0 < q.2 →
          (∀ j : ModeIndex, j.type = .odd ∨ j.degree < 2 →
            Y.scalar j q = V.wave true modes j (D.bondi θ b q)) ∧
          ∀ (m : StationPolarIndex) i, Y.polar m q i =
            V.wave true modes (seedMasterHighPair m.1.property m.2 i) (D.bondi θ b q) := by
  classical
  intro E J R A hR hA V
  have ordinary (j : ModeIndex) (hj : j.type = .odd ∨ j.degree < 2) :
      ∃ Y : QuotientPoint → ℝ,
        StationWaveField b 0 0 (stationScalarPotential C.P (D.bondi θ b) u v j)
          Y (fun _ r => Y (b-r,r)) ∧
        (∀ s ∈ Ioo 0 E.B, Y (b-C.X s,C.X s) = V.read modes j s) ∧
        ∀ q : QuotientPoint, 0 ≤ q.1 → q.1+q.2 ≤ b → 0 < q.2 →
          Y q = V.wave true modes j (D.bondi θ b q) := by
    by_cases ho : j.type = .odd
    · obtain ⟨Y, hY, hOdd⟩ := C.chart.wave hχ C.hz hR hA V modes j ho
      obtain ⟨_, _, hGraph⟩ := seedMaster_graphRegular C.P hχ C.hz C.strict (by simp)
      have hPull (q : QuotientPoint) (ht : 0 ≤ q.1) (hd : q.1+q.2 ≤ b) (hr : 0 < q.2) :
          Y q = V.wave true modes j (D.bondi θ b q) := by
        simpa only [SeedMasterMove.wave, ite_eq_left ho] using hOdd q ht hd hr
      refine ⟨Y, by simpa only [stationScalarPotential, ite_eq_left ho] using hY, ?_, hPull⟩
      intro s hs
      obtain ⟨hX, r, hr, hAffine, hQ⟩ := C.cap s hs
      rw [hPull (b-C.X s,C.X s) (sub_nonneg.mpr hX.2.le) (by simp) hX.1, hQ]
      exact hAffine ▸ ((hGraph hR hA V modes j).1 r (Ioo_subset_Ioc_self hr)).symm
    · obtain ⟨hRead, Y, hY, hLow⟩ :=
        C.chart.lowWave hχ C.hz C.L C.inside C.strict hR hA V modes j (hj.resolve_left ho)
      have hPull (q : QuotientPoint) (ht : 0 ≤ q.1) (hd : q.1+q.2 ≤ b) (hr : 0 < q.2) :
          Y q = V.wave true modes j (D.bondi θ b q) :=
        (hLow q ht hd hr).1.eq_of_nhds
      refine ⟨Y, by simpa only [stationScalarPotential, ite_eq_right ho] using hY, ?_, hPull⟩
      intro s hs
      obtain ⟨hX, r, hr, hAffine, hQ⟩ := C.cap s hs
      rw [hPull (b-C.X s,C.X s) (sub_nonneg.mpr hX.2.le) (by simp) hX.1, hQ]
      exact hAffine ▸ (hRead r (Ioo_subset_Ioc_self hr)).symm
  have coupled (m : StationPolarIndex) :
      ∃ Y : QuotientPoint → Duo,
        StationPolarField b (stationPolarConnection C.P (D.bondi θ b) m.eigen)
          (stationPolarPotential C.P (D.bondi θ b) m.eigen) Y ∧
        (∀ i, ∀ s ∈ Ioo 0 E.B,
          Y (b-C.X s,C.X s) i = V.read modes (seedMasterHighPair m.1.property m.2 i) s) ∧
        ∀ (q : QuotientPoint) i, 0 ≤ q.1 → q.1+q.2 ≤ b → 0 < q.2 →
          Y q i = V.wave true modes (seedMasterHighPair m.1.property m.2 i) (D.bondi θ b q) := by
    obtain ⟨hRead, Y, hAxis, hWave⟩ :=
      C.chart.polarWave hχ C.hz hR hA V true modes m.1.property m.2
    have hY : StationPolarField b (stationPolarConnection C.P (D.bondi θ b) m.eigen)
        (stationPolarPotential C.P (D.bondi θ b) m.eigen) Y := by
      refine ⟨hAxis, ?_⟩
      intro q ht hd hr
      obtain ⟨_, hReg, hEq, _⟩ := hWave q ht hd hr
      exact ⟨hReg, hEq⟩
    have hPull (q : QuotientPoint) (i : Fin 2) (ht : 0 ≤ q.1) (hd : q.1+q.2 ≤ b) (hr : 0 < q.2) :
        Y q i = V.wave true modes (seedMasterHighPair m.1.property m.2 i) (D.bondi θ b q) :=
      congrFun (hWave q ht hd hr).1.eq_of_nhds i
    refine ⟨Y, hY, ?_, hPull⟩
    intro i s hs
    obtain ⟨hX, r, hr, hAffine, hQ⟩ := C.cap s hs
    rw [hPull (b-C.X s,C.X s) i (sub_nonneg.mpr hX.2.le) (by simp) hX.1, hQ]
    exact hAffine ▸ (hRead i r (Ioo_subset_Ioc_self hr)).symm
  choose! Y hOrdinary hScalarTrace hScalarWave using ordinary
  choose Z hCoupled hPolarTrace hPolarWave using coupled
  let X : StationCapField C (V.read modes) :=
    ⟨Y, Z, fun j hj => ⟨hOrdinary j hj, hScalarTrace j hj⟩, fun m => ⟨hCoupled m, hPolarTrace m⟩⟩
  exact ⟨X, fun q ht hd hr =>
    ⟨fun j hj => hScalarWave j hj q ht hd hr, fun m i => hPolarWave m q i ht hd hr⟩⟩

end QG.Scalar.Measurements.Stations
