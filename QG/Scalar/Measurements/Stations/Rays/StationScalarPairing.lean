import QG.Scalar.Measurements.Stations.Optics.StationLowConformal
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeChart
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphZero
import QG.Scalar.Measurements.Stations.Rays.StationCapAffine
import QG.Scalar.Measurements.Stations.Rays.StationScalarCurrent

/-! Pairing the scalar master waves of the signed displacement on a physical cone. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory

namespace QG.Scalar.Measurements.Stations

open private seedMaster_graphRegular from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphZero

set_option autoImplicit false

/-- The conformal potential for the odd master wave or the two low modes. -/
def stationScalarPotential {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {z : Label} {τ b : ℝ}
    (P : SeedDiamondRawInputs e z τ b) (Q : QuotientPoint → QuotientPoint)
    (u v : QuotientPoint → ℝ) (j : ModeIndex) : QuotientPoint → ℝ :=
  if j.type = .odd then stationWavePotential id u v j else stationLowPotential P Q j

/-- For the signed Green displacement, the initial scalar pairing is the
affine cap pairing against the physical read. The same wave works for every test. -/
theorem StationProbeChart.scalarPairing {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {z : Label} {τ b C : ℝ} {χ : Test} {θ : Param}
    {P : SeedDiamondRawInputs e z τ b} {Q : QuotientPoint → QuotientPoint}
    {u v : QuotientPoint → ℝ} {X : ℝ → ℝ}
    (h : StationProbeChart P b 0 Q u v) (hχ : Completion χ) (hz : Seed c χ θ z)
    (L : SeedMasterLowChart P)
    (hMap : ∀ p : QuotientPoint, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 ≤ p.2 → Q p ∈ L.U ×ˢ L.I)
    (hStrict : Canonical.Null.Strict (P.realize hχ hz) C true) :
    let D := P.realize hχ hz
    StationWaveCone 0 b D.B X u v →
    (∀ s ∈ Ioo 0 D.B, X s ∈ Ioo 0 b ∧ ∃ r ∈ Ioo 0 D.rim,
      D.affine r = s ∧ Q (b-X s,X s) = (0,r)) →
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics)
        (j : ModeIndex), j.type = .odd ∨ j.degree < 2 →
        let Z := stationScalarPotential P Q u v j
        ∃ Y : QuotientPoint → ℝ, StationWaveField b 0 0 Z Y (fun _ r => Y (b-r,r)) ∧
          (∀ s ∈ Ioo 0 D.B, Y (b-X s,X s) = V.read H j s) ∧
          ∀ (G : ℝ → ℝ) (T : QuotientPoint → ℝ),
            StationWaveField b 0 0 Z T (fun _ r => T (b-r,r)) → T (0,b) = 0 →
            (∀ s ∈ Ioo 0 D.B, T (b-X s,X s) = G s) →
            (∫ r in (0:ℝ)..b, T (0,r) * stationWaveTime Y 1 (0,r) -
              stationWaveTime T 1 (0,r) * Y (0,r)) =
              -2 * ∫ s in (0:ℝ)..D.B, G s * deriv (V.read H j) s := by
  intro D hCone hCap J R A hR hA V H j hj Z
  have hWave : ∃ Y : QuotientPoint → ℝ,
      StationWaveField b 0 0 Z Y (fun _ r => Y (b-r,r)) ∧
      ∀ s ∈ Ioo 0 D.B, Y (b-X s,X s) = V.read H j s := by
    by_cases ho : j.type = .odd
    · obtain ⟨Y, hY, hOdd⟩ := h.wave hχ hz hR hA V H j ho
      obtain ⟨_, _, hGraph⟩ := seedMaster_graphRegular P hχ hz hStrict (by simp)
      refine ⟨Y, by simpa only [Z, stationScalarPotential, ite_eq_left ho] using hY, ?_⟩
      intro s hs
      obtain ⟨hXs, r, hr, hAffine, hQ⟩ := hCap s hs
      have hTrace := (hGraph hR hA V H j).1 r (Ioo_subset_Ioc_self hr)
      calc
        Y (b-X s,X s) = V.wave true H j (0,r) := by
          simpa only [hQ, SeedMasterMove.wave, ite_eq_left ho] using
            hOdd (b-X s,X s) (sub_nonneg.mpr hXs.2.le) (by simp) hXs.1
        _ = V.read H j s := hAffine ▸ hTrace.symm
    · obtain ⟨hRead, Y, hY, hLow⟩ :=
        h.lowWave hχ hz L hMap hStrict hR hA V H j (hj.resolve_left ho)
      refine ⟨Y, by simpa only [Z, stationScalarPotential, ite_eq_right ho] using hY, ?_⟩
      intro s hs
      obtain ⟨hXs, r, hr, hAffine, hQ⟩ := hCap s hs
      have hGerm := (hLow (b-X s,X s) (sub_nonneg.mpr hXs.2.le) (by simp) hXs.1).1
      calc
        Y (b-X s,X s) = V.wave true H j (0,r) := by
          simpa only [Function.comp_apply, hQ] using hGerm.eq_of_nhds
        _ = V.read H j s := hAffine ▸ (hRead r (Ioo_subset_Ioc_self hr)).symm
  obtain ⟨Y, hY, hRead⟩ := hWave
  refine ⟨Y, hY, hRead, ?_⟩
  intro G T hT hRim hG
  exact stationScalarCurrent hCone P.radius_pos hT hY hRim hG hRead

end QG.Scalar.Measurements.Stations
