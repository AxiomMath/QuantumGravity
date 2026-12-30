import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphLow
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphHigh
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphAll

/-! Spacelike energy of the signed physical master fields in marked units. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open scoped BigOperators Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b B : ℝ} {χ : Test} {θ : Param} {positive : Bool}

/-- One background choice works for every shallower positive slope, every
signed Green pair, and every harmonic system. In particular the coupled
polar and scalar energies are summed with their actual multiplicities. -/
theorem seedMaster_graphPhysical (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D B positive → (positive = false → z = 0 ∧ θ.1 = 0) →
    ∃ (U I : Set ℝ) (G : SeedMasterGraph P U I),
      ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
        Green c D.g D.field D.slab J A false →
        ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics),
          energyDomain positive D.B (V.read H) → ∀ s ∈ Ioc 0 G.s,
          let K := 32*G.M^2
          let a := seedMasterAngular positive
          let Y := V.wave positive H
          let Z (j : ModeIndex) := seedMasterGraphMode s P.rim (a j) (Y j)
          (∀ j, IntervalIntegrable (seedMasterGraphDensity s P.rim (a j) (Y j)) volume 0 P.rim) ∧
            (∀ j, 0 ≤ Z j) ∧ Summable Z ∧
            seedMasterGraphLower K s P.rim * (energyForm positive D.B (V.read H)).toReal ≤ ∑' j, Z j ∧
            (∑' j, Z j) ≤ seedMasterGraphUpper K s P.rim D.B *
              (energyForm positive D.B (V.read H)).toReal := by
  intro D hS hv
  obtain ⟨U,I,G,hLow⟩ := P.seedMaster_lowGraph hχ hz hS hv
  refine ⟨U,I,G,?_⟩
  intro J R A hR hA V H hF s hs
  let G' := G.restrict hs
  apply seedMaster_graphAll hF s P.rim (V.wave positive H)
    (seedMasterGraphLower_pos (R := P.rim) G.one_le hs.1)
    (seedMasterGraphUpper_pos (R := P.rim) (B := D.B) G.one_le hs.1)
  · rintro j (hj|hj)
    · exact seedMaster_graphOdd P hχ hz G' hR hA V positive H hF j hj
    obtain ⟨hRead,hY,hVertex,hRes⟩ := hLow hR hA V H j hj
    exact seedMaster_graphSingle P hχ hz G' j (V.wave positive H j) hF hRead hY hVertex
      (fun p hp => hRes p (seedMasterGraphTriangle_mono hs.2 hp))
  · exact fun hl m => seedMaster_graphHigh P hχ hz G' hR hA V positive H hF hl m

end QG.Scalar.Measurements.Stations
