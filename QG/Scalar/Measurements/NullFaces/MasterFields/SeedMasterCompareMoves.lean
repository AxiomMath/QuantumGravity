import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBondiSub
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterGaugeZero

/-! Compare the normalized master germs of two different signed Green moves. -/

noncomputable section

open Filter MeasureTheory Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.Null (Bondi Diamond)
open private bondi_sub regularSphere_move move_difference_germ seedMasterRegularSphere.sub
  seedMasterBondiWave_sub from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBondiSub

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b C : ℝ} {χ : Test} {θ : Param} {positive : Bool}
  {P : SeedDiamondRawInputs e z τ b} {hχ : Completion χ} {hz : Seed c χ θ z}
  {D : Diamond e b z} {a : QuotientPoint} {v w : Source}

/-- If the original signed fields differ by a local Bondi variation, then
the normalized master fields of the two moves differ by precisely its read.
The two displacements need not be chosen compatibly. -/
theorem seedMaster_compareMoves (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (positive : Bool) (H : Harmonics) :
    let d := P.realize hχ hz
    a ∈ d.patch → (positive = false → P.fields.φ =ᶠ[𝓝 a] 0) →
    (positive = true → ∃ L : SeedMasterLowChart P, a ∈ L.positive) →
    ∀ {J R A K R' A' : Source}, Green c d.g d.field d.slab J R true →
      Green c d.g d.field d.slab J A false →
      Green c d.g d.field d.slab K R' true → Green c d.g d.field d.slab K A' false →
    ∀ (V : SeedMasterMove P hχ hz (A-R)) (W : SeedMasterMove P hχ hz (A'-R')),
      Bondi d v.1 → seedMasterRegularSphere d v a →
      (∀ n : Angle, let p := radialMap d.q a n.val
        (A-R).1 =ᶠ[𝓝 p] (v+(A'-R')).1 ∧ (A-R).2 =ᶠ[𝓝 p] (v+(A'-R')).2) →
      ∀ j, V.wave positive H j =ᶠ[𝓝 a]
        seedMasterBondiWave P hχ hz positive H v j + W.wave positive H j := by
  intro d ha hF hC J R A K R' A' hR hA hR' hA' V W hb hv he j
  let B := movePoints d.g d.field (A-R) V.ξ
  let C := movePoints d.g d.field (A'-R') W.ξ
  let F := B - v - C
  let X := V.ξ - W.ξ
  have hV : seedMasterRegularSphere d B a := regularSphere_move hR hA V ha
  have hW : seedMasterRegularSphere d C a := regularSphere_move hR' hA' W ha
  have hX (n : Angle) (m : ℕ) := V.gauge.1 a ha n.val (mem_sphere_zero_iff_norm.mp n.property) m
  have hY (n : Angle) (m : ℕ) := W.gauge.1 a ha n.val (mem_sphere_zero_iff_norm.mp n.property) m
  have hZero := seedMasterBondiWave_zero_of_lie P hχ hz positive H (v := F) (ξ := X) ha
    hF hC (bondi_sub (bondi_sub V.bondi hb) W.bondi) (fun n => (hX n 2).sub (hY n 2))
    (fun n => move_difference_germ d (v := A-R) (w := A'-R') (h := v)
      (hX n 2) (hY n 2) (he n).1 (he n).2) j
  have h₁ := seedMasterBondiWave_sub P hχ hz positive H j ha hV hv
  have h₂ := seedMasterBondiWave_sub P hχ hz positive H j ha (seedMasterRegularSphere.sub hV hv) hW
  rw [seedMasterBondiWave_move,seedMasterBondiWave_move]
  filter_upwards [hZero,h₁,h₂] with p hp hq hr
  change seedMasterBondiWave P hχ hz positive H (B-v-C) j p = 0 at hp
  simp only [Pi.sub_apply] at hq hr
  rw [hr,hq] at hp
  rw [Pi.add_apply,add_comm]
  exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp hp)

end QG.Scalar.Measurements.Stations
