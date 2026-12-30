import QG.Scalar.Geometry.Dirichlet.Plancherel

/-! Multiplication by a bounded real coefficient in the spatial energy. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Geometry

open QG.ScalarModel

/-- Real multiplication by a bounded coefficient on physical Lebesgue L². -/
def radialSpatialWeight {w : Space3 → ℝ} (hw : AEStronglyMeasurable w volume) {C : ℝ}
    (hC : ∀ᵐ x ∂volume, ‖w x‖ ≤ C) : PhysicalL2 →L[ℝ] PhysicalL2 :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL volume ∞ 2 2 ((memLp_top_of_bound hw C hC).toLp w)

theorem radialSpatialWeight_apply {w : Space3 → ℝ} (hw : AEStronglyMeasurable w volume) {C : ℝ}
    (hC : ∀ᵐ x ∂volume, ‖w x‖ ≤ C) (v : PhysicalL2) :
    ⇑(radialSpatialWeight hw hC v) =ᵐ[volume] fun x => w x * v x := by
  let h := memLp_top_of_bound hw C hC
  exact ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (h.toLp w) v).trans
    (h.coeFn_toLp.mono fun x hx => by change h.toLp w x * v x = _; rw [hx])

theorem radialSpatialWeight_norm {w : Space3 → ℝ} (hw : AEStronglyMeasurable w volume) {C : ℝ}
    (hC : ∀ᵐ x ∂volume, ‖w x‖ ≤ C) (v : PhysicalL2) :
    ‖radialSpatialWeight hw hC v‖ ≤ C * ‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul (g := v)
  filter_upwards [radialSpatialWeight_apply hw hC v,hC] with x hx hb
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

theorem radialSpatialWeight_inner {w : Space3 → ℝ} (hw : AEStronglyMeasurable w volume) {C : ℝ}
    (hC : ∀ᵐ x ∂volume, ‖w x‖ ≤ C) (u v : PhysicalL2) :
    ⟪radialSpatialWeight hw hC u,v⟫_ℝ = ⟪u,radialSpatialWeight hw hC v⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [radialSpatialWeight_apply hw hC u,radialSpatialWeight_apply hw hC v] with x hu hv
  simp only [Real.inner_apply,hu,hv]
  ring

theorem radialSpatialWeight_square {r w : Space3 → ℝ}
    (hr : AEStronglyMeasurable r volume) (hw : AEStronglyMeasurable w volume) {D C : ℝ}
    (hD : ∀ᵐ x ∂volume, ‖r x‖ ≤ D) (hC : ∀ᵐ x ∂volume, ‖w x‖ ≤ C)
    (he : ∀ᵐ x ∂volume, r x ^ 2 = w x) (u : PhysicalL2) :
    radialSpatialWeight hr hD (radialSpatialWeight hr hD u) = radialSpatialWeight hw hC u := by
  apply Lp.ext
  filter_upwards [radialSpatialWeight_apply hr hD (radialSpatialWeight hr hD u),
    radialSpatialWeight_apply hr hD u,radialSpatialWeight_apply hw hC u,he] with x hrr hr' hw' he'
  rw [hrr,hr',hw',← he']
  ring

end QG.Scalar.Geometry
