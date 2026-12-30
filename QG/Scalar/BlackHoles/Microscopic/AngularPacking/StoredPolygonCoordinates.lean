import QG.Canonical.BlackHoles.EmissionProfile
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonFrame

/-! The physical partner's ordered Cartesian polygon and its normalized
centred shape. These formulas apply to either stored particle count. -/

noncomputable section

open MeasureTheory Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.BindingRanges QG.Canonical.BodyPlacement
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.StoredPolygonCoordinates

open QG.Canonical.PolygonView (rotate)
open private asRotation from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonFrame

variable {n : ℕ} {c : Constants}

theorem length_pos (c : Constants) : 0 < c.length :=
  Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)

def spun (G : Mat3) (y : Shell n) : Shell n := fun j => rotate G (y j)

private theorem spun_apply (G : Mat3) (y : Shell n) (j : Fin n) :
    spun G y j = G.toEuclideanLin (y j) := rfl

theorem spun_norm {G : Mat3} (hG : spinFrame G) (y : Shell n) (j : Fin n) :
    ‖spun G y j‖ = ‖y j‖ := (asRotation G hG).val.norm_map (y j)

theorem polygon_eq (c : Constants) (P : Space3) (ρ : ℝ) (G : Mat3) (y : Shell n) :
    partnerPolygon c P ρ G y =
      fun j => ((n : ℝ) * c.length)⁻¹ • P + (ρ / c.length) • spun G y j := by
  funext j
  ext i
  change (P i / (n : ℝ) + ρ * G.mulVec (y j) i) / c.length =
    (((n : ℝ) * c.length)⁻¹ * P i) + (ρ / c.length) * G.mulVec (y j) i
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem polygon_momentum (hn : 0 < n) (P : Space3) (ρ : ℝ) (G : Mat3)
    {y : Shell n} (hy : ∑ j, y j = 0) :
    Body.momentum c (partnerPolygon c P ρ G y) = P := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum : ∑ j, spun G y j = 0 := by simp only [spun_apply, ← map_sum, hy, map_zero]
  rw [polygon_eq]
  simp only [Body.momentum, Finset.sum_add_distrib, ← Finset.smul_sum, hsum, smul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have h : c.length * (((n : ℝ) * c.length)⁻¹ * (n : ℝ)) = 1 := by
    field_simp [hn', (length_pos c).ne']
  rw [h, one_smul]

theorem polygon_centred (hn : 0 < n) (P : Space3) (ρ : ℝ) (G : Mat3)
    {y : Shell n} (hy : ∑ j, y j = 0) (j : Fin n) :
    centred (partnerPolygon c P ρ G y) j = (ρ/c.length) • spun G y j := by
  let k := partnerPolygon c P ρ G y
  have hsum : ∑ j, k j = c.length⁻¹ • P := by
    have he := polygon_momentum (c := c) hn P ρ G hy
    change c.length • (∑ j, k j) = P at he
    rw [← he, smul_smul, inv_mul_cancel₀ (length_pos c).ne', one_smul]
  change k j - (n : ℝ)⁻¹ • (∑ j, k j) = _
  rw [hsum, smul_smul, ← mul_inv_rev, mul_comm c.length]
  rw [show k j = ((n : ℝ) * c.length)⁻¹ • P + (ρ/c.length) • spun G y j by simp only [k, polygon_eq]]
  abel

def radius (c : Constants) (k : Shell n) : ℝ :=
  c.length * ∑ j, ‖centred k j‖

theorem polygon_perimeter (hn : 0 < n) {P : Space3} {ρ : ℝ} (hρ : 0 < ρ)
    {G : Mat3} (hG : spinFrame G)
    {y : Shell n} (hy : ∑ j, y j = 0) (hper : ∑ j, ‖y j‖ = 1) :
    ∑ j, ‖centred (partnerPolygon c P ρ G y) j‖ = ρ/c.length := by
  simp only [polygon_centred (c := c) hn P ρ G hy, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos hρ (length_pos c)), spun_norm hG, ← Finset.mul_sum, hper, mul_one]

theorem polygon_radius (hn : 0 < n) {P : Space3} {ρ : ℝ} (hρ : 0 < ρ)
    {G : Mat3} (hG : spinFrame G) {y : Shell n} (hy : ∑ j, y j = 0)
    (hper : ∑ j, ‖y j‖ = 1) :
    radius c (partnerPolygon c P ρ G y) = ρ := by
  rw [radius, polygon_perimeter (c := c) hn hρ hG hy hper]
  field_simp [(length_pos c).ne']

theorem polygon_shape (hn : 0 < n) {P : Space3} {ρ : ℝ} (hρ : 0 < ρ)
    {G : Mat3} (hG : spinFrame G) {y : Shell n} (hy : ∑ j, y j = 0)
    (hper : ∑ j, ‖y j‖ = 1) :
    shape (partnerPolygon c P ρ G y) = spun G y := by
  funext j
  unfold shape
  rw [polygon_perimeter (c := c) hn hρ hG hy hper, polygon_centred (c := c) hn P ρ G hy,
    smul_smul, inv_mul_cancel₀ (div_pos hρ (length_pos c)).ne', one_smul]

theorem polygon_spun (c : Constants) (P : Space3) (ρ : ℝ) (G : Mat3) (y : Shell n) :
    partnerPolygon c P ρ 1 (spun G y) = partnerPolygon c P ρ G y := by
  rw [polygon_eq, polygon_eq]
  have h (j : Fin n) : spun 1 (spun G y) j = spun G y j := by
    ext i
    change (1 : Mat3).mulVec (spun G y j) i = (spun G y j) i
    rw [Matrix.one_mulVec]
  simp only [h]

theorem halfDensity_polygon (hn : 0 < n) {P : Space3} {ρ : ℝ} (hρ : 0 < ρ)
    {G : Mat3} (hG : spinFrame G) {y : Shell n} (hy : ∑ j, y j = 0)
    (hper : ∑ j, ‖y j‖ = 1) :
    EmissionProfile.halfDensity c (partnerPolygon c P ρ G y) =
      Real.sqrt (polygonDensity c P ρ G y) := by
  change Real.sqrt (polygonDensity c _ (radius c (partnerPolygon c P ρ G y)) 1 _) = _
  rw [polygon_radius hn hρ hG hy hper, polygon_shape hn hρ hG hy hper,
    polygon_momentum hn P ρ G hy, polygonDensity, polygonDensity]
  simp only [polygon_spun]

/-- Pull a half-density in momentum, energy and oriented shape to ordinary
Cartesian Lebesgue coordinates. The zero branch is outside regular support. -/
def pull (c : Constants) (A : Space3 → ℝ → Shell n → ℂ) (k : Shell n) : ℂ :=
  A (Body.momentum c k) (Body.energy c k) (shape k) / (EmissionProfile.halfDensity c k : ℂ)

/-- A shape amplitude with its exact angular dependence on each rotated
orbit gives the canonical polygon angular predicate after the pull. -/
theorem angular {s : IdleLaw.Setting} (hn : 0 < n) (A : Space3 → ℝ → Shell n → ℂ)
    (hA : ∀ P E y, (∑ j, y j) = 0 → (∑ j, ‖y j‖) = 1 →
      ∃ a ∈ Driven.degree (Jp s), ∀ G, spinFrame G → a G = A P E (spun G y)) :
    PolygonAngular (c := c) s (pull c A) := by
  intro P y E ρ hy hper hρ
  obtain ⟨a, ha, hread⟩ := hA P E y hy hper
  refine ⟨a, ha, fun G hG => ?_⟩
  obtain ⟨hpos, hE, hD⟩ := hρ G hG
  rw [hread G hG, pull, halfDensity_polygon hn hpos hG hy hper,
    polygon_momentum hn P (ρ G) G hy, polygon_shape hn hpos hG hy hper, hE]
  exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hD).ne')).symm

end QG.Scalar.Microscopic.StoredPolygonCoordinates
