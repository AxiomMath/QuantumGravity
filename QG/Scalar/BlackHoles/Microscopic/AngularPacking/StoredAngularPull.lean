import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularFrame

/-! Rotations preserve the exact stored half-density and the laboratory
energy while acting covariantly on total momentum and centred shape. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Scalar.Binding
open QG.Canonical.BindingRanges QG.Canonical.BodyPlacement
open scoped Classical Matrix

namespace QG.Scalar.Microscopic.StoredAngularPull

open StoredPolygonCoordinates
open QG.Canonical.PolygonView (rotate)
open private asRotation from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonFrame

variable {n : ℕ} {c : Constants}

theorem sum_spun (G : Mat3) (k : Shell n) : ∑ j, spun G k j = rotate G (∑ j, k j) := by
  change (∑ j, G.toEuclideanLin (k j)) = G.toEuclideanLin (∑ j, k j)
  rw [map_sum]

theorem momentum_spun (c : Constants) (G : Mat3) (k : Shell n) :
    Body.momentum c (spun G k) = rotate G (Body.momentum c k) := by
  simp only [Body.momentum, sum_spun]
  exact (G.toEuclideanLin.map_smul c.length _).symm

theorem energy_spun (c : Constants) {G : Mat3} (hG : spinFrame G) (k : Shell n) :
    Body.energy c (spun G k) = Body.energy c k := by
  simp only [Body.energy, frequency, spun_norm hG]

theorem centred_spun (G : Mat3) (k : Shell n) :
    centred (spun G k) = spun G (centred k) := by
  funext j
  simp only [centred, sum_spun]
  change G.toEuclideanLin (k j) - (n : ℝ)⁻¹ • G.toEuclideanLin (∑ j, k j) =
    G.toEuclideanLin (k j - (n : ℝ)⁻¹ • ∑ j, k j)
  simp only [map_sub, map_smul]

theorem radius_spun (c : Constants) {G : Mat3} (hG : spinFrame G) (k : Shell n) :
    radius c (spun G k) = radius c k := by
  simp only [radius, centred_spun, spun_norm hG]

theorem shape_spun {G : Mat3} (hG : spinFrame G) (k : Shell n) :
    shape (spun G k) = spun G (shape k) := by
  funext j
  simp only [shape, centred_spun, spun_norm hG]
  change (∑ j, ‖centred k j‖)⁻¹ • G.toEuclideanLin (centred k j) =
    G.toEuclideanLin ((∑ i, ‖centred k i‖)⁻¹ • centred k j)
  exact (G.toEuclideanLin.map_smul _ _).symm

theorem polygon_spun_all (c : Constants) (G : Mat3) (k : Shell n) (a : ℝ) :
    partnerPolygon c (Body.momentum c (spun G k)) a 1 (spun G (shape k)) =
    spun G (partnerPolygon c (Body.momentum c k) a 1 (shape k)) := by
  rw [polygon_eq, polygon_eq, momentum_spun]
  have hone (w : Shell n) : spun 1 w = w := by
    funext j
    ext i
    change (1 : Mat3).mulVec (w j) i = w j i
    rw [Matrix.one_mulVec]
  simp only [hone]
  funext j
  change ((n : ℝ)*c.length)⁻¹ • G.toEuclideanLin (Body.momentum c k) +
      (a/c.length) • G.toEuclideanLin (shape k j) =
    G.toEuclideanLin (((n : ℝ)*c.length)⁻¹ • Body.momentum c k + (a/c.length) • shape k j)
  simp only [map_add, map_smul]

theorem halfDensity_spun (c : Constants) {G : Mat3} (hG : spinFrame G) (k : Shell n) :
    EmissionProfile.halfDensity c (spun G k) = EmissionProfile.halfDensity c k := by
  change Real.sqrt (polygonDensity c _ (radius c (spun G k)) 1 _) = _
  rw [radius_spun c hG, shape_spun hG]
  unfold EmissionProfile.halfDensity polygonDensity
  simp_rw [polygon_spun_all, energy_spun c hG]
  rfl

theorem measurePreserving_spun {G : Mat3} (hG : spinFrame G) :
    MeasurePreserving (spun (n := n) G) volume volume :=
  vacancyShellIsometry_measurePreserving (asRotation G hG).val n

end QG.Scalar.Microscopic.StoredAngularPull
