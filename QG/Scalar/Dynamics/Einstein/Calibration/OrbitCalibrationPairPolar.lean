import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationOuterLimit
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationInnerLimit
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationTaperForm

/-! The exterior mass and the annular inner limit have the same real polarization. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering.ParticleCalibration
open private inner_taper_apply inner_taper_valid orbit_point_inner from
  QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationInnerLimit

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

local notation "E" => (screenSpace : Type)

private theorem orbit_taper_polarize (j : ℕ) (F : E → E → ℝ)
    (hAdd : ∀ x y v, F (x + y) v = F x v + F y v)
    (hSymm : ∀ x y, F x y = F y x)
    (hDiag : ∀ x, F x x = orbitTaperForm j 0 x x) (x v : E) :
    F x v = orbitTaperForm j 0 x v := by
  have hRight (a b d : E) : F a (b + d) = F a b + F a d := by
    rw [hSymm a (b + d), hAdd, hSymm b a, hSymm d a]
  have h := hDiag (x + v)
  simp only [hAdd, hRight, map_add, add_apply] at h
  linarith only [h, hDiag x, hDiag v, hSymm x v, orbit_taper_form_symm j 0 x v]

/-- The integrated exterior pairing equals the real form of the global taper. -/
theorem orbit_outer_polar (j : ℕ) (x v : E) :
    (∫ p, orbitOuterSum j (frameRep x) (frameRep v) p) = orbitTaperForm j 0 x v := by
  let F (a b : E) := ∫ p, orbitOuterSum j (frameRep a) (frameRep b) p
  let P (p : Space3) := ∑ t : Index j, orbitOuterForm t p
  have hApply (p : Space3) (a b : E) : P p a b = orbitOuterSum j (frameRep a) (frameRep b) p := by
    simp only [P, LinearMap.sum_apply, orbit_outer_form_apply, orbitOuterSum]
  have hAdd (a b d : E) : F (a + b) d = F a d + F b d := by
    dsimp only [F]
    rw [← integral_add (orbit_outer_sum_integrable j (screen_valid a) (screen_valid d))
      (orbit_outer_sum_integrable j (screen_valid b) (screen_valid d))]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    change orbitOuterSum j (frameRep (a + b)) (frameRep d) p =
      orbitOuterSum j (frameRep a) (frameRep d) p + orbitOuterSum j (frameRep b) (frameRep d) p
    calc
      _ = P p (a + b) d := (hApply p (a + b) d).symm
      _ = P p a d + P p b d := by simp only [map_add, LinearMap.add_apply]
      _ = _ := by rw [hApply p a d, hApply p b d]
  have hSymm (a b : E) : F a b = F b a :=
    integral_congr_ae (ae_of_all _ (orbit_outer_sum_symm j (frameRep a) (frameRep b)))
  have hDiag (a : E) : F a a = orbitTaperForm j 0 a a :=
    (orbit_outer_sum_mass j (screen_valid a)).trans (orbit_taper_form_diag j 0 a).symm
  exact orbit_taper_polarize j F hAdd hSymm hDiag x v

/-- The annular pair tapers exhaust the same global form in the inner limit. -/
theorem orbit_inner_polar (j : ℕ) (x v : E) :
    (∑ t : Index j, (pairAmp (weightAmp (pairTaper t) (frameRep x))
      (weightAmp (pairTaper t) (frameRep v))).re) = orbitTaperForm j 0 x v := by
  let F (a b : E) := ∑ t : Index j, (pairAmp (weightAmp (pairTaper t) (frameRep a))
    (weightAmp (pairTaper t) (frameRep b))).re
  have hPoint (a : E) : orbitPoint (screen_valid a) = a := Subtype.ext (screen_rep a)
  have hPair (t : Index j) (a b : E) :
      (pairAmp (weightAmp (pairTaper t) (frameRep a)) (weightAmp (pairTaper t) (frameRep b))).re =
        ⟪orbitCalibrationInnerTaper t a, orbitCalibrationInnerTaper t b⟫_ℝ := by
    calc
      _ = ⟪orbitCalibrationInnerTaper t (orbitPoint (screen_valid a)),
          orbitCalibrationInnerTaper t (orbitPoint (screen_valid b))⟫_ℝ := by
        rw [inner_taper_apply t (screen_valid a), inner_taper_apply t (screen_valid b), orbit_point_inner]
      _ = _ := by rw [hPoint a, hPoint b]
  have hAdd (a b d : E) : F (a + b) d = F a d + F b d := by
    simp only [F, hPair, map_add, inner_add_left, Finset.sum_add_distrib]
  have hSymm (a b : E) : F a b = F b a := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hPair t a b, hPair t b a, real_inner_comm]
  have hDiag (a : E) : F a a = orbitTaperForm j 0 a a := calc
    _ = ∑ t : Index j, normAmp (weightAmp (pairTaper t) (frameRep a)) ^ 2 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [pair_norm_sq (inner_taper_valid t (screen_valid a)),
        ← Complex.ofReal_pow, Complex.ofReal_re]
    _ = _ := (orbit_calibration_pair_mass (screen_valid a)).trans (orbit_taper_form_diag j 0 a).symm
  exact orbit_taper_polarize j F hAdd hSymm hDiag x v

end QG.Scalar.Dynamics.Einstein
