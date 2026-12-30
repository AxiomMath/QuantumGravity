import QG.Scalar.Fields.SplitStress.LabSplitSingleMode

/-! Spatial averaging of the Wick-linear contraction on the actual
regularized laboratory axes. Only the free momentum is translated. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson Removal
open Canonical.AppliedStress (centerBump)
open private translationPhase_add translationPhase_sub centerPhase_integral
  normalizedProfile_norm_le normalizedProfile_continuous translationPhase_continuous
  from QG.Scalar.Fields.SplitStress.LabSplitPhases

set_option autoImplicit false

/-- The common centre multiplier at the total signed momentum. -/
def labSplitCenterFactor (R : Smoothing) (ρ : ℝ) (r q : Space3) : ℂ :=
  labSplitTranslationPhase q r * labSplitNormalizedProfile R (ρ • q)

theorem labSplitCenterFactor_norm (R : Smoothing) (ρ : ℝ) (r q : Space3) :
    ‖labSplitCenterFactor R ρ r q‖ ≤ 1 := by
  rw [labSplitCenterFactor, norm_mul, labSplitTranslationPhase_norm, one_mul]
  exact normalizedProfile_norm_le R _

theorem labSplitCenterFactor_continuous (R : Smoothing) (ρ : ℝ) (r : Space3) :
    Continuous (labSplitCenterFactor R ρ r) :=
  (translationPhase_continuous r).mul ((normalizedProfile_continuous R).comp
    (show Continuous (fun q : Space3 => ρ • q) by fun_prop))

private theorem legConj_phase (b : Bool) (k r : Space3) (z : ℂ) :
    labSplitLegConj (!b) (labSplitTranslationPhase k r * z) =
      labSplitTranslationPhase (reflectLeg b k) r * labSplitLegConj (!b) z := by
  cases b
  · rfl
  · have hNeg : labSplitTranslationPhase (-k) r = conj (labSplitTranslationPhase k r) := by
      simpa [labSplitTranslationPhase] using translationPhase_sub 0 k r
    change conj (labSplitTranslationPhase k r * z) =
      labSplitTranslationPhase (-k) r * conj z
    rw [map_mul, hNeg]

/-- Cancellation takes place before integrating the partner momentum.
Both signs of the free leg and both orientations of the contraction
use the same profile at every finite cut. -/
theorem labSplitSingleMode_phase (c : Constants) (K : Shell 3 → Spins 3 → ℂ)
    (h : Mat3) (i j : Index) (s : Spins 3) (e b : Bool) (R : Smoothing) (n : ℕ)
    (a k l : Space3) :
    labSplitWickMode c K h j s (transform (labSplitBump R n a)) e b (k, l) *
      labSplitLegConj (!b) (amplitude c.hbar (labSplitAxes c h (labSplitBump R n a) i) l (s 2)) =
    labSplitTranslationPhase (-(reflectLeg e k)) a *
      labSplitSingleMode c K h i j s e b (labSplitProbeProfile R n) (k, l) := by
  have hProfile : transform (labSplitBump R n a) =
      fun q => labSplitTranslationPhase q a * labSplitProbeProfile R n q :=
    funext (labSplitBump_transform R n a)
  have hAxis : amplitude c.hbar (labSplitAxes c h (labSplitBump R n a) i) l (s 2) =
      labSplitTranslationPhase l a * (labSplitY c h i l (s 2) * labSplitProbeProfile R n l) := by
    rw [labSplitAxes_amplitude, hProfile, mul_left_comm]
  rw [hProfile, labSplitWickMode_phase, hAxis, legConj_phase]
  have hPhase := translationPhase_add (-(reflectLeg e k) - reflectLeg b l) (reflectLeg b l) a
  rw [sub_add_cancel] at hPhase
  rw [hPhase, labSplitSingleMode]
  dsimp only
  ring

theorem labSplitSingleMode_center (c : Constants) (K : Shell 3 → Spins 3 → ℂ)
    (h : Mat3) (i j : Index) (s : Spins 3) (e b : Bool) (R : Smoothing) (n : ℕ)
    {ρ : ℝ} (hρ : 0 < ρ) (r k l : Space3) :
    (∫ a, (centerBump R ρ r a : ℂ) *
      (labSplitWickMode c K h j s (transform (labSplitBump R n a)) e b (k, l) *
        labSplitLegConj (!b) (amplitude c.hbar (labSplitAxes c h (labSplitBump R n a) i) l (s 2)))) =
    labSplitCenterFactor R ρ r (-(reflectLeg e k)) *
      labSplitSingleMode c K h i j s e b (labSplitProbeProfile R n) (k, l) := by
  simp_rw [labSplitSingleMode_phase, ← mul_assoc]
  rw [integral_mul_const, centerPhase_integral R hρ]
  rfl

end QG.Scalar.Fields
