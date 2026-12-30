import QG.Scalar.Laboratory.Controls.LabOpeningAngleOperators
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! The actual ten-coordinate meter symbols are translations of compact
smooth functions with their shape fixed by n. -/

noncomputable section

open Set
open scoped Classical ContDiff

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel.Lab QG.Scalar.Laboratory
open private openingCoordinate openingCoordinate_smooth openingCoordinate_outer
  openingResolution_pos openingError from QG.Scalar.Laboratory.Controls.LabOpeningAngle

set_option autoImplicit false

abbrev MeterFourierSpace := EuclideanSpace ℝ (Fin 10)

/-- Translation from the fixed origin-centered profile to the actual
target reading of the ten pilot coordinates. -/
def meterCenter (n : ℕ) (S : ℝ) (tag : ℤ) (t : ℝ) : Values :=
  gain n • targetRow S tag (fun _ => 1) t

private theorem meterGain_pos {n : ℕ} (hn : 0 < n) : 0 < gain n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold gain
  positivity

private def meterCenteredAngle (n : ℕ) (y : Values) : ℝ :=
  (Real.pi / 2) * ∏ i : Fin 10, openingCoordinate ((y i / gain n) / resolution n i)

private theorem meterCenteredAngle_smooth (n : ℕ) : ContDiff ℝ ∞ (meterCenteredAngle n) := by
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  exact openingCoordinate_smooth.comp (((contDiff_apply ℝ ℝ i).div_const _).div_const _)

private theorem meterCenteredAngle_translate {n : ℕ} (hn : 0 < n) (S : ℝ) (tag : ℤ) (t : ℝ) (y : Values) :
    meterCenteredAngle n (y - meterCenter n S tag t) = labOpeningAngle n S tag t y := by
  unfold meterCenteredAngle labOpeningAngle
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  change ((y i - gain n * targetRow S tag (fun _ => 1) t i) / gain n) / resolution n i =
    openingError n S tag t y i
  unfold openingError
  rw [sub_div, mul_div_cancel_left₀ _ (meterGain_pos hn).ne']

private theorem meterCenteredAngle_compact {n : ℕ} (hn : 0 < n) (f : ℝ → ℂ) (h0 : f 0 = 0) :
    HasCompactSupport (fun z : MeterFourierSpace => f (meterCenteredAngle n z.ofLp)) := by
  let R (i : Fin 10) := 2 * (gain n * resolution n i)
  let K : Set Values := Set.pi univ fun i => Icc (-R i) (R i)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  refine HasCompactSupport.intro (hK.image (PiLp.continuous_toLp 2 (fun _ : Fin 10 => ℝ))) ?_
  intro z hz
  have hout : ¬∀ i, |z.ofLp i| ≤ R i := by
    intro hall
    apply hz
    exact ⟨z.ofLp, fun i _ => abs_le.mp (hall i), rfl⟩
  obtain ⟨i, hi⟩ := not_forall.mp hout
  have hzero : openingCoordinate ((z.ofLp i / gain n) / resolution n i) = 0 := by
    apply openingCoordinate_outer
    rw [abs_div, abs_div, abs_of_pos (meterGain_pos hn), abs_of_pos (openingResolution_pos hn i), div_div]
    exact (le_div_iff₀ (mul_pos (meterGain_pos hn) (openingResolution_pos hn i))).mpr (le_of_lt (lt_of_not_ge hi))
  rw [meterCenteredAngle, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), hzero, mul_zero, mul_zero, h0]

private def meterBump {n : ℕ} (hn : 0 < n) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0) :
    SchwartzMap MeterFourierSpace ℂ :=
  (meterCenteredAngle_compact hn f h0).toSchwartzMap
    (hf.comp ((meterCenteredAngle_smooth n).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 10 => ℝ)).contDiff))

/-- The Schwartz profile underlying the accepted meter symbol. -/
def meterSinBump (n : ℕ) (hn : 0 < n) : SchwartzMap MeterFourierSpace ℂ :=
  meterBump hn (fun u => (Real.sin u : ℂ)) (Complex.ofRealCLM.contDiff.comp Real.contDiff_sin) (by simp)

/-- The rejected meter symbol has this Schwartz profile after its
constant value outside the pass region is removed. -/
def meterCosBump (n : ℕ) (hn : 0 < n) : SchwartzMap MeterFourierSpace ℂ :=
  meterBump hn (fun u => (Real.cos u : ℂ) - 1)
    ((Complex.ofRealCLM.contDiff.comp Real.contDiff_cos).sub contDiff_const) (by simp)

theorem meterSinBump_translate {n : ℕ} (hn : 0 < n) (S : ℝ) (tag : ℤ) (t : ℝ) (y : Values) :
    meterSinBump n hn (WithLp.toLp 2 (y - meterCenter n S tag t)) =
      labOpeningAngleSin n S tag t y :=
  congrArg (fun u : ℝ => (Real.sin u : ℂ)) (meterCenteredAngle_translate hn S tag t y)

theorem meterCosBump_translate {n : ℕ} (hn : 0 < n) (S : ℝ) (tag : ℤ) (t : ℝ) (y : Values) :
    meterCosBump n hn (WithLp.toLp 2 (y - meterCenter n S tag t)) =
      labOpeningAngleCos n S tag t y - 1 :=
  congrArg (fun u : ℝ => (Real.cos u : ℂ) - 1) (meterCenteredAngle_translate hn S tag t y)

end QG.Scalar.Measurements.Laboratory
