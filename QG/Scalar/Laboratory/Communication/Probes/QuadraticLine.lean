import QG.Scalar.Fields.Transfers.MovingWickCovariance

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Fields QG.Spectral
open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

def quadratic_amount (P : WickForm) (a b : Amp) (z : ℂ) : ℂ :=
  P.B (shift a) (shift a) + 2 * z * P.B (shift a) (shift b) +
    z^2 * P.B (shift b) (shift b)

theorem quadratic_amount_real (P : WickForm) {a b : Amp} (ha : Amplitude a) (hb : Amplitude b)
    (t : ℝ) :
    quadratic_amount P a b t = (P.quadraticPart.translated (shift (a + (t : ℂ) • b))).r := by
  simp only [quadratic_amount, WickForm.translated, WickForm.quadraticPart,
    QG.Boson.shift_add ha (amplitude_smul _ hb), QG.Boson.shift_smul t hb,
    zero_apply, zero_add, map_add, map_smul,
    add_apply, smul_apply, smul_eq_mul]
  rw [P.symm (shift b) (shift a)]
  push_cast
  ring

theorem quadratic_direction_real (P : WickForm) {a b : Amp} (ha : Amplitude a) (hb : Amplitude b)
    (t : ℝ) :
    P.quadraticVelocity (a + (t : ℂ) • b) =ᵐ[volume]
      P.quadraticVelocity a + (t : ℂ) • P.quadraticVelocity b := by
  let d (u : realFrameSpace) := (P.quadraticPart.translated u).drift 1
  have hPair (u v : realFrameSpace) : ⟪d u, v⟫_ℝ = -2 * P.B u v := by
    change ⟪(-1 : ℝ) • riesz (P.quadraticPart.translated u).L, v⟫_ℝ = _
    erw [real_inner_smul_left (riesz (P.quadraticPart.translated u).L) v (-1), riesz_apply]
    simp only [WickForm.translated, WickForm.quadraticPart, zero_add]
    change (-1 : ℝ) * (2 * P.B u v) = -2 * P.B u v
    ring
  have hDrift : d (shift a + t • shift b) = d (shift a) + t • d (shift b) := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_add_left]
    erw [real_inner_smul_left (d (shift b)) v t]
    rw [hPair, hPair, hPair]
    simp only [map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul]
    ring
  change configuration (d (shift (a + (t : ℂ) • b))) =ᵐ[volume]
    configuration (d (shift a)) + (t : ℂ) • configuration (d (shift b))
  rw [QG.Boson.shift_add ha (amplitude_smul _ hb), QG.Boson.shift_smul t hb, hDrift]
  exact (config_add _ _).trans (EventuallyEq.rfl.add (config_smul t _))

end QG.Scalar.Measurements.Laboratory
