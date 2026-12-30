import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSchwartz
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSchwartzFourier
import QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open scoped Matrix SchwartzMap

open private grazingSchwartzEval grazingSchwartz_direction
  from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSchwartz

set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem timeFourier_transform (g : 𝓢(Space3, ℂ)) (k : Space3) :
    faceFlatComplexFourier g k = grazingComplexFourier g k := rfl

theorem flight_frame_time_fourier (base :
    ∃ (p : MvPolynomial Axis ℂ) (g : 𝓢(Space3, ℂ)),
      (∀ x : Space3, g x = pilotGrazingEval (Complex.I • (1 : Matrix Axis Axis ℂ)) p
        (fun j => x j)) ∧
      ∀ k : Space3, faceFlatComplexFourier g k = (Real.exp (-‖k‖^2/2) : ℂ)) (q : MvPolynomial Axis ℂ) :
    ∃ (p : MvPolynomial Axis ℂ) (g : 𝓢(Space3, ℂ)),
      (∀ x : Space3, g x = pilotGrazingEval (Complex.I • (1 : Matrix Axis Axis ℂ)) p
        (fun j => x j)) ∧
      ∀ k : Space3, faceFlatComplexFourier g k =
        (Real.exp (-‖k‖^2/2) : ℂ) * MvPolynomial.eval (fun j => (k j : ℂ)) q := by
  let Z := Complex.I • (1 : Matrix Axis Axis ℂ)
  have hZ : Zᵀ = Z := by simp [Z]
  induction q using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨p, g, hg, hF⟩ := base
    refine ⟨MvPolynomial.C c * p, c • g, ?_, ?_⟩
    · intro x
      simp only [_root_.smul_apply, smul_eq_mul, hg, pilotGrazingEval,
        map_mul, MvPolynomial.eval_C]
      ring
    · intro k
      rw [timeFourier_transform, map_smul, _root_.smul_apply, smul_eq_mul,
        ← timeFourier_transform, hF, MvPolynomial.eval_C, mul_comm]
  | add q r hq hr =>
    obtain ⟨p, g, hg, hF⟩ := hq
    obtain ⟨p', g', hg', hF'⟩ := hr
    refine ⟨p + p', g + g', ?_, ?_⟩
    · intro x
      simp only [_root_.add_apply, hg, hg', pilotGrazingEval, map_add, mul_add]
    · intro k
      rw [timeFourier_transform, map_add, _root_.add_apply, ← timeFourier_transform,
        ← timeFourier_transform, hF, hF', map_add, mul_add]
  | mul_X q i ih =>
    obtain ⟨p, g, hg, hF⟩ := ih
    have hg' : (g : Space3 → ℂ) = grazingSchwartzEval Z p := by
      funext x
      simpa only [grazingSchwartzEval] using hg x
    have hD (x : Space3) : grazingSchwartzD i g x =
        Complex.I * pilotGrazingEval Z (pilotGrazingD Z i p) (fun j => x j) := by
      rw [grazingSchwartzD_apply, grazingD, hg']
      simpa only [grazingSchwartzEval, EuclideanSpace.basisFun_apply, axis] using
        grazingSchwartz_direction Z hZ p x i
    refine ⟨pilotGrazingD Z i p, -Complex.I • grazingSchwartzD i g, ?_, ?_⟩
    · intro x
      change (-Complex.I) * grazingSchwartzD i g x =
        pilotGrazingEval Z (pilotGrazingD Z i p) (fun j => x j)
      simp only [hD, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    · intro k
      rw [timeFourier_transform, map_smul, grazingComplexFourier_D]
      simp only [_root_.smul_apply, smul_eq_mul, ← mul_assoc, neg_mul, Complex.I_mul_I,
        neg_neg, one_mul, grazingSchwartzX_apply, grazingCoordinate]
      rw [← timeFourier_transform, hF, map_mul, MvPolynomial.eval_X]
      ring

end QG.Scalar.Fields
