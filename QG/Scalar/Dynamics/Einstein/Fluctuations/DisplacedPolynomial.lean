import QG.Scalar.Fields.Operators.MarkedMovingDisplacement

/-! Conjugation by the displaced and scaled frame of a cubic amplitude path. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson
open private ordinary_displacement_add from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false

/-- Displace by the ordinary macroscopic amplitude, then dilate. -/
def scaleDisplacement {H : Hilbert} (S : Sectors H) (l : ℝ) (a : Amp) : Unitary H H :=
  (S.displacement (l • a)).trans (S.scaling l)

/-- A cubic amplitude increment gives an ordered relative displacement
and an actual unit scalar, independent of the vector in the frame. -/
theorem displaced_polynomial_phase {H : Hilbert} (S : Sectors H) (l t : ℝ)
    {f g d e r : Amp} (hf : Amplitude f) (hg : Amplitude g) (hd : Amplitude d)
    (he : Amplitude e) (hr : Amplitude r)
    (h : g =ᵐ[volume] f + t • d + t^2 • e + t^3 • r) :
    let V := ((S.displacement (t^3 • (l • r))).trans
      (S.displacement (t^2 • (l • e)))).trans (S.displacement (t • (l • d)))
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ u, scaleDisplacement S l g u = ζ • scaleDisplacement S l f (V u) := by
  intro V
  let a : Amp := l • f
  let b : Amp := t • (l • d)
  let c : Amp := t^2 • (l • e)
  let q : Amp := t^3 • (l • r)
  have ha : Amplitude a := line_valid hf l
  have hb : Amplitude b := line_valid (line_valid hd l) t
  have hc : Amplitude c := line_valid (line_valid he l) (t^2)
  have hq : Amplitude q := line_valid (line_valid hr l) (t^3)
  have hab := amplitude_add ha hb
  have habc := amplitude_add hab hc
  have hScaled : l • g =ᵐ[volume] a + b + c + q := by
    filter_upwards [h] with k hk
    simp only [a, b, c, q, Pi.smul_apply, Pi.add_apply] at hk ⊢
    rw [hk]
    simp only [smul_add, smul_comm l t, smul_comm l (t^2), smul_comm l (t^3)]
  have hDisp := S.displacement_congr (line_valid hg l) (amplitude_add habc hq) hScaled
  let phase (x y : Amp) := Complex.exp (Complex.I * (pairAmp x y).im)
  let ζ := phase (a + b + c) q * (phase (a + b) c * phase a b)
  refine ⟨ζ, by simp only [ζ, phase, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one], ?_⟩
  intro u
  change S.scaling l (S.displacement (l • g) u) = ζ • scaleDisplacement S l f (V u)
  rw [hDisp, ordinary_displacement_add S habc hq, ordinary_displacement_add S hab hc,
    ordinary_displacement_add S ha hb]
  simp only [map_smul, smul_smul]
  rfl

/-- A cubic change of amplitude changes the displaced frame by three ordered
Weyl displacements and a scalar phase, which cancels in unitary conjugation. -/
theorem displaced_polynomial {H : Hilbert} (S : Sectors H) (U : Unitary H H) (l t : ℝ)
    {f g d e z : Amp} (hf : Amplitude f) (hg : Amplitude g) (hd : Amplitude d)
    (he : Amplitude e) (hz : Amplitude z)
    (h : g =ᵐ[volume] f + t • d + t^2 • e + t^3 • z) :
    let D := scaleDisplacement S l
    let V := ((S.displacement (t^3 • (l • z))).trans
      (S.displacement (t^2 • (l • e)))).trans (S.displacement (t • (l • d)))
    ∀ u, (D g).symm (U (D g u)) = V.symm ((D f).symm (U (D f (V u)))) := by
  intro D V
  obtain ⟨ζ,_,hPhase⟩ := displaced_polynomial_phase S l t hf hg hd he hz h
  change ∀ u, D g u = ζ • D f (V u) at hPhase
  intro u
  apply (D g).injective
  rw [LinearIsometryEquiv.apply_symm_apply, hPhase u, map_smul, hPhase]
  simp only [LinearIsometryEquiv.apply_symm_apply]

end QG.Scalar.Fields
