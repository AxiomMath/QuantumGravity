import QG.Scalar.Scattering.Products.OrderedAxis

/-! The species multiplier for the complexified ordered shift on a single. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson

open private realAmplitude_valid imagAmplitude_valid from QG.Scalar.Scattering.Products.MarkComplex

/-- The scalar and tensor coefficients of each physical mark. -/
def datedFlightMark (j : MarkKind) (i : Component) : ℂ :=
  match j with
  | .real => if i = sc then -2 * Complex.I else 0
  | .imaginary => if i = sc then 0 else -2 * Complex.I
  | .both => -Complex.I

private theorem datedFlight_shift_component (a : Amp) (k : Space3) (i : Component) :
    undoScalar (shiftAmp a) k i = if i = sc then
      -Complex.I * (a k i + realMate a k i) else -Complex.I * (a k i - realMate a k i) := by
  by_cases hi : i = sc
  · have hrot (l : Space3) : rotateScalar a l sc = Complex.I * a l sc := by
      simp [rotateScalar, undoScalar, signAmp]
    simp only [undoScalar, hi, ite_eq_left, shiftAmp, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      realMate, hrot, map_mul, Complex.conj_I]
    rw [← mul_assoc, neg_mul_neg, Complex.I_mul_I]
    ring
  · simp [undoScalar, shiftAmp, rotateScalar, signAmp, realMate, hi, smul_eq_mul]

/-- The physical complexified mark of the ordered shift is the single
with the corresponding species multiplier. -/
theorem datedFlight_mark {c : Constants} {x : Realized c} (p : Packets x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (j : MarkKind) {g : Amp} (hg : Amplitude g) :
    let f : Amp := fun k i => datedFlightMark j i * g k i
    Amplitude f ∧ markComplex j (orderedShift S) g = p.single f := by
  intro f
  let D (a : Amp) := undoScalar (shiftAmp a)
  have hD (a : Amp) (ha : Amplitude a) : Amplitude (D a) ∧ orderedShift S a = p.single (D a) := by
    have hvalid : Amplitude (D a) := undo_valid (shift_real ha).1
    refine ⟨hvalid, ?_⟩
    rw [orderedShift, orderedPower_single p S hF]
    exact (single_eq_iff p (config_valid _) hvalid).mpr (undo_congr (shift_rep ha))
  let M (a : Amp) : Amp :=
    match j with
    | .real => D a
    | .imaginary => (-Complex.I) • D (Complex.I • a)
    | .both => (2 : ℂ)⁻¹ • ((-Complex.I) • D (Complex.I • a) + D a)
  have hM (a : Amp) (ha : Amplitude a) :
      Amplitude (M a) ∧ markComponent j (orderedShift S) a = p.single (M a) := by
    obtain ⟨h₀, e₀⟩ := hD a ha
    obtain ⟨h₁, e₁⟩ := hD (Complex.I • a) (amplitude_smul _ ha)
    cases j with
    | real => exact ⟨h₀, e₀⟩
    | imaginary =>
      exact ⟨amplitude_smul _ h₁, by rw [markComponent, e₁, ← single_smul p h₁]⟩
    | both =>
      have hsum := amplitude_add (amplitude_smul (-Complex.I) h₁) h₀
      refine ⟨amplitude_smul _ hsum, ?_⟩
      simp only [markComponent, e₀, e₁, RCLike.real_smul_eq_coe_smul (K := ℂ),
        RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_inv, Complex.ofReal_ofNat]
      rw [add_comm, ← single_linear p h₁ h₀, ← single_smul p hsum]
  have hcoord (a : Amp) (ha : realMate a = a) (k : Space3) (i : Component) :
      M a k i = datedFlightMark j i * a k i := by
    have hreal : D a k i = datedFlightMark .real i * a k i := by
      dsimp only [D]
      rw [datedFlight_shift_component, ha]
      by_cases hi : i = sc <;> simp [datedFlightMark, hi]
      ring
    have himag : (-Complex.I) * D (Complex.I • a) k i = datedFlightMark .imaginary i * a k i := by
      dsimp only [D]
      rw [datedFlight_shift_component, mate_smul_apply, Complex.conj_I, ha]
      by_cases hi : i = sc
      · simp [datedFlightMark, hi, Pi.smul_apply, smul_eq_mul]
      · simp only [datedFlightMark, ite_eq_right hi, Pi.smul_apply, smul_eq_mul]
        rw [show Complex.I * a k i - (-Complex.I) * a k i =
            Complex.I * (2 * a k i) by ring,
          ← mul_assoc (-Complex.I) Complex.I (2 * a k i),
          show (-Complex.I) * Complex.I = 1 by rw [neg_mul, Complex.I_mul_I, neg_neg], one_mul]
        ring
    cases j with
    | real => exact hreal
    | imaginary => exact himag
    | both =>
      change (2 : ℂ)⁻¹ * ((-Complex.I) * D (Complex.I • a) k i + D a k i) = _
      rw [himag, hreal]
      by_cases hi : i = sc <;> simp [datedFlightMark, hi] <;> ring
  have hreal : realMate (realAmplitude g) = realAmplitude g := by
    rw [realAmplitude, RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.ofReal_eq_complex_ofReal, mate_smul_apply, Complex.conj_ofReal,
      mate_add_apply, mate_involutive, add_comm (realMate g) g]
  have himag : realMate (imagAmplitude g) = imagAmplitude g := by
    have hsub : realMate (g - realMate g) = realMate g - g := by
      funext k i
      simp [realMate]
    rw [imagAmplitude, mate_smul_apply, map_div₀, map_neg, Complex.conj_I, map_ofNat, neg_neg, hsub]
    funext k i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsplit (k : Space3) (i : Component) :
      Complex.I * imagAmplitude g k i + realAmplitude g k i = g k i := by
    simp only [imagAmplitude, realAmplitude, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat, smul_eq_mul]
    rw [← mul_assoc, ← mul_div_assoc, mul_neg, Complex.I_mul_I, neg_neg]
    ring
  have hAmp : Complex.I • M (imagAmplitude g) + M (realAmplitude g) = f := by
    funext k i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcoord _ himag, hcoord _ hreal, f]
    calc
      _ = datedFlightMark j i * (Complex.I * imagAmplitude g k i + realAmplitude g k i) := by ring
      _ = _ := by rw [hsplit]
  obtain ⟨hR, eR⟩ := hM _ (realAmplitude_valid hg)
  obtain ⟨hI, eI⟩ := hM _ (imagAmplitude_valid hg)
  refine ⟨hAmp ▸ amplitude_add (amplitude_smul _ hI) hR, ?_⟩
  rw [markComplex, eR, eI, add_comm, ← single_linear p hI hR, hAmp]

end QG.Scalar.Scattering
