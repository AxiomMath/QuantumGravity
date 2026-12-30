import QG.Scalar.Fields.Occupation.OccupiedCubicAssembly
import QG.Boson.White
import QG.Boson.Coherent
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The creation phase fixed by the ordinary Weyl characteristic of the
commuting Gaussian field. -/

noncomputable section

open MeasureTheory Filter
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel Boson

/-- Fourier coefficient of the creation part of the commuting white
tensor momentum and scalar configuration. -/
def cubicCreationPhase (a : Component) : ℂ :=
  if a = sc then 1 else Complex.I

def cubicCreationTest (g : Amp) : Amp :=
  fun k a => cubicCreationPhase a * conj (g (-k) a)

theorem cubicCreationTest_eq (g : Amp) :
    cubicCreationTest g = Complex.I • realMate (rotateScalar g) := by
  funext k a
  by_cases ha : a = sc
  · simp [cubicCreationTest, cubicCreationPhase, realMate, rotateScalar, signAmp,
      undoScalar, ha, ← mul_assoc]
  · simp [cubicCreationTest, cubicCreationPhase, realMate, rotateScalar, signAmp, undoScalar, ha]

/-- On the diagonal the coherent normal symbol uses the same physical
shift as the installed commuting characteristic. -/
theorem shiftAmp_eq_creation_add (g : Amp) :
    shiftAmp g = (-Complex.I) • rotateScalar g + cubicCreationTest g := by
  simp only [shiftAmp, smul_sub, cubicCreationTest_eq, neg_smul, sub_neg_eq_add]

/-- The left coherent contraction fixes both the Fourier reversal and
the scalar-versus-tensor creation phase. -/
theorem cubicCreationTest_pair (g f : Amp) :
    (∫ k, ∑ a, cubicCreationTest g k a * f (-k) a) =
      Complex.I * pairAmp g (undoScalar f) := by
  let L : Space3 → ℂ := fun k => ∑ a, cubicCreationTest g k a * f (-k) a
  let R := MeasurableEquiv.neg Space3
  have hR : MeasurePreserving R volume volume :=
    Measure.measurePreserving_neg (volume : Measure Space3)
  have h := hR.integral_comp' L
  change (∫ k, L k) = _
  rw [← h]
  unfold pairAmp
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with k
  simp only [L, R, MeasurableEquiv.neg_apply, cubicCreationTest, neg_neg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a = sc
  · subst a
    simp only [undoScalar, cubicCreationPhase, ite_true, one_mul]
    calc
      _ = -(Complex.I * Complex.I) * (conj (g k sc) * f k sc) := by
        rw [Complex.I_mul_I, neg_neg, one_mul]
      _ = _ := by ring
  · simp [undoScalar, cubicCreationPhase, ha, mul_assoc]

private theorem fockCoherentPair {H : Hilbert} {h : ℝ} (F : Fock H h)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪F.expVec f, F.expVec g⟫_ℂ = Complex.exp (pairAmp f g) := by
  apply (F.inner _ _).unique
  exact (exponential_sum f g).congr_fun fun n =>
    sectorInner_congr (F.exponential _ hf n) (F.exponential _ hg n)

/-- Removing the vacuum Gaussian and coherent overlap gives the normal
characteristic of the actual Weyl operator. The parameter is real. -/
def cubicNormalCharacteristic {H : Hilbert} {h : ℝ} (F : Fock H h)
    (g f w : Amp) (t : ℝ) : ℂ :=
  Complex.exp (((t : ℂ) ^ 2 / 2) * pairAmp f f - pairAmp g w) *
    ⟪F.expVec g, F.D ((t : ℂ) • undoScalar f) (F.expVec w)⟫_ℂ

theorem cubicNormalCharacteristic_eq {H : Hilbert} {h : ℝ} (F : Fock H h)
    {g f w : Amp} (hg : Amplitude g) (hf : Amplitude f) (hw : Amplitude w) (t : ℝ) :
    cubicNormalCharacteristic F g f w t =
      Complex.exp ((t : ℂ) * (pairAmp g (undoScalar f) - pairAmp (undoScalar f) w)) := by
  have ht := amplitude_smul (t : ℂ) (undo_valid hf)
  rw [cubicNormalCharacteristic, F.ordinary _ _ ht hw, inner_smul_right,
    fockCoherentPair F hg (amplitude_add ht hw), pair_add_right ht hw hg,
    pair_smul_left, pair_smul_right, pair_smul_right, undo_pair, Complex.conj_ofReal,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [pair_smul_left, Complex.conj_ofReal]
  ring

theorem cubicNormalCharacteristic_vacuum {H : Hilbert} {h : ℝ} (F : Fock H h)
    {g f : Amp} (hg : Amplitude g) (hf : Amplitude f) (t : ℝ) :
    cubicNormalCharacteristic F g f 0 t =
      Complex.exp ((t : ℂ) * pairAmp g (undoScalar f)) := by
  rw [cubicNormalCharacteristic_eq F hg hf (zero_amplitude : Amplitude 0)]
  have h0 : pairAmp (undoScalar f) 0 = 0 := by simp [pairAmp]
  rw [h0, sub_zero]

private theorem cutCombination_valid {c : Constants} {H : Hilbert} {F : Fock H c.hbar}
    (W : CutField c H F) {n : ℕ} (a : Fin n → ℝ) : Amplitude (combination W.basis a) := by
  unfold combination
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero_amplitude
  | insert i s hi hs =>
    rw [Finset.sum_insert hi]
    exact amplitude_add (amplitude_smul (a i : ℂ) (W.frame.1 i).1) hs

/-- The real-parameter characteristic evaluated with the installed finite
commuting spectral calculus and the same vacuum and overlap factors. -/
theorem cubicNormalCharacteristic_cutJoint {c : Constants} {H : Hilbert} {F : Fock H c.hbar}
    (W : CutField c H F) {n : ℕ} (a : Fin n → ℝ) {g w : Amp}
    (hg : Amplitude g) (hw : Amplitude w) (t : ℝ) :
    let f := combination W.basis a
    Complex.exp (((t : ℂ) ^ 2 / 2) * pairAmp f f - pairAmp g w) *
      ⟪F.expVec g, (W.joint n).bounded
        (fun x => Complex.exp (-Complex.I * (∑ i, (t * a i) * x i : ℝ))) (F.expVec w)⟫_ℂ =
      Complex.exp ((t : ℂ) * (pairAmp g (undoScalar f) - pairAmp (undoScalar f) w)) := by
  dsimp only
  rw [W.commuting n (fun i => t * a i)]
  have h : combination W.basis (fun i => t * a i) = (t : ℂ) • combination W.basis a := by
    unfold combination
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((t * a i : ℝ) : ℂ) • W.basis i.val = (t : ℂ) • ((a i : ℂ) • W.basis i.val)
    rw [Complex.ofReal_mul, mul_smul]
  rw [h, undo_smul]
  exact cubicNormalCharacteristic_eq F hg (cutCombination_valid W a) hw t

private theorem iteratedDeriv_real_cexp (b : ℂ) (n : ℕ) :
    (iteratedDeriv n (fun t : ℝ => Complex.exp ((t : ℂ) * b))) =
      fun t : ℝ => b ^ n * Complex.exp ((t : ℂ) * b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const b).cexp.const_mul (b ^ n)
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at h
    rw [h.deriv]
    rw [pow_succ]
    ac_rfl

/-- The third derivative of the real vacuum-normalized characteristic
reads the entire degree-three creation contraction. -/
theorem cubicCreation_vacuum_realDerivative {H : Hilbert} {h : ℝ} (F : Fock H h)
    {g f : Amp} (hg : Amplitude g) (hf : Amplitude f) :
    Complex.I ^ 3 * iteratedDeriv 3 (cubicNormalCharacteristic F g f 0) 0 =
      (∫ k, ∑ a, cubicCreationTest g k a * f (-k) a) ^ 3 := by
  rw [funext (cubicNormalCharacteristic_vacuum F hg hf)]
  simp only [iteratedDeriv_real_cexp, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    cubicCreationTest_pair, mul_pow]

/-- The formal degree-three creation contraction along a single
commuting real test, evaluated by the complex analytic continuation of
its real normal characteristic. -/
theorem cubicCreation_vacuum_degreeThree (g f : Amp) :
    Complex.I ^ 3 * iteratedDeriv 3
      (fun z : ℂ => Complex.exp (pairAmp g (undoScalar f) * z)) 0 =
      (∫ k, ∑ a, cubicCreationTest g k a * f (-k) a) ^ 3 := by
  simp only [iteratedDeriv_cexp_const_mul, mul_zero, Complex.exp_zero, mul_one,
    cubicCreationTest_pair, mul_pow]

/-- Pairing a normalized coherent test with the third sector introduces
the reciprocal square root of 3! that the creation row cancels. -/
theorem cubicCreation_coherent_norm (g : Amp) (k : Shell 3) (a : Spins 3) :
    (cubicBoseCoefficient 0 : ℂ) * exponentialSector g 3 k a =
      ∏ j, g (k j) (a j) := by
  unfold cubicBoseCoefficient exponentialSector
  norm_num only [Nat.add_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  have h : ((Real.sqrt 6 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [← mul_div_assoc]
  exact mul_div_cancel_left₀ _ h

end QG.Scalar.Fields.OccupiedSandwich
