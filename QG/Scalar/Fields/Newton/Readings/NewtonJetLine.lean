import QG.Scalar.Fields.Newton.Readings.NewtonReadDirection
import QG.Scalar.Fields.Operators.OrdinaryGraphLinear

/-! Algebra of first variations with their Stone actions and weighted prices. -/

noncomputable section

open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson
open private ordinaryStone_exists weightAmp_real_smul
  from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- A first variation at a fixed amplitude, with its ordinary Stone action
on the common energy core and a bound on the weighted direction. -/
structure NewtonJetLine {H : Hilbert} (S : Sectors H) {J : Spectrum H} (f : Amp)
    (t : Amp → ℝ) (D : Amp) (U : Module.End ℂ (movingEnergyCore J)) (C : ℝ) : Prop where
  valid : Amplitude D
  weighted : ∀ k, Amplitude (weightAmp (labelWeight k) D)
  price : normAmp (weightAmp (labelWeight 321) D) ≤ C
  stone : ∀ X : Spectrum H, Stone X (fun r => S.displacement (r • D)) →
    ∀ v : movingEnergyCore J, Graph X.operator v.val (U v).val
  deriv : ∀ h : Amp, Amplitude h → (∀ k, Amplitude (weightAmp (labelWeight k) h)) →
    HasDerivAt (fun r : ℝ => t (f + r • h)) (-2 * (pairAmp D h).im) 0

namespace NewtonJetLine

variable {H : Hilbert} {S : Sectors H} {J : Spectrum H}
variable {f D E : Amp} {t s : Amp → ℝ} {U V : Module.End ℂ (movingEnergyCore J)} {C C' : ℝ}

private theorem pairAmp_im_real_smul (a : ℝ) (D h : Amp) :
    (pairAmp (a • D) h).im = a * (pairAmp D h).im := by
  simp only [← Complex.coe_smul, pair_smul_left, Complex.conj_ofReal, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

theorem add (ht : NewtonJetLine S f t D U C) (hs : NewtonJetLine S f s E V C') :
    NewtonJetLine S f (t+s) (D+E) (U+V) (C+C') := by
  refine ⟨amplitude_add ht.valid hs.valid, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [weighted_amp_add]
    exact amplitude_add (ht.weighted k) (hs.weighted k)
  · rw [weighted_amp_add]
    exact (normAmp_add_bound (ht.weighted 321) (hs.weighted 321)).trans
      (add_le_add ht.price hs.price)
  · intro X hX v
    obtain ⟨Y, hY⟩ := ordinaryStone_exists S ht.valid
    obtain ⟨Z, hZ⟩ := ordinaryStone_exists S hs.valid
    simpa only [LinearMap.add_apply, Submodule.coe_add] using
      ordinary_graph_add S ht.valid hs.valid hY hZ hX (ht.stone Y hY v) (hs.stone Z hZ v)
  · intro h hh hhW
    rw [pair_add_left ht.valid hs.valid hh, Complex.add_im, mul_add]
    exact (ht.deriv h hh hhW).fun_add (hs.deriv h hh hhW)

theorem smul (ht : NewtonJetLine S f t D U C) (a : ℝ) :
    NewtonJetLine S f (a • t) (a • D) ((a : ℂ) • U) (|a| * C) := by
  refine ⟨line_valid ht.valid a, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [weightAmp_real_smul]
    exact line_valid (ht.weighted k) a
  · rw [weightAmp_real_smul, normAmp_real_smul a (ht.weighted 321)]
    exact mul_le_mul_of_nonneg_left ht.price (abs_nonneg a)
  · intro X hX v
    obtain ⟨Y, hY⟩ := ordinaryStone_exists S ht.valid
    rw [LinearMap.smul_apply, Submodule.coe_smul, Complex.coe_smul]
    exact ordinary_graph_real_smul S a hY hX (ht.stone Y hY v)
  · intro h hh hhW
    rw [pairAmp_im_real_smul, show -2 * (a * (pairAmp D h).im) =
      a * (-2 * (pairAmp D h).im) by ring]
    exact (ht.deriv h hh hhW).const_mul a

theorem mul (ht : NewtonJetLine S f t D U C) (hs : NewtonJetLine S f s E V C') :
    NewtonJetLine S f (t*s) (t f • E + s f • D) ((t f : ℂ) • V + (s f : ℂ) • U)
      (|t f| * C' + |s f| * C) := by
  let hFrozen := (hs.smul (t f)).add (ht.smul (s f))
  refine ⟨hFrozen.valid, hFrozen.weighted, hFrozen.price, hFrozen.stone, ?_⟩
  intro h hh hhW
  have hProduct := (ht.deriv h hh hhW).fun_mul (hs.deriv h hh hhW)
  rw [zero_smul, add_zero] at hProduct
  rw [pair_add_left (line_valid hs.valid (t f)) (line_valid ht.valid (s f)) hh,
    Complex.add_im, pairAmp_im_real_smul, pairAmp_im_real_smul]
  convert hProduct using 1
  ring

theorem const (S : Sectors H) (f : Amp) (a : ℝ) :
    NewtonJetLine (J := J) S f (fun _ => a) 0 0 0 := by
  have hZero (k : ℕ) : weightAmp (labelWeight k) 0 = 0 := by
    funext l
    exact smul_zero _
  refine ⟨zero_amplitude, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [hZero]
    exact zero_amplitude
  · rw [hZero, normAmp_zero]
  · intro X hX v
    apply (hX.2 _ _).mp
    simpa only [smul_zero, S.displacement_zero, LinearMap.zero_apply, Submodule.coe_zero]
      using hasDerivAt_const (0 : ℝ) v.val
  · intro h _ _
    have hPair : pairAmp 0 h = 0 := by simp [pairAmp]
    simpa only [hPair, Complex.zero_im, mul_zero] using hasDerivAt_const (0 : ℝ) a

theorem mono (ht : NewtonJetLine S f t D U C) (hC : C ≤ C') :
    NewtonJetLine S f t D U C' :=
  ⟨ht.valid, ht.weighted, ht.price.trans hC, ht.stone, ht.deriv⟩

end NewtonJetLine
end QG.Scalar.Fields
