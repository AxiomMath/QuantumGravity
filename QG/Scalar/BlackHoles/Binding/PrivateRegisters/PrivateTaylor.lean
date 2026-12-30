import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMomentum
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralSpectral
import QG.Spectral.Continuous
import QG.Boson.Cylinder
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Cartesian moment multipliers and the uniform recoil Taylor remainder on the physical ball. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.PrivateTaylor

open QG.ScalarModel QG.ScalarModel.BH QG.Recognition
open private physical_momentum from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMomentum
open private actualSectors charges_bounded_eq from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralSpectral
open private boundedAdd boundedSmul bbSub boundedSub from QG.Spectral.Continuous

/-- An ordered Cartesian monomial of degree at most `k`. -/
abbrev Moment (k : ℕ) := Σ r : Fin (k + 1), Fin r.val → Fin 3

/-- The closed physical momentum ball, in the units of `Body.momentum`. -/
def ball (L : ℝ) : Set Space3 := {p | ‖p‖ ≤ L}

private theorem ball_measurable (L : ℝ) : MeasurableSet (ball L) :=
  measurableSet_le measurable_id.norm measurable_const

/-- Physical momentum in the original joint charge coordinates. -/
def momentum (c : Constants) (q : Four) : Space3 := (c.length / c.hbar) • q.2

private theorem momentum_measurable (c : Constants) : Measurable (momentum c) :=
  (measurable_const (a := c.length / c.hbar)).smul
    (measurable_snd (α := ℝ) (β := Space3))

variable {c : Constants} (x : Realized c) {k : ℕ}

/-- The Cartesian multiplier set equal to zero off the closed momentum ball. -/
def monomialSymbol (L : ℝ) (a : Moment k) (p : Space3) : ℂ :=
  if p ∈ ball L then ∏ i, (p (a.2 i) : ℂ) else 0

private theorem monomialSymbol_norm (L : ℝ) (a : Moment k) (hL : 0 ≤ L) (p : Space3) :
    ‖monomialSymbol L a p‖ ≤ L ^ a.1.val := by
  by_cases hp : p ∈ ball L
  · rw [monomialSymbol, ite_eq_left hp, norm_prod]
    calc
      _ ≤ ∏ _ : Fin a.1.val, L := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun i _ => (Complex.norm_real _).le.trans ((PiLp.norm_apply_le p (a.2 i)).trans hp))
      _ = _ := by simp
  · simp [monomialSymbol, hp, pow_nonneg hL]

private theorem monomialSymbol_bb (L : ℝ) (a : Moment k) : IsBoundedBorel (monomialSymbol L a) := by
  refine ⟨?_, (max 0 L) ^ a.1.val, fun p => ?_⟩
  · apply Measurable.ite (ball_measurable L) _ measurable_const
    exact Finset.measurable_prod _ fun i _ =>
      Complex.continuous_ofReal.measurable.comp (PiLp.continuous_apply 2 _ (a.2 i)).measurable
  · by_cases hp : p ∈ ball L
    · have hL : 0 ≤ L := (norm_nonneg p).trans hp
      simpa only [max_eq_right hL] using monomialSymbol_norm L a hL p
    · simp [monomialSymbol, hp, pow_nonneg (le_max_left 0 L)]

/-- Bounded functional calculus on the original Fock carrier. -/
def monomial (L : ℝ) (a : Moment k) : Op x.H :=
  x.F.charge.bounded (monomialSymbol L a ∘ momentum c)

theorem monomial_norm (L : ℝ) (a : Moment k) (hL : 0 ≤ L) :
    ‖monomial x L a‖ ≤ L ^ a.1.val :=
  boundedNorm _ (QG.Boson.bb_comp (monomialSymbol_bb L a) (momentum_measurable c))
    (pow_nonneg hL _) (fun q => monomialSymbol_norm L a hL (momentum c q))

private theorem multiplier_wave {f : Space3 → ℂ} (hf : IsBoundedBorel f) (n : ℕ) (v : x.H.E) :
    ∀ᵐ q : Shell n ∂volume, x.F.wave n (x.F.charge.bounded (f ∘ momentum c) v) q =
      f (Body.momentum c q) • x.F.wave n v q := by
  have hb := QG.Boson.bb_comp hf (momentum_measurable c)
  rw [charges_bounded_eq x hb]
  simpa only [Function.comp_apply, momentum, physical_momentum, actualSectors] using
    (actualSectors x).charge_bounded (hbar := c.hbar) hb n v

theorem monomial_wave (L : ℝ) (a : Moment k) (n : ℕ) (v : x.H.E) :
    ∀ᵐ q : Shell n ∂volume, x.F.wave n (monomial x L a v) q =
      monomialSymbol L a (Body.momentum c q) • x.F.wave n v q :=
  multiplier_wave x (monomialSymbol_bb L a) n v

private def signedI (positive : Bool) : ℂ := if positive then Complex.I else -Complex.I

private def exponent (positive : Bool) (X p : Space3) : ℂ :=
  signedI positive * (⟪X, p⟫_ℝ : ℂ)

/-- The positive and negative spatial recoil phases. -/
def phase (positive : Bool) (X p : Space3) : ℂ := Complex.exp (exponent positive X p)

private theorem phase_bb (positive : Bool) (X : Space3) : IsBoundedBorel (phase positive X) := by
  refine ⟨?_, 1, fun p => ?_⟩
  · exact Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (continuous_const.inner continuous_id).measurable))
  · cases positive
    · simpa only [phase, exponent, signedI, Bool.false_eq_true, ite_false,
        neg_mul, Complex.ofReal_neg, mul_neg] using (Complex.norm_exp_I_mul_ofReal (-⟪X, p⟫_ℝ)).le
    · exact (Complex.norm_exp_I_mul_ofReal ⟪X, p⟫_ℝ).le

/-- The exact recoil phase as a bounded operator on the original Fock carrier. -/
def phaseOp (positive : Bool) (X : Space3) : Op x.H :=
  x.F.charge.bounded (phase positive X ∘ momentum c)

/-- The two recoil signs are the original spatial charge characters at opposite labels. -/
theorem phaseOp_character (positive : Bool) (X : Space3) :
    phaseOp x positive X = x.F.charge.bounded
      (character c.hbar (0, if positive then -(c.length • X) else c.length • X)) := by
  unfold phaseOp
  congr 1
  funext q
  have hs : ⟪X, momentum c q⟫_ℝ = ⟪c.length • X, q.2⟫_ℝ / c.hbar := by
    rw [momentum, real_inner_smul_right, real_inner_smul_left]
    ring
  cases positive <;>
    simp [Function.comp_apply, phase, exponent, signedI, character, hs, neg_div]

theorem phase_wave (positive : Bool) (X : Space3) (n : ℕ) (v : x.H.E) :
    ∀ᵐ q : Shell n ∂volume, x.F.wave n (phaseOp x positive X v) q =
      phase positive X (Body.momentum c q) • x.F.wave n v q :=
  multiplier_wave x (phase_bb positive X) n v

/-- The spatial coefficient of the ordered Taylor monomial. -/
def coefficient (positive : Bool) (X : Space3) (a : Moment k) : ℂ :=
  signedI positive ^ a.1.val / (a.1.val.factorial : ℂ) * ∏ i, (X (a.2 i) : ℂ)

private theorem taylor_symbol (positive : Bool) (X p : Space3) (L : ℝ) (k : ℕ)
    (hp : p ∈ ball L) :
    ∑ a : Moment k, coefficient positive X a * monomialSymbol L a p =
      ∑ r ∈ Finset.range (k+1), exponent positive X p ^ r / (r.factorial : ℂ) := by
  have hdot : (⟪X, p⟫_ℝ : ℂ) = ∑ i : Fin 3, (X i : ℂ) * (p i : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dotProduct]
    simp only [star_trivial, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range
    (fun r => exponent positive X p ^ r / (r.factorial : ℂ))]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [coefficient, monomialSymbol, ite_eq_left hp, exponent, hdot, mul_pow]
  calc
    _ = (signedI positive ^ r.val / (r.val.factorial : ℂ)) *
        ∑ b : Fin r.val → Fin 3, ∏ i, (X (b i) : ℂ) * (p (b i) : ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.prod_mul_distrib, mul_assoc]
    _ = _ := by
      rw [← Fintype.sum_pow (fun j : Fin 3 => (X j : ℂ) * (p j : ℂ)) r.val]
      ring

private theorem exp_half_le_two : Real.exp (1/2 : ℝ) ≤ 2 := by
  rw [Real.exp_half]
  exact (Real.sqrt_le_iff).mpr ⟨by norm_num, Real.exp_one_lt_three.le.trans (by norm_num)⟩

private theorem phase_remainder (L : ℝ) (positive : Bool) (X p : Space3) (k : ℕ)
    (hsmall : ‖X‖ * L ≤ 1/2) (hp : p ∈ ball L) :
    ‖phase positive X p - ∑ a : Moment k, coefficient positive X a * monomialSymbol L a p‖ ≤
      2 * (‖X‖ * L) ^ (k+1) := by
  have hnorm : ‖exponent positive X p‖ ≤ ‖X‖ * L := by
    rw [exponent, norm_mul, show ‖signedI positive‖ = 1 by cases positive <;> simp [signedI],
      one_mul, Complex.norm_real]
    exact (norm_inner_le_norm X p).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg X))
  rw [taylor_symbol positive X p L k hp, phase]
  calc
    _ ≤ ‖exponent positive X p‖ ^ (k+1) * Real.exp ‖exponent positive X p‖ :=
      Complex.norm_exp_sub_sum_le_norm_mul_exp _ _
    _ ≤ _ := by
      rw [mul_comm (2 : ℝ)]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnorm _)
        ((Real.exp_le_exp.mpr (hnorm.trans hsmall)).trans exp_half_le_two)
        (Real.exp_pos _).le (pow_nonneg ((norm_nonneg _).trans hnorm) _)

private theorem bounded_sum {ι : Type*} (s : Finset ι) (f : ι → Four → ℂ)
    (hf : ∀ i, IsBoundedBorel (f i)) (v : x.H.E) :
    IsBoundedBorel (∑ i ∈ s, f i) ∧
      x.F.charge.bounded (∑ i ∈ s, f i) v = ∑ i ∈ s, x.F.charge.bounded (f i) v := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨bbConst 0, by simpa only [zero_smul] using boundedSmul x.F.charge 0 bbOne v⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, boundedAdd x.F.charge (hf i) ih.1, ih.2]
    exact ⟨bbAdd (hf i) ih.1, trivial⟩

/-- Uniform expansion of either recoil sign on every vector fixed by the physical momentum cut. -/
theorem taylor_remainder (L : ℝ) (positive : Bool) (X : Space3) (k : ℕ) (v : x.H.E)
    (hL : 0 ≤ L) (hsmall : ‖X‖ * L ≤ 1/2) (hv : RowMomentum.cut x (ball L) v = v) :
    ‖phaseOp x positive X v - ∑ a : Moment k, coefficient positive X a • monomial x L a v‖ ≤
      2 * (‖X‖ * L) ^ (k+1) * ‖v‖ := by
  let S := momentum c ⁻¹' ball L
  let f := phase positive X ∘ momentum c
  let g (a : Moment k) := coefficient positive X a • (monomialSymbol L a ∘ momentum c)
  let G := ∑ a : Moment k, g a
  have hf : IsBoundedBorel f := QG.Boson.bb_comp (phase_bb positive X) (momentum_measurable c)
  have hg (a : Moment k) : IsBoundedBorel (g a) :=
    bbSmul _ (QG.Boson.bb_comp (monomialSymbol_bb L a) (momentum_measurable c))
  obtain ⟨hG, he⟩ := bounded_sum x Finset.univ g hg v
  have hpoly : x.F.charge.bounded G v =
      ∑ a : Moment k, coefficient positive X a • monomial x L a v := by
    rw [show G = ∑ a, g a from rfl, he]
    exact Finset.sum_congr rfl fun a _ => boundedSmul x.F.charge _
      (QG.Boson.bb_comp (monomialSymbol_bb L a) (momentum_measurable c)) v
  have hS : MeasurableSet S := momentum_measurable c (ball_measurable L)
  have hc : x.F.charge.bounded (ind S) v = v := (congrArg (fun T : Op x.H => T v)
    (boundedInd x.F.charge hS)).trans hv
  have hR := bbMul (bbSub hf hG) (indBB hS)
  have hEq : x.F.charge.bounded ((f - G) * ind S) v =
      phaseOp x positive X v - ∑ a : Moment k, coefficient positive X a • monomial x L a v := by
    rw [← boundedMul x.F.charge (bbSub hf hG) (indBB hS), hc,
      boundedSub x.F.charge hf hG, hpoly]
    rfl
  rw [← hEq]
  refine (x.F.charge.bounded ((f - G) * ind S)).le_opNorm v |>.trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
  apply boundedNorm _ hR (mul_nonneg (by norm_num) (pow_nonneg (mul_nonneg (norm_nonneg X) hL) _))
  intro q
  by_cases hq : q ∈ S
  · simp only [Pi.mul_apply, ind, Set.indicator_of_mem hq, Pi.one_apply, mul_one, Pi.sub_apply,
      f, Finset.sum_apply, g, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    exact phase_remainder L positive X (momentum c q) k hsmall hq
  · simp only [Pi.mul_apply, ind, Set.indicator_of_notMem hq, mul_zero, norm_zero]
    positivity


end QG.Scalar.Binding.PrivateTaylor
