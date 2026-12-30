import QG.Scalar.Measurements.Area.Multipoles.SolidHarmonicBasis
import QG.Scalar.BlackHoles.Evaporation.Observations.EarGram
import QG.Boson.WhiteActions
import QG.Boson.AmpSpace
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Volume V, `sp:V:det`. Cartesian translation, half-density norm and angular cutoff. -/

noncomputable section

open Filter MeasureTheory Set MvPolynomial
open scoped Classical Topology InnerProductSpace ENNReal

namespace QG.Scalar.Evaporation.TerminalAngularTranslation

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Scalar.Laboratory QG.Scalar.Barriers

/-- Truncation through degree `d` of the scalar unitary phase. -/
def phaseTaylor (d : ℕ) (a : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (d + 1), (Complex.I * (a : ℂ)) ^ j / (j.factorial : ℂ)

def factorialError (d : ℕ) (B : ℝ) : ℝ :=
  B ^ (d + 1) / ((d + 1).factorial : ℝ)

/-- The whole Taylor path has unit modulus, giving the factorial bound
even when the argument is large. -/
theorem phaseTaylor_error (d : ℕ) (a : ℝ) :
    ‖cis a - phaseTaylor d a‖ ≤ factorialError d |a| := by
  let z : ℂ := Complex.I * (a : ℂ)
  let F (t : ℝ) := Complex.exp (z * (t : ℂ))
  have hder (j : ℕ) (t : ℝ) :
      HasDerivAt (fun s : ℝ => z ^ j * F s) (z ^ (j + 1) * F t) t := by
    have hc : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t :=
      Complex.ofRealCLM.hasDerivAt
    have h := ((hc.const_mul z).cexp).const_mul (z ^ j)
    simpa only [F, mul_one, pow_succ, mul_assoc, mul_comm (F t) z] using h
  have hd (j : ℕ) : iteratedDeriv j F = fun t => z ^ j * F t := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      exact funext (fun t => (hder j t).deriv)
  have hF : ContDiff ℝ (d + 1 : ℕ) F := by
    apply contDiff_nat_iff_iteratedDeriv.mpr
    constructor
    · intro j _
      rw [hd]
      unfold F
      fun_prop
    · intro j _
      rw [hd]
      exact fun t => (hder j t).differentiableAt
  have hI : (0 : ℝ) ≤ 1 := zero_le_one
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hdw (j : ℕ) (hj : j ≤ d + 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin j F (Icc (0 : ℝ) 1) t = z ^ j * F t := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hU ((hF.of_le (by exact_mod_cast hj)).contDiffAt) ht,
      hd]
  have hpoly : taylorWithinEval F d (Icc (0 : ℝ) 1) 0 1 = phaseTaylor d a := by
    rw [taylor_within_apply, phaseTaylor]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hdw j (by have := Finset.mem_range.mp hj; omega) 0 ⟨le_rfl, hI⟩]
    simp [F, z, div_eq_mul_inv, Complex.real_smul, mul_comm]
  have hTaylor := taylor_integral_remainder (n := d) (x := (1 : ℝ)) (x₀ := 0)
    (show ContDiffOn ℝ (d + 1 : ℕ) F (uIcc (0 : ℝ) 1) from
      uIcc_of_le hI ▸ hF.contDiffOn)
  rw [uIcc_of_le hI, hpoly] at hTaylor
  have hOne : F 1 = cis a := by simp [F, z, cis]
  rw [← hOne, hTaylor]
  let g (t : ℝ) := ((1 - t) ^ d / (d.factorial : ℝ)) * |a| ^ (d + 1)
  have hbound : ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖((1 - t) ^ d / (d.factorial : ℝ)) •
        iteratedDerivWithin (d + 1) F (Icc 0 1) t‖ ≤ g t := by
    intro t ht
    have hFt : ‖F t‖ = 1 := by
      have he : F t = cis (a * t) := by simp [F, z, cis, mul_assoc]
      exact he ▸ Complex.norm_exp_I_mul_ofReal (a * t)
    rw [hdw (d + 1) le_rfl t ⟨ht.1.le, ht.2⟩, norm_smul, norm_mul, norm_pow, hFt,
      mul_one, Real.norm_of_nonneg (by positivity [sub_nonneg.mpr ht.2])]
    simp [g, z, Real.norm_eq_abs]
  have hg : IntervalIntegrable g volume 0 1 :=
    (show Continuous g by unfold g; fun_prop).intervalIntegrable _ _
  refine (intervalIntegral.norm_integral_le_of_norm_le hI
    (Eventually.of_forall hbound) hg).trans_eq ?_
  have hint : (∫ t in (0 : ℝ)..1, (1 - t)^d) = (1 : ℝ) / (d + 1) := by
    rw [intervalIntegral.integral_comp_sub_left (f := fun y : ℝ => y ^ d),
      sub_self, sub_zero, integral_pow]
    simp
  unfold g factorialError
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, hint,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  rw [div_div, mul_comm (1 / _), mul_one_div]

/-- The sign in `Boson.spaceAmp` is the negative spatial Fourier sign. -/
def translationArgument (X : Space3) (h : ℝ) (n : Angle) : ℝ :=
  -(h * ⟪X, n.val⟫_ℝ)

theorem spaceAmp_polar (X : Space3) (f : Amp) (h : ℝ) (n : Angle) (a : Component) :
    QG.Boson.spaceAmp X f (h • n.val) a =
      cis (translationArgument X h n) * f (h • n.val) a := by
  simp [QG.Boson.spaceAmp, translationArgument, cis, real_inner_smul_right, mul_neg, neg_mul]

theorem translationArgument_abs_le (X : Space3) (h : ℝ) (n : Angle) :
    |translationArgument X h n| ≤ |h| * ‖X‖ := by
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  rw [translationArgument, abs_neg, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg h)
  simpa only [hn, mul_one] using abs_real_inner_le_norm X n.val

theorem factorialError_mono (d : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    factorialError d a ≤ factorialError d b :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hab _) (by positivity)

def taylorDegree (R : ℝ) : ℕ := ⌊R ^ (1 / 3 : ℝ) / 2⌋₊

def angularCut (R : ℝ) : ℕ := ⌊R ^ (1 / 3 : ℝ)⌋₊

/-- Literal rounded detector budget, allowing any overhead in the input
Cartesian degree to be included in `b`. -/
theorem taylorDegree_add_le_angularCut {R : ℝ} (hR : 0 ≤ R) {b : ℕ}
    (hb : b ≤ taylorDegree R) :
    b + taylorDegree R ≤ angularCut R := by
  have hScale : 0 ≤ R ^ (1 / 3 : ℝ) := Real.rpow_nonneg hR _
  have hd : (taylorDegree R : ℝ) ≤ R ^ (1 / 3 : ℝ) / 2 :=
    Nat.floor_le (by positivity)
  have hb' : (b : ℝ) ≤ (taylorDegree R : ℝ) := by exact_mod_cast hb
  apply (Nat.le_floor_iff hScale).2
  push_cast
  linarith

private theorem factorialError_le_exp {B : ℝ} (hB : 0 ≤ B) (d : ℕ) :
    factorialError d B ≤ Real.exp (2 * B - ((d + 1 : ℕ) : ℝ) * Real.log 2) := by
  let n := d + 1
  have hn : (0 : ℝ) < 2 ^ n := by positivity
  have hpow : Real.exp ((n : ℝ) * Real.log 2) = (2 : ℝ) ^ n := by
    rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
  change B ^ n / (n.factorial : ℝ) ≤ _
  rw [Real.exp_sub, hpow, le_div_iff₀ hn]
  have h := Real.pow_div_factorial_le_exp (x := 2 * B) (by positivity) n
  rwa [mul_pow, mul_div_assoc, mul_comm ((2 : ℝ) ^ n)] at h

/-- Rapid decay uniformly in every family with the detector's subpower
bound for the phase argument. -/
theorem factorialError_rapid {B : ℝ → ℝ} (hB : subpower atTop id B (1 / 4)) :
    rapid atTop id (fun R => factorialError (taylorDegree R) |B R|) := by
  have hscale : ∀ᶠ R : ℝ in atTop, |B R| ≤ R ^ (7 / 24 : ℝ) := by
    simpa only [id_eq, show (1 / 4 : ℝ) + 1 / 24 = 7 / 24 by norm_num] using
      hB (1 / 24) (by norm_num)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < Real.log 2 / 4 := by positivity
  have hsmall : ∀ᶠ R : ℝ in atTop, R ^ (-(1 / 24 : ℝ)) < Real.log 2 / 8 :=
    (tendsto_rpow_neg_atTop (y := 1 / 24) (by norm_num)).eventually
      (gt_mem_nhds (by positivity))
  have hExp : ∀ᶠ R : ℝ in atTop, factorialError (taylorDegree R) |B R| ≤
      Real.exp (-(Real.log 2 / 4) * R ^ (1 / 3 : ℝ)) := by
    filter_upwards [hscale, hsmall, eventually_ge_atTop (1 : ℝ)] with R hRbound hRs hR
    have hRpos : 0 < R := by linarith
    have hDecomp : R ^ (7 / 24 : ℝ) = R ^ (1 / 3 : ℝ) * R ^ (-(1 / 24 : ℝ)) := by
      rw [← Real.rpow_add hRpos]
      congr 1
      norm_num
    have hN : R ^ (1 / 3 : ℝ) / 2 < (taylorDegree R : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hsmall' := mul_le_mul_of_nonneg_left hRs.le (Real.rpow_nonneg hRpos.le (1 / 3 : ℝ))
    have hN' := mul_le_mul_of_nonneg_right hN.le hlog.le
    refine (factorialError_le_exp (abs_nonneg _) _).trans (Real.exp_le_exp.mpr ?_)
    rw [Nat.cast_add, Nat.cast_one]
    rw [hDecomp] at hRbound
    nlinarith only [hRbound, hsmall', hN']
  intro p _hp
  refine ⟨1, zero_lt_one, ?_⟩
  have ht : Tendsto (fun R : ℝ => R ^ (1 / 3 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hdom := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (3 * p) (Real.log 2 / 4) hc).comp ht).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hExp, hdom, eventually_ge_atTop (1 : ℝ)] with R hE hd hR
  have hRpos : 0 < R := by linarith
  have hpow : (R ^ (1 / 3 : ℝ)) ^ (3 * p) = R ^ p := by
    rw [← Real.rpow_mul hRpos.le]
    congr 1
    ring
  change (R ^ (1 / 3 : ℝ)) ^ (3 * p) * Real.exp (-(Real.log 2 / 4) * R ^ (1 / 3 : ℝ)) < 1 at hd
  rw [hpow] at hd
  simp only [id_eq, one_mul, abs_of_nonneg (Real.rpow_nonneg hRpos.le _),
    abs_of_nonneg (show 0 ≤ factorialError (taylorDegree R) |B R| by unfold factorialError; positivity)]
  refine hE.trans ?_
  rw [Real.rpow_neg hRpos.le, ← one_div]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hRpos p)).2
  rw [mul_comm]
  exact hd.le

/-- Fixed Cartesian or representation-degree overheads fit under the
half-cut for every subpower family of incoming degrees. -/
theorem subpower_add_le_taylorDegree {b : ℝ → ℕ} (hb : subpower atTop id (fun R => b R) 0)
    (k : ℕ) : ∀ᶠ R : ℝ in atTop, b R + k ≤ taylorDegree R := by
  have hb' : ∀ᶠ R : ℝ in atTop, (b R : ℝ) ≤ R ^ (1 / 6 : ℝ) := by
    simpa only [id_eq, zero_add, Nat.abs_cast] using
      hb (1 / 6) (by norm_num)
  have ht : Tendsto (fun R : ℝ => R ^ (1 / 6 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [hb', ht.eventually_ge_atTop (2 * (1 + (k : ℝ))),
    eventually_ge_atTop (1 : ℝ)] with R hbR htR hR
  have hR₀ : 0 ≤ R := by linarith
  have htOne : 1 ≤ R ^ (1 / 6 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hp : R ^ (1 / 3 : ℝ) = (R ^ (1 / 6 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR₀]
    congr 1
    norm_num
  apply (Nat.le_floor_iff (show 0 ≤ R ^ (1 / 3 : ℝ) / 2 by positivity)).2
  push_cast
  rw [hp]
  nlinarith only [hbR, mul_le_mul_of_nonneg_left htR
    (show 0 ≤ R ^ (1 / 6 : ℝ) by positivity),
    mul_le_mul_of_nonneg_left htOne (Nat.cast_nonneg (α := ℝ) k)]

/-- Complex span of the actual scalar harmonics through degree `L`. -/
def scalarCutSpan (L : ℕ) : Submodule ℂ (Angle → ℂ) :=
  Submodule.span ℂ (Set.range fun i : {i : SolidHarmonicIndex // i.1 ≤ L} =>
    fun n => (solidHarmonic i.val n : ℂ))

private def complexRestriction : CartesianPolynomial →ₐ[ℝ] (Angle → ℂ) where
  toFun P n := (restrictSpherePolynomial P n : ℂ)
  map_one' := by ext n; simp
  map_mul' P Q := by ext n; simp
  map_zero' := by ext n; simp
  map_add' P Q := by ext n; simp
  commutes' a := by
    ext n
    change ((restrictSpherePolynomial (MvPolynomial.C a)) n : ℂ) = (a : ℂ)
    rw [show MvPolynomial.C a = algebraMap ℝ CartesianPolynomial a from rfl, AlgHom.commutes]
    rfl

private theorem complexRestriction_radius : complexRestriction radiusSquared = 1 := by
  ext n
  have h : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  change (MvPolynomial.eval (fun i => n.val i) radiusSquared : ℂ) = 1
  rw [radiusSquared, map_sum]
  simp only [map_pow, eval_X]
  rw [← EuclideanSpace.real_norm_sq_eq n.val, h, one_pow, Complex.ofReal_one]

private theorem restrict_harmonic_mem_scalarCutSpan {L l : ℕ} (hl : l ≤ L)
    (P : HarmonicPolynomial l) :
    complexRestriction P.val.val ∈ scalarCutSpan L := by
  let incl : HarmonicPolynomial l →ₗ[ℝ] (Angle → ℂ) :=
    complexRestriction.toLinearMap.comp
      ((homogeneousSubmodule Axis ℝ l).subtype.comp (homogeneousLaplacian l).ker.subtype)
  have he (i : Fin (2 * l + 1)) : incl (normalizedHarmonicBasis l i) =
      (fun n => (solidHarmonic ⟨l, i⟩ n : ℂ)) := rfl
  change incl P ∈ (scalarCutSpan L).restrictScalars ℝ
  rw [← (normalizedHarmonicBasis l).sum_repr P, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul, he]
  exact ((scalarCutSpan L).restrictScalars ℝ).smul_mem _ (Submodule.subset_span
    (show (fun n => (solidHarmonic ⟨l, i⟩ n : ℂ)) ∈ _ from ⟨⟨⟨l, i⟩, hl⟩, rfl⟩))

private theorem restrict_homogeneous_mem_scalarCutSpan (L l : ℕ) (hl : l ≤ L)
    (P : CartesianPolynomial) (hP : P.IsHomogeneous l) :
    complexRestriction P ∈ scalarCutSpan L := by
  induction l using Nat.strong_induction_on generalizing P with
  | h l ih =>
    by_cases hsmall : l < 2
    · obtain ⟨H, hH⟩ := harmonicPolynomial_of_degree_lt_two hsmall P hP
      rw [← hH]
      exact restrict_harmonic_mem_scalarCutSpan hl H
    · have he : l - 2 + 2 = l := by omega
      obtain ⟨H, Q, hQ, hEq⟩ := homogeneous_fischer_split (l - 2) P (he ▸ hP)
      rw [hEq, map_add, map_mul, complexRestriction_radius, one_mul]
      exact (scalarCutSpan L).add_mem (restrict_harmonic_mem_scalarCutSpan (by omega) H)
        (ih (l - 2) (by omega) (by omega) Q hQ)

/-- Fischer splitting preserves the finite degree bound after restriction. -/
theorem restrict_polynomial_mem_scalarCutSpan {L : ℕ} (P : CartesianPolynomial)
    (hP : P.totalDegree ≤ L) :
    (fun n => (restrictSpherePolynomial P n : ℂ)) ∈ scalarCutSpan L := by
  change complexRestriction P ∈ scalarCutSpan L
  rw [← sum_homogeneousComponent P, map_sum]
  apply Submodule.sum_mem
  intro j hj
  have hj' := Finset.mem_range.mp hj
  exact restrict_homogeneous_mem_scalarCutSpan L j (by omega) _
    (homogeneousComponent_isHomogeneous j P)

private def cartesianLinear (X : Space3) (h : ℝ) : CartesianPolynomial :=
  ∑ i : Axis, MvPolynomial.C (-h * X i) * MvPolynomial.X i

private theorem cartesianLinear_homogeneous (X : Space3) (h : ℝ) :
    (cartesianLinear X h).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro i _
  exact isHomogeneous_C_mul_X _ _

private theorem cartesianLinear_apply (X : Space3) (h : ℝ) (n : Angle) :
    restrictSpherePolynomial (cartesianLinear X h) n = translationArgument X h n := by
  change MvPolynomial.eval (fun i => n.val i) (cartesianLinear X h) =
    translationArgument X h n
  unfold cartesianLinear translationArgument
  simp only [map_sum, map_mul, eval_C, eval_X]
  rw [PiLp.inner_apply, ← neg_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_assoc, mul_comm]

/-- Each Taylor term of degree `j` multiplies the incoming polynomial
by a homogeneous Cartesian polynomial of degree `j`. -/
theorem phaseTaylor_mul_polynomial_mem {L b d : ℕ} (hL : b + d ≤ L)
    (X : Space3) (h : ℝ) (P : CartesianPolynomial) (hP : P.totalDegree ≤ b) :
    (fun n => phaseTaylor d (translationArgument X h n) *
      (restrictSpherePolynomial P n : ℂ)) ∈ scalarCutSpan L := by
  let A := cartesianLinear X h
  have he : (fun n => phaseTaylor d (translationArgument X h n) *
      (restrictSpherePolynomial P n : ℂ)) =
      ∑ j ∈ Finset.range (d + 1), ((Complex.I ^ j) / (j.factorial : ℂ)) •
        complexRestriction (A ^ j * P) := by
    funext n
    simp only [phaseTaylor, Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, complexRestriction, AlgHom.coe_mk,
      RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, A, cartesianLinear_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow]
    ring
  rw [he]
  apply Submodule.sum_mem
  intro j hj
  apply Submodule.smul_mem
  apply restrict_polynomial_mem_scalarCutSpan
  have hj' := Finset.mem_range.mp hj
  have hA : A.totalDegree ≤ 1 := (cartesianLinear_homogeneous X h).totalDegree_le
  calc
    _ ≤ (A ^ j).totalDegree + P.totalDegree := totalDegree_mul _ _
    _ ≤ j * A.totalDegree + b := add_le_add (totalDegree_pow _ _) hP
    _ ≤ L := by
      have hd' := Nat.mul_le_mul_left j hA
      omega

theorem phaseTaylor_mul_canonical_scalar_mem {R h : ℝ} (hR : 0 ≤ R) (X : Space3)
    (i : SolidHarmonicIndex) (hi : i.1 ≤ taylorDegree R) :
    (fun n => phaseTaylor (taylorDegree R) (translationArgument X h n) *
      (modes.Y i.1 i.2 n.val : ℂ)) ∈ scalarCutSpan (angularCut R) := by
  have hP : (normalizedHarmonicPolynomial i.1 i.2).val.val.totalDegree ≤ i.1 :=
    (normalizedHarmonicPolynomial i.1 i.2).val.property.totalDegree_le
  exact phaseTaylor_mul_polynomial_mem (taylorDegree_add_le_angularCut hR hi) X h _ hP

/-- Product of the canonical solid-angle measure and the positive radial
Lebesgue measure after the radial half-density conjugation. -/
def radialAngularMeasure : Measure (Angle × Ioi (0 : ℝ)) :=
  solid.prod (volume.comap Subtype.val)

abbrev RadialAngularProfile := Angle × Ioi (0 : ℝ) → EuclideanSpace ℂ Component

/-- Use the Euclidean sum over the actual scalar and Cartesian tensor
components, as in `pairAmp`. -/
def radialHalfDensity (f : Amp) : RadialAngularProfile :=
  fun p => WithLp.toLp 2 (fun a => (p.2.val : ℂ) * f (p.2.val • p.1.val) a)

def translatedProfile (X : Space3) (f : RadialAngularProfile) : RadialAngularProfile :=
  fun p => cis (translationArgument X p.2.val p.1) • f p

def taylorProfile (d : ℕ) (X : Space3) (f : RadialAngularProfile) : RadialAngularProfile :=
  fun p => phaseTaylor d (translationArgument X p.2.val p.1) • f p

theorem radialHalfDensity_spaceAmp (X : Space3) (f : Amp) :
    radialHalfDensity (QG.Boson.spaceAmp X f) = translatedProfile X (radialHalfDensity f) := by
  funext p
  ext a
  change (p.2.val : ℂ) * QG.Boson.spaceAmp X f (p.2.val • p.1.val) a =
    cis (translationArgument X p.2.val p.1) * ((p.2.val : ℂ) * f (p.2.val • p.1.val) a)
  rw [spaceAmp_polar, mul_left_comm]

private theorem continuous_radialArgument (X : Space3) :
    Continuous (fun p : Angle × Ioi (0 : ℝ) => translationArgument X p.2.val p.1) := by
  unfold translationArgument
  fun_prop

/-- At fixed upper phase budget, the full scalar/TT radial-angular L²
error is bounded by the factorial remainder times the original norm. -/
theorem translationL2_error (d : ℕ) (X : Space3) {B : ℝ} (hB : 0 ≤ B)
    {f : RadialAngularProfile} (hf : MemLp f 2 radialAngularMeasure)
    (hs : ∀ᵐ p ∂radialAngularMeasure, p.2.val * ‖X‖ ≤ B ∨ f p = 0) :
    ∃ he : MemLp (translatedProfile X f - taylorProfile d X f) 2 radialAngularMeasure,
      ‖he.toLp _‖ ≤ factorialError d B * ‖hf.toLp f‖ := by
  let E := translatedProfile X f - taylorProfile d X f
  have hEq (p : Angle × Ioi (0 : ℝ)) : E p =
      (cis (translationArgument X p.2.val p.1) -
        phaseTaylor d (translationArgument X p.2.val p.1)) • f p := by
    simp only [E, Pi.sub_apply, translatedProfile, taylorProfile, sub_smul]
  have hm : AEStronglyMeasurable E radialAngularMeasure := by
    have hc : Continuous (fun p : Angle × Ioi (0 : ℝ) =>
        cis (translationArgument X p.2.val p.1) -
          phaseTaylor d (translationArgument X p.2.val p.1)) := by
      have hc' := continuous_radialArgument X
      unfold cis phaseTaylor
      fun_prop
    rw [show E = _ from funext hEq]
    exact hc.aestronglyMeasurable.smul hf.aestronglyMeasurable
  have hdom : ∀ᵐ p ∂radialAngularMeasure, ‖E p‖ ≤ factorialError d B * ‖f p‖ := by
    filter_upwards [hs] with p hp
    rcases hp with hp | hp
    · rw [hEq, norm_smul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply (phaseTaylor_error _ _).trans
      apply factorialError_mono _ (abs_nonneg _)
      exact (translationArgument_abs_le _ _ _).trans (by rwa [abs_of_pos p.2.property])
    · simp [hEq, hp]
  have hC : 0 ≤ factorialError d B := by unfold factorialError; positivity
  have he : MemLp E 2 radialAngularMeasure :=
    (hf.norm.const_mul (factorialError d B)).mono' hm hdom
  refine ⟨he, Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
  filter_upwards [he.coeFn_toLp, hf.coeFn_toLp, hdom] with p hp hq hd
  change ‖he.toLp E p‖ ≤ factorialError d B * ‖hf.toLp f p‖
  rw [hp, hq]
  exact hd

/-- Literal radial taper scale and translation radius of the terminal
detector. The factorial estimate is uniform over all profiles and all
translations admitted at the given radius. -/
theorem terminalTranslationL2_rapid {D : ℝ → ℝ} (hD : subpower atTop id D 0)
    (p : ℝ) (hp : 0 < p) :
    ∃ C > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ X : Space3, ‖X‖ ≤ R ^ (1 / 4 : ℝ) →
      ∀ (f : RadialAngularProfile) (hf : MemLp f 2 radialAngularMeasure),
      (∀ᵐ z ∂radialAngularMeasure,
        z.2.val ∈ Icc (1 / (R * D R)) (D R) ∨ f z = 0) →
      ∃ he : MemLp (translatedProfile X f - taylorProfile (taylorDegree R) X f) 2
          radialAngularMeasure,
        ‖he.toLp _‖ ≤ (C * R ^ (-p)) * ‖hf.toLp f‖ := by
  let B (R : ℝ) := |D R| * R ^ (1 / 4 : ℝ)
  have hB : subpower atTop id B (1 / 4) := by
    intro ε hε
    filter_upwards [hD ε hε, eventually_ge_atTop (1 : ℝ)] with R hRD hR
    have hR' : 0 < R := by linarith
    have hRD' : |D R| ≤ R ^ ε := by simpa using hRD
    simp only [id_eq, B, abs_mul, abs_abs, abs_of_nonneg (Real.rpow_nonneg hR'.le _)]
    rw [add_comm (1 / 4 : ℝ), Real.rpow_add hR']
    exact mul_le_mul_of_nonneg_right hRD' (Real.rpow_nonneg hR'.le _)
  obtain ⟨C, hC, hbound⟩ := factorialError_rapid hB p hp
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with R hR hR₁ X hX f hf hs
  have hRp : 0 ≤ R := by linarith
  have hBR : 0 ≤ B R := by unfold B; positivity
  have hs' : ∀ᵐ z ∂radialAngularMeasure, z.2.val * ‖X‖ ≤ B R ∨ f z = 0 := by
    filter_upwards [hs] with z hz
    rcases hz with hz | hz
    · exact Or.inl (mul_le_mul (hz.2.trans (le_abs_self _)) hX
        (norm_nonneg _) (abs_nonneg _))
    · exact Or.inr hz
  obtain ⟨he, heB⟩ := translationL2_error (taylorDegree R) X hBR hf hs'
  refine ⟨he, heB.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  simpa only [abs_of_nonneg hBR, id_eq, abs_of_nonneg (Real.rpow_nonneg hRp _),
    abs_of_nonneg (show 0 ≤ factorialError (taylorDegree R) (B R) by unfold factorialError; positivity)]
    using hR

private def polarPoint (p : Angle × Ioi (0 : ℝ)) : Space3 := p.2.val • p.1.val

private def radialDensity (p : Angle × Ioi (0 : ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (p.2.val ^ 2)

local instance : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

private theorem radialDensity_measurable : Measurable radialDensity := by
  unfold radialDensity
  fun_prop

local instance : SigmaFinite (volume.comap ((↑) : Ioi (0 : ℝ) → ℝ)) :=
  SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by
    rw [map_comap_subtype_coe measurableSet_Ioi]
    infer_instance)

private theorem polar_weighted_measure :
    solid.prod (Measure.volumeIoiPow 2) = radialAngularMeasure.withDensity radialDensity := by
  rw [Measure.volumeIoiPow, prod_withDensity_right (show
    Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.val ^ 2)) by fun_prop)]
  rfl

private theorem polarPoint_eq : polarPoint =
    ((↑) : ({0}ᶜ : Set Space3) → Space3) ∘ (homeomorphUnitSphereProd Space3).symm := by
  exact funext fun p => (homeomorphUnitSphereProd_symm_apply_coe Space3 p).symm

private theorem polarPoint_measurableEmbedding : MeasurableEmbedding polarPoint := by
  rw [polarPoint_eq]
  exact (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : Space3)).compl).comp
    (homeomorphUnitSphereProd Space3).symm.measurableEmbedding

private theorem polarPoint_measurePreserving :
    MeasurePreserving polarPoint (solid.prod (Measure.volumeIoiPow 2)) volume := by
  let K : Set Space3 := {0}ᶜ
  let T := homeomorphUnitSphereProd Space3
  have hK : MeasurableSet K := (measurableSet_singleton _).compl
  have hmap : ((volume : Measure Space3).comap ((↑) : K → Space3)).map ((↑) : K → Space3) =
      volume := (map_comap_subtype_coe hK volume).trans (restrict_compl_singleton 0)
  have hI : MeasurePreserving ((↑) : K → Space3) (volume.comap ((↑) : K → Space3))
      volume := ⟨measurable_subtype_coe, hmap⟩
  have hdim : Module.finrank ℝ Space3 - 1 = 2 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2
    rw [finrank_euclideanSpace_fin]
  have hT : MeasurePreserving T (volume.comap ((↑) : K → Space3))
      (solid.prod (Measure.volumeIoiPow 2)) := by
    rw [← hdim]
    exact (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd
  rw [polarPoint_eq]
  exact hI.comp (hT.symm T.toMeasurableEquiv)

private theorem radialHalfDensity_norm_sq (f : Amp) (p : Angle × Ioi (0 : ℝ)) :
    ‖radialHalfDensity f p‖ ^ 2 =
      (radialDensity p).toReal * ‖QG.Boson.packFrame f (polarPoint p)‖ ^ 2 := by
  have he : radialHalfDensity f p = (p.2.val : ℂ) • QG.Boson.packFrame f (polarPoint p) := rfl
  rw [he, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg p.2.property.le,
    radialDensity, ENNReal.toReal_ofReal (sq_nonneg _)]

private theorem Lp_norm_sq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → EuclideanSpace ℂ Component} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  let F := hf.toLp f
  change ‖F‖ ^ 2 = _
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) F F)]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), hx]

/-- The half-density isometry uses the same norm as the actual Cartesian
one-particle amplitude, including the full tensor component sum. -/
theorem radialHalfDensity_isometry {f : Amp} (hf : Amplitude f) :
    ∃ hr : MemLp (radialHalfDensity f) 2 radialAngularMeasure,
      ‖hr.toLp _‖ = normAmp f := by
  let g := QG.Boson.packFrame f
  have hg : MemLp g 2 volume := QG.Boson.packFrame_memLp f hf
  have hG := hg.comp_measurePreserving polarPoint_measurePreserving
  rw [polar_weighted_measure] at hG
  have hpos : ∀ᵐ p ∂radialAngularMeasure, radialDensity p ≠ 0 :=
    .of_forall fun p => by
      exact (ENNReal.ofReal_pos.mpr (pow_pos p.2.property 2)).ne'
  have hac := withDensity_absolutelyContinuous' radialDensity_measurable.aemeasurable hpos
  have hmeas : AEStronglyMeasurable (radialHalfDensity f) radialAngularMeasure := by
    change AEStronglyMeasurable
      (fun p : Angle × Ioi (0 : ℝ) => (p.2.val : ℂ) • (g ∘ polarPoint) p) radialAngularMeasure
    have hρ : Continuous (fun p : Angle × Ioi (0 : ℝ) => (p.2.val : ℂ)) := by fun_prop
    exact hρ.aestronglyMeasurable.smul (hG.aestronglyMeasurable.mono_ac hac)
  have htop : ∀ᵐ p ∂radialAngularMeasure, radialDensity p < ⊤ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  have hi := (integrable_withDensity_iff_integrable_smul' radialDensity_measurable htop).mp
    (hG.integrable_norm_pow (p := 2) (by decide))
  have hr : MemLp (radialHalfDensity f) 2 radialAngularMeasure :=
    (memLp_two_iff_integrable_sq_norm hmeas).2
      (hi.congr (.of_forall fun p => (radialHalfDensity_norm_sq f p).symm))
  refine ⟨hr, (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_⟩
  rw [Lp_norm_sq_integral hr]
  calc
    _ = ∫ p, ‖g (polarPoint p)‖ ^ 2 ∂(radialAngularMeasure.withDensity radialDensity) := by
      rw [integral_withDensity_eq_integral_toReal_smul radialDensity_measurable htop]
      exact integral_congr_ae (.of_forall (radialHalfDensity_norm_sq f))
    _ = ∫ k, ‖g k‖ ^ 2 := by
      rw [← polar_weighted_measure]
      exact polarPoint_measurePreserving.integral_comp polarPoint_measurableEmbedding (fun k => ‖g k‖ ^ 2)
    _ = ‖QG.Boson.ampLp f‖ ^ 2 := by
      rw [QG.Boson.ampLp, dite_eq_left hf, Lp_norm_sq_integral hg]
    _ = normAmp f ^ 2 := by rw [QG.Boson.ampLp_norm hf]

open private mode_polar from QG.Scalar.BlackHoles.Evaporation.Observations.EarGram

/-- In each of the three species, the physical mode loses exactly its
inverse radius in the positive-frequency half-density coordinates. -/
theorem radialHalfDensity_mode (H : Harmonics) (i : ModeIndex) (f : Wave)
    (p : Angle × Ioi (0 : ℝ)) (a : Component) :
    radialHalfDensity (mode H i f) p a = f p.2.val * angularFiber H i p.1.val a := by
  change (p.2.val : ℂ) * mode H i f (p.2.val • p.1.val) a = _
  rw [mode_polar]
  have h : (p.2.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.2.property.ne'
  field_simp

/-- The detector bound on the actual Cartesian one-particle input and
the actual translation, with its radial taper hypothesis exposed. -/
theorem terminalPhysicalTranslationL2_rapid {D : ℝ → ℝ} (hD : subpower atTop id D 0)
    (p : ℝ) (hp : 0 < p) :
    ∃ C > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ X : Space3, ‖X‖ ≤ R ^ (1 / 4 : ℝ) →
      ∀ (f : Amp), Amplitude f →
      (∀ᵐ z ∂radialAngularMeasure, z.2.val ∈ Icc (1 / (R * D R)) (D R) ∨
        radialHalfDensity f z = 0) →
      ∃ he : MemLp (radialHalfDensity (QG.Boson.spaceAmp X f) -
          taylorProfile (taylorDegree R) X (radialHalfDensity f)) 2 radialAngularMeasure,
        ‖he.toLp _‖ ≤ (C * R ^ (-p)) * normAmp f := by
  obtain ⟨C, hC, h⟩ := terminalTranslationL2_rapid hD p hp
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with R hR X hX f hf hs
  obtain ⟨hr, hnorm⟩ := radialHalfDensity_isometry hf
  obtain ⟨he, herror⟩ := hR X hX _ hr hs
  rw [radialHalfDensity_spaceAmp]
  exact ⟨he, hnorm ▸ herror⟩

/-- Complex span of the retained scalar rows in the physical fibre. -/
def scalarModeCutSpan (L : ℕ) : Submodule ℂ (Angle → Fibre) :=
  Submodule.span ℂ (Set.range fun i : {i : ModeIndex // i.type = .scalar ∧ i.degree ≤ L} =>
    fun n a => (angularFiber modes i.val n.val a : ℂ))

private def scalarLift : (Angle → ℂ) →ₗ[ℂ] (Angle → Fibre) where
  toFun u n := Sum.elim (fun _ => 0) (fun _ => u n)
  map_add' u v := by ext n a; cases a <;> simp
  map_smul' c u := by ext n a; cases a <;> simp

theorem phaseTaylor_mul_scalarMode_mem {R h : ℝ} (hR : 0 ≤ R) (X : Space3)
    (i : ModeIndex) (hs : i.type = .scalar) (hi : i.degree ≤ taylorDegree R) :
    (fun n a => phaseTaylor (taylorDegree R) (translationArgument X h n) *
      (angularFiber modes i n.val a : ℂ)) ∈ scalarModeCutSpan (angularCut R) := by
  let L := angularCut R
  have hmap : (scalarCutSpan L).map scalarLift ≤ scalarModeCutSpan L := by
    rw [scalarCutSpan, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    let k : ModeIndex := ⟨.scalar, j.val.1, j.val.2, fun h => (h rfl).elim⟩
    apply Submodule.subset_span
    refine ⟨⟨k, rfl, j.property⟩, ?_⟩
    funext n a
    cases a <;> simp [scalarLift, k, angularFiber, Harmonics.atMode, solidHarmonic_apply]
  refine hmap ⟨_, phaseTaylor_mul_canonical_scalar_mem (h := h) hR X ⟨i.degree, i.component⟩ hi, ?_⟩
  funext n a
  cases a <;> simp [scalarLift, angularFiber, hs, Harmonics.atMode]

open private tensorHarmonic_screen from QG.Scalar.BlackHoles.Evaporation.Observations.EarModes

/-- A scalar multiplier preserves the physical pointwise screen on the
canonical odd and polar rows. -/
private theorem canonical_tensor_screen (i : ModeIndex) (hi : i.type ≠ .scalar) (n : Angle) :
    Screen n.val (fun a => (angularFiber modes i n.val a : ℂ)) := by
  let T := tensorHarmonic modes i n.val
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  obtain ⟨hS, htr, hmul⟩ := tensorHarmonic_screen modes i hn
  have hsym (a b : Axis) : T a b = T b a :=
    (congrArg (fun M : Mat3 => M a b) hS).symm
  simp only [Screen, tt, angularFiber, hi, ite_false, Sum.elim_inl]
  change (∀ a b, (T a b : ℂ) = (T b a : ℂ)) ∧
    (∑ a, (T a a : ℂ)) = 0 ∧ (∀ b, (∑ a, (n.val a : ℂ) * (T a b : ℂ)) = 0)
  refine ⟨fun a b => by rw [hsym], ?_, ?_⟩
  · rw [← Complex.ofReal_sum, show (∑ a, T a a) = 0 from htr, Complex.ofReal_zero]
  · intro b
    have he : ∑ a, T b a * n.val a = 0 := congrFun hmul b
    calc
      _ = ((∑ a, T b a * n.val a : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Complex.ofReal_mul, hsym a b, mul_comm]
      _ = 0 := by rw [he, Complex.ofReal_zero]

/-- Complex span of the retained tensor harmonics, in the actual screen
coordinates and including both tensor species. -/
def tensorCutSpan (L : ℕ) : Submodule ℂ (Angle → Fibre) :=
  Submodule.span ℂ (Set.range fun i : {i : ModeIndex // i.type ≠ .scalar ∧ i.degree ≤ L} =>
    fun n a => (angularFiber modes i.val n.val a : ℂ))

/-- The angular identification on the tensor part. It allows two degrees between a scalar
component cutoff and the retained odd/polar representation cutoff. -/
def TTSpanIdentification : Prop :=
  ∀ (m : ℕ) (u : Angle → Fibre),
    (∀ n, u n sc = 0 ∧ Screen n.val (u n)) →
    (∀ a : Component, (fun n => u n a) ∈ scalarCutSpan m) →
    u ∈ tensorCutSpan (m + 2)

/-- A tensor row's angular input has Cartesian degree at most
representation degree plus two when its component polynomial
identification is supplied. The output remains screened. -/
theorem phaseTaylor_mul_tensor_mem (hTT : TTSpanIdentification)
    {R h : ℝ} (hR : 0 ≤ R) (X : Space3) (i : ModeIndex) (hi : i.type ≠ .scalar)
    (hb : i.degree + 2 + 2 ≤ taylorDegree R)
    (hpoly : ∀ a : Component, ∃ P : CartesianPolynomial,
      P.totalDegree ≤ i.degree + 2 ∧
      ∀ n : Angle, angularFiber modes i n.val a = restrictSpherePolynomial P n) :
    (fun n a => phaseTaylor (taylorDegree R) (translationArgument X h n) *
      (angularFiber modes i n.val a : ℂ)) ∈ tensorCutSpan (angularCut R) := by
  let m := i.degree + 2 + taylorDegree R
  let u : Angle → Fibre := fun n a => phaseTaylor (taylorDegree R) (translationArgument X h n) *
    (angularFiber modes i n.val a : ℂ)
  have hu : u ∈ tensorCutSpan (m + 2) := by
    apply hTT
    · intro n
      refine ⟨?_, QG.Boson.screen_smul _ (canonical_tensor_screen i hi n)⟩
      simp [u, angularFiber, sc, hi]
    · intro a
      obtain ⟨P, hP, he⟩ := hpoly a
      simpa only [u, he] using phaseTaylor_mul_polynomial_mem
        (L := m) (b := i.degree + 2) (d := taylorDegree R) le_rfl X h P hP
  have ht : m + 2 ≤ angularCut R := by
    have hcut := taylorDegree_add_le_angularCut hR hb
    dsimp [m]
    omega
  apply (Submodule.span_mono ?_) hu
  rintro _ ⟨j, rfl⟩
  exact ⟨⟨j.val, j.property.1, j.property.2.trans ht⟩, rfl⟩

end QG.Scalar.Evaporation.TerminalAngularTranslation
