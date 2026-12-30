import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCauchySymbolBounds
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalTensorHarmonics
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Unit-sphere jets of the canonical degree-truncated terminal symbols. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Scalar.Barriers QG.Scalar.Laboratory

namespace QG.Scalar.Evaporation.TerminalAngularJetBounds

open TerminalAngularTranslation TerminalTensorHarmonics TerminalCauchySymbolBounds
open TerminalOuterLocalization (direction direction_norm)
open TerminalOuterSymbolBudget (directionalJet directionalJet_eq_iteratedDeriv)
open private directionalJet_eq_fderiv from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOuterSymbolBudget

private abbrev ComplexPolynomial := MvPolynomial Axis ℂ

def evaluate (P : ComplexPolynomial) (x : Space3) : ℂ :=
  MvPolynomial.eval (fun i => (x i : ℂ)) P

def AngularDegree (d : ℕ) (f : Angle → ℂ) : Prop :=
  ∃ P : ComplexPolynomial, P.totalDegree ≤ d ∧ ∀ k : Angle, evaluate P k.val = f k

private theorem evaluate_map_real (P : CartesianPolynomial) (k : Angle) :
    evaluate (P.map Complex.ofRealHom) k.val = (restrictSpherePolynomial P k : ℂ) := by
  change MvPolynomial.eval (fun i => (k.val i : ℂ)) (P.map Complex.ofRealHom) =
    Complex.ofRealHom (MvPolynomial.eval (fun i => k.val i) P)
  rw [MvPolynomial.eval_map]
  exact (MvPolynomial.hom_eval₂ P (RingHom.id ℝ) Complex.ofRealHom (fun i => k.val i)).symm

set_option maxHeartbeats 600000 in
private theorem angularDegree_of_real {d : ℕ} {f : Angle → ℝ}
    (h : ∃ P : CartesianPolynomial, P.totalDegree ≤ d ∧
      ∀ k : Angle, f k = restrictSpherePolynomial P k) :
    AngularDegree d (fun k => (f k : ℂ)) := by
  obtain ⟨P, hP, he⟩ := h
  refine ⟨P.map Complex.ofRealHom, ?_, ?_⟩
  · have hs : (P.map Complex.ofRealHom).support ⊆ P.support :=
      MvPolynomial.support_map_subset Complex.ofRealHom P
    exact (Finset.sup_mono hs).trans hP
  · intro k
    rw [evaluate_map_real]
    exact congrArg Complex.ofReal (he k).symm

private theorem angularDegree_zero (d : ℕ) : AngularDegree d 0 :=
  ⟨0, by simp, by simp [evaluate]⟩

private theorem angularDegree_add {d : ℕ} {f g : Angle → ℂ}
    (hf : AngularDegree d f) (hg : AngularDegree d g) : AngularDegree d (f + g) := by
  obtain ⟨P, hP, hp⟩ := hf
  obtain ⟨Q, hQ, hq⟩ := hg
  exact ⟨P + Q, (MvPolynomial.totalDegree_add _ _).trans (max_le hP hQ),
    fun k => by simp [evaluate, ← hp k, ← hq k]⟩

private theorem angularDegree_smul {d : ℕ} {f : Angle → ℂ} (c : ℂ)
    (hf : AngularDegree d f) : AngularDegree d (c • f) := by
  obtain ⟨P, hP, hp⟩ := hf
  exact ⟨MvPolynomial.C c * P, (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hP),
    fun k => by simp [evaluate, ← hp k, smul_eq_mul]⟩

theorem scalarCutSpan_angularDegree {d : ℕ} {f : Angle → ℂ} (hf : f ∈ scalarCutSpan d) :
    AngularDegree d f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i, rfl⟩ := hf
    let P := normalizedHarmonicPolynomial i.val.1 i.val.2
    exact angularDegree_of_real ⟨P.val.val, P.val.property.totalDegree_le.trans i.property, fun _ => rfl⟩
  | zero => exact angularDegree_zero d
  | add f g _ _ hf hg => exact angularDegree_add hf hg
  | smul c f _ hf => exact angularDegree_smul c hf

theorem scalarModeCutSpan_angularDegree {d : ℕ} {f : Angle → Fibre}
    (hf : f ∈ scalarModeCutSpan d) (a : Component) : AngularDegree d (fun k => f k a) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i, rfl⟩ := hf
    rcases a with ⟨a, b⟩ | ⟨⟩
    · change AngularDegree d (fun k => (angularFiber modes i.val k.val (.inl (a,b)) : ℂ))
      simp only [angularFiber, i.property.1, ite_true, Sum.elim_inl, Complex.ofReal_zero]
      exact angularDegree_zero d
    · let P := normalizedHarmonicPolynomial i.val.degree i.val.component
      apply angularDegree_of_real
      refine ⟨P.val.val, P.val.property.totalDegree_le.trans i.property.2, ?_⟩
      intro k
      simp [angularFiber, i.property.1, Harmonics.atMode, P,
        ← solidHarmonic_apply ⟨i.val.degree, i.val.component⟩ k]
      rfl
  | zero => exact angularDegree_zero d
  | add f g _ _ hf hg => exact angularDegree_add hf hg
  | smul c f _ hf => exact angularDegree_smul c hf

theorem tensorCutSpan_angularDegree {d : ℕ} {f : Angle → Fibre}
    (hf : f ∈ tensorCutSpan d) (a : Component) : AngularDegree (d + 2) (fun k => f k a) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i, rfl⟩ := hf
    obtain ⟨P, hP, he⟩ := tensorFiber_cartesian_polynomial i.val i.property.1 a
    exact angularDegree_of_real ⟨P, hP.trans (Nat.add_le_add_right i.property.2 2), he⟩
  | zero => exact angularDegree_zero (d + 2)
  | add f g _ _ hf hg => exact angularDegree_add hf hg
  | smul c f _ hf => exact angularDegree_smul c hf

def angularExtension (f : Angle → ℂ) (k : Space3) : ℂ :=
  if h : k = 0 then 0 else f ⟨direction k, mem_sphere_zero_iff_norm.mpr (direction_norm h)⟩

private theorem evaluate_contDiff (P : ComplexPolynomial) : ContDiff ℝ ∞ (evaluate P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    convert (contDiff_const : ContDiff ℝ ∞ (fun _ : Space3 => c)) using 1
    funext k
    simp [evaluate]
  | add p q hp hq =>
    convert hp.add hq using 1
    funext k
    simp [evaluate]
  | mul_X p i hp =>
    convert hp.mul (Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff))
      using 1
    funext k
    simp [evaluate]

theorem angularExtension_smooth {d : ℕ} {f : Angle → ℂ} (hf : AngularDegree d f)
    {k : Space3} (hk : k ≠ 0) : ContDiffAt ℝ ∞ (angularExtension f) k := by
  obtain ⟨P, _, he⟩ := hf
  have hEq : angularExtension f =ᶠ[𝓝 k] (evaluate P ∘ direction) := by
    filter_upwards [eventually_ne_nhds hk] with x hx
    simpa only [angularExtension, dite_eq_right hx, Function.comp_apply] using (he ⟨_, _⟩).symm
  apply ContDiffAt.congr_of_eventuallyEq _ hEq
  have hdir : ContDiffAt ℝ ∞ direction k :=
    ((contDiffAt_norm ℝ hk).inv (norm_ne_zero_iff.mpr hk)).smul contDiffAt_id
  exact (evaluate_contDiff P).contDiffAt.comp k hdir

private def circlePoint (k z : Space3) (t : ℝ) : Space3 :=
  Real.cos t • k + Real.sin t • z

private theorem circlePoint_norm {k z : Space3} (hk : ‖k‖ = 1) (hz : ‖z‖ = 1)
    (horth : ⟪k, z⟫_ℝ = 0) (t : ℝ) : ‖circlePoint k z t‖ = 1 := by
  have h := (norm_add_sq_real (Real.cos t • k) (Real.sin t • z))
  simp only [norm_smul, hk, hz, mul_one, Real.norm_eq_abs, sq_abs,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, horth, mul_zero, add_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (h.trans (by nlinarith [Real.sin_sq_add_cos_sq t]))

private def exponential (m : ℤ) (t : ℝ) : ℂ := Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I)

private theorem exponential_add (m p : ℤ) (t : ℝ) :
    exponential (m + p) t = exponential m t * exponential p t := by
  simp only [exponential, Int.cast_add, add_mul, Complex.exp_add]

private theorem exponential_nat_pow (m : ℤ) (p : ℕ) (t : ℝ) :
    exponential m t ^ p = exponential (m * p) t := by
  induction p with
  | zero => simp [exponential]
  | succ p ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, exponential_add]

private def circleVariable (k z : Space3) (i : Axis) : Polynomial ℂ :=
  Polynomial.C (((k i : ℂ) - Complex.I * (z i : ℂ)) / 2) * Polynomial.X ^ 2 +
    Polynomial.C (((k i : ℂ) + Complex.I * (z i : ℂ)) / 2)

private theorem circleVariable_degree (k z : Space3) (i : Axis) :
    (circleVariable k z i).natDegree ≤ 2 := by
  apply Polynomial.natDegree_add_le_of_degree_le
  · exact Polynomial.natDegree_C_mul_X_pow_le _ _
  · simp

private theorem circleVariable_eval (k z : Space3) (i : Axis) (t : ℝ) :
    (circleVariable k z i).eval (exponential 1 t) =
      exponential 1 t * (circlePoint k z t i : ℂ) := by
  have hp : exponential 1 t = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    simp only [exponential, Int.cast_one, one_mul, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hm : exponential (-1) t = (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
    change Complex.exp (((-1 : ℤ) : ℂ) * (t : ℂ) * Complex.I) = _
    rw [show (((-1 : ℤ) : ℂ) * (t : ℂ) * Complex.I) = (-(t : ℂ)) * Complex.I by norm_num,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    ring
  have hpₘ : exponential 1 t * exponential (-1) t = 1 := by
    rw [← exponential_add]
    norm_num [exponential]
  simp only [circleVariable, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, circlePoint, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
  have hx : ((Real.cos t : ℂ) * (k i : ℂ) + (Real.sin t : ℂ) * (z i : ℂ)) =
      (((k i : ℂ) - Complex.I * (z i : ℂ)) / 2) * exponential 1 t +
      (((k i : ℂ) + Complex.I * (z i : ℂ)) / 2) * exponential (-1) t := by
    rw [hp, hm]
    ring_nf
    simp [Complex.I_sq]
  rw [hx, mul_add, ← mul_assoc, ← mul_assoc, mul_comm (exponential 1 t) (_ / 2),
    mul_comm (exponential 1 t) (_ / 2), mul_assoc, mul_assoc, hpₘ]
  ring

private def circlePolynomial (P : ComplexPolynomial) (d : ℕ) (k z : Space3) : Polynomial ℂ :=
  ∑ m ∈ P.support, (Polynomial.C (P.coeff m) * Polynomial.X ^ (d - m.sum (fun _ e => e))) *
    ∏ i ∈ m.support, (circleVariable k z i) ^ m i

private theorem circlePolynomial_degree (P : ComplexPolynomial) {d : ℕ} (hd : P.totalDegree ≤ d)
    (k z : Space3) : (circlePolynomial P d k z).natDegree ≤ 2*d := by
  unfold circlePolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  have hm' := (MvPolynomial.le_totalDegree hm).trans hd
  have hprod : (∏ i ∈ m.support, circleVariable k z i ^ m i).natDegree ≤
      2 * m.sum (fun _ e => e) := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    rw [Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      (Polynomial.natDegree_pow_le_of_le (m i) (circleVariable_degree k z i)).trans (by omega)
  exact (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_C_mul_X_pow_le _ _) hprod).trans (by omega)

private theorem circlePolynomial_eval (P : ComplexPolynomial) {d : ℕ} (hd : P.totalDegree ≤ d)
    (k z : Space3) (t : ℝ) :
    (circlePolynomial P d k z).eval (exponential 1 t) =
      exponential 1 t ^ d * evaluate P (circlePoint k z t) := by
  unfold circlePolynomial
  rw [show evaluate P (circlePoint k z t) = ∑ m ∈ P.support,
      P.coeff m * ∏ i ∈ m.support, (circlePoint k z t i : ℂ) ^ m i by
    conv_lhs => unfold evaluate; rw [P.as_sum]
    simp only [map_sum, MvPolynomial.eval_monomial, Finsupp.prod]]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_prod, circleVariable_eval, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hm' := (MvPolynomial.le_totalDegree hm).trans hd
  change P.coeff m * exponential 1 t ^ (d - m.sum (fun _ e => e)) *
      (exponential 1 t ^ (m.sum (fun _ e => e)) * _) = exponential 1 t ^ d * _
  have hpow : exponential 1 t ^ d = exponential 1 t ^ (d - m.sum (fun _ e => e)) *
      exponential 1 t ^ (m.sum (fun _ e => e)) := by
    rw [← pow_add, Nat.sub_add_cancel hm']
  rw [hpow]
  ring

private def frequency (d p : ℕ) : ℤ := (p : ℤ) - (d : ℤ)

private theorem circleFourier (P : ComplexPolynomial) {d : ℕ} (hd : P.totalDegree ≤ d)
    (k z : Space3) (t : ℝ) :
    evaluate P (circlePoint k z t) = ∑ p ∈ Finset.range (2*d+1),
      (circlePolynomial P d k z).coeff p * exponential (frequency d p) t := by
  have hinv : exponential (-(d : ℤ)) t * exponential 1 t ^ d = 1 := by
    rw [exponential_nat_pow, one_mul, ← exponential_add, neg_add_cancel]
    simp [exponential]
  calc
    _ = exponential (-(d : ℤ)) t * (circlePolynomial P d k z).eval (exponential 1 t) := by
      rw [circlePolynomial_eval P hd, ← mul_assoc, hinv, one_mul]
    _ = _ := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (circlePolynomial_degree P hd k z)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [exponential_nat_pow, one_mul, frequency, sub_eq_add_neg, exponential_add]
      ring

private abbrev ThetaCircle := AddCircle (2 * Real.pi)

private local instance thetaCirclePeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private theorem fourier_real (m : ℤ) (t : ℝ) :
    fourier m (t : ThetaCircle) = exponential m t := by
  rw [fourier_coe_apply, exponential]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

private theorem frequency_injective (d : ℕ) : Function.Injective (frequency d) := by
  intro p q h
  unfold frequency at h
  omega

private theorem circleFourier_coeff_le (P : ComplexPolynomial) {d : ℕ} (hd : P.totalDegree ≤ d)
    (k z : Space3) {M : ℝ} (hM : ∀ t, ‖evaluate P (circlePoint k z t)‖ ≤ M)
    (p : ℕ) (hp : p ∈ Finset.range (2*d+1)) :
    ‖(circlePolynomial P d k z).coeff p‖ ≤ M := by
  let c (q : ℕ) := (circlePolynomial P d k z).coeff q
  let F (q : ℕ) (t : ThetaCircle) := c q * fourier (frequency d q) t
  let S := Finset.range (2*d+1)
  let f : ThetaCircle → ℂ := ∑ q ∈ S, F q
  have hf (t : ThetaCircle) : ‖f t‖ ≤ M := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep t
    change ‖f (x : ThetaCircle)‖ ≤ M
    simp only [f, Finset.sum_apply, F, fourier_real]
    change ‖∑ q ∈ Finset.range (2*d+1), (circlePolynomial P d k z).coeff q *
      exponential (frequency d q) x‖ ≤ M
    rw [← circleFourier P hd k z x]
    exact hM x
  have hF (q : ℕ) : Integrable (F q) (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
    (continuous_const.mul (fourier (frequency d q)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hFc (q : ℕ) : fourierCoeff (F q) (frequency d p) =
      c q * (Pi.single (frequency d q) (1 : ℂ) : ℤ → ℂ) (frequency d p) := by
    change fourierCoeff (fun t : ThetaCircle => c q * fourier (frequency d q) t) _ = _
    rw [fourierCoeff.const_mul, fourierCoeff_fourier]
  have he : fourierCoeff f (frequency d p) = c p := by
    have hsum := congrFun (fourierCoeff.sum S F fun q _ => hF q) (frequency d p)
    change fourierCoeff f (frequency d p) = _ at hsum
    rw [hsum, Finset.sum_apply]
    simp_rw [hFc]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      simp [Pi.single_eq_of_ne ((frequency_injective d).ne hqp).symm]
    · intro hNot
      exact (hNot hp).elim
  change ‖c p‖ ≤ M
  rw [← he, fourierCoeff]
  have hI : ∀ᵐ t ∂(AddCircle.haarAddCircle (T := 2 * Real.pi)),
      ‖fourier (-(frequency d p)) (t : ThetaCircle) • f t‖ ≤ M :=
    ae_of_all _ fun t => by
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
      exact hf t
  simpa using norm_integral_le_of_norm_le_const hI

private theorem iteratedDeriv_exponential (m : ℤ) (j : ℕ) :
    iteratedDeriv j (exponential m) = fun t => ((m : ℂ) * Complex.I)^j * exponential m t := by
  have h (t : ℝ) : HasDerivAt (exponential m) ((m : ℂ) * Complex.I * exponential m t) t := by
    unfold exponential
    simpa only [Function.comp_apply, id_eq, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one,
      mul_comm (Complex.exp _)] using
      (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul
        (m : ℂ)).mul_const Complex.I).cexp
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    simp only [((h t).const_mul _).deriv, pow_succ, mul_assoc]

private theorem exponential_norm (m : ℤ) (t : ℝ) : ‖exponential m t‖ = 1 := by
  unfold exponential
  rw [Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

/-- Circle derivatives cost the number of frequencies times one power of
the largest frequency per derivative, uniformly over the circle plane. -/
theorem circlePolynomial_jet_le (P : ComplexPolynomial) {d : ℕ} (hd : P.totalDegree ≤ d)
    (k z : Space3) {M : ℝ} (hM : ∀ t, ‖evaluate P (circlePoint k z t)‖ ≤ M)
    (j : ℕ) (t : ℝ) :
    ‖iteratedDeriv j (fun w => evaluate P (circlePoint k z w)) t‖ ≤
      (2 * (d : ℝ) + 1) * M * ((d : ℝ) + 1)^j := by
  have hM₀ := (norm_nonneg _).trans (hM 0)
  rw [show (fun w => evaluate P (circlePoint k z w)) =
    (fun w => ∑ p ∈ Finset.range (2*d+1), (circlePolynomial P d k z).coeff p *
      exponential (frequency d p) w) from funext (circleFourier P hd k z)]
  rw [iteratedDeriv_fun_sum (fun p _ => ?_)]
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.range (2*d+1), M * ((d : ℝ) + 1)^j := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_exponential, norm_mul, norm_mul, norm_pow,
          exponential_norm, mul_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast]
        have hpR : (p : ℝ) ≤ 2 * (d : ℝ) := by
          exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
        exact mul_le_mul (circleFourier_coeff_le P hd k z hM p hp)
          (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (by unfold frequency; push_cast; constructor <;> linarith)) _)
          (by positivity) hM₀
      _ = _ := by simp [nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]; ring
  · have he : ContDiff ℝ (j : ℕ∞ω) (exponential (frequency d p)) := by
      unfold exponential
      have hc : ContDiff ℝ (j : ℕ∞ω) (Complex.ofReal : ℝ → ℂ) := Complex.ofRealCLM.contDiff
      exact ((contDiff_const.mul hc).mul contDiff_const).cexp
    exact contDiffAt_const.mul he.contDiffAt

private def lineAngle (a b t : ℝ) : ℝ :=
  Real.arctan (b * t / (1 + a * t))

private theorem lineAngle_smoothAt (a b t : ℝ) (ht : 1 + a*t ≠ 0) :
    ContDiffAt ℝ ∞ (lineAngle a b) t := by
  apply Real.contDiff_arctan.contDiffAt.comp t
  exact ContDiffAt.div (by fun_prop) (by fun_prop) ht

private theorem lineAngle_jet_le (j : ℕ) :
    ∃ B ≥ 0, ∀ a b : ℝ, a ∈ Icc (-1 : ℝ) 1 → b ∈ Icc (-1 : ℝ) 1 →
      ‖iteratedDeriv j (lineAngle a b) 0‖ ≤ B := by
  let E := (ℝ × ℝ) × ℝ
  let F (x : E) : ℝ := lineAngle x.1.1 x.1.2 x.2
  let w : E := ((0, 0), 1)
  let S : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  have hF (p : ℝ × ℝ) : ContDiffAt ℝ ∞ F (p, 0) := by
    apply Real.contDiff_arctan.contDiffAt.comp (p, 0)
    exact ContDiffAt.div (by fun_prop) (by fun_prop) (by simp)
  let J (p : ℝ × ℝ) := ‖iteratedFDeriv ℝ j F (p, 0) (fun _ => w)‖
  have hJ : ContinuousOn J S := by
    intro p _
    have hD : ContinuousAt (iteratedFDeriv ℝ j F) (p, 0) :=
      (hF p).continuousAt_iteratedFDeriv (by simp)
    have hc : ContinuousAt (fun q : ℝ × ℝ => (q, (0 : ℝ))) p :=
      continuousAt_id.prodMk continuousAt_const
    have hD' : ContinuousAt
        (fun q : ℝ × ℝ => iteratedFDeriv ℝ j F (q, 0)) p :=
      hD.comp (f := fun q : ℝ × ℝ => (q, (0 : ℝ))) hc
    exact ((hD'.eval continuousAt_const).norm.continuousWithinAt)

  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hJ
  refine ⟨max 0 B, le_max_left _ _, fun a b ha hb => ?_⟩
  have he : (fun t : ℝ => F (((a, b), 0) + t • w)) = lineAngle a b := by
    funext t
    change lineAngle (a + t * 0) (b + t * 0) (0 + t * 1) = lineAngle a b t
    simp
  rw [← he, ← directionalJet_eq_iteratedDeriv w ((a, b), 0) j (hF (a,b)),
    directionalJet_eq_fderiv w ((a,b), 0) j (hF (a,b))]
  exact (hB (mem_image_of_mem J (show (a,b) ∈ S from ⟨ha, hb⟩))).trans (le_max_right _ _)

private theorem direction_circlePoint {k z : Space3} (hk : ‖k‖ = 1) (hz : ‖z‖ = 1)
    (horth : ⟪k,z⟫_ℝ = 0) {a b : ℝ} (ha : 0 < a) :
    direction (a • k + b • z) = circlePoint k z (Real.arctan (b / a)) := by
  let θ := Real.arctan (b / a)
  have hcos : 0 < Real.cos θ := Real.cos_arctan_pos _
  have hs : Real.sin θ = Real.cos θ * (b / a) := by
    unfold θ
    rw [Real.sin_arctan, Real.cos_arctan]
    ring
  let c := Real.cos θ / a
  have hc : 0 < c := div_pos hcos ha
  have he : c • (a • k + b • z) = circlePoint k z θ := by
    unfold circlePoint
    simp only [smul_add, smul_smul]
    have hca : c * a = Real.cos θ := div_mul_cancel₀ _ ha.ne'
    have hcb : c * b = Real.sin θ := by rw [hs]; unfold c; ring
    rw [hca, hcb]
  have hn : c * ‖a • k + b • z‖ = 1 := by
    have he' := congrArg norm he
    rwa [norm_smul, Real.norm_of_nonneg hc.le, circlePoint_norm hk hz horth] at he'
  unfold direction
  rw [inv_eq_of_mul_eq_one_left hn, he]

private theorem direction_pos_smul {k : Space3} (hk : ‖k‖ = 1) {a : ℝ} (ha : 0 < a) :
    direction (a • k) = k := by
  rw [direction, norm_smul, Real.norm_of_nonneg ha.le, hk, mul_one,
    smul_smul, inv_mul_cancel₀ ha.ne', one_smul]

private theorem circleLine_reparam_jet_le (j : ℕ) :
    ∃ C ≥ 0, ∀ (P : ComplexPolynomial) {d : ℕ}, P.totalDegree ≤ d →
      ∀ k z : Space3, ∀ {M : ℝ}, (∀ t, ‖evaluate P (circlePoint k z t)‖ ≤ M) →
      ∀ a b : ℝ, a ∈ Icc (-1 : ℝ) 1 → b ∈ Icc (-1 : ℝ) 1 →
      ‖iteratedDeriv j (fun t => evaluate P (circlePoint k z (lineAngle a b t))) 0‖ ≤
        C * M * ((d : ℝ) + 1) ^ (j + 1) := by
  choose B hB₀ hB using lineAngle_jet_le
  let Bmax := 1 + ∑ i ∈ Finset.range (j+1), B i
  have hBmax₁ : 1 ≤ Bmax := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hB₀ i)
  have hBmax (i : ℕ) (hi : i ≤ j) : B i ≤ Bmax :=
    (Finset.single_le_sum (fun m _ => hB₀ m) (Finset.mem_range_succ_iff.mpr hi)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨2 * (j.factorial : ℝ) * Bmax ^ j, by positivity, ?_⟩
  intro P d hd k z M hM a b ha hb
  let D : ℝ := (d : ℝ) + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hM₀ := (norm_nonneg _).trans (hM 0)
  let G (t : ℝ) := evaluate P (circlePoint k z t)
  let g (t : ℝ) := G (D⁻¹ * t)
  let f (t : ℝ) := D * lineAngle a b t
  have hG : ContDiff ℝ ∞ G := by
    apply (evaluate_contDiff P).comp
    unfold circlePoint
    fun_prop
  have hg : ContDiff ℝ ∞ g := hG.comp (by fun_prop)
  let s : Set ℝ := {t : ℝ | 1 + a*t ≠ 0}
  have hs : IsOpen s :=
    (isOpen_compl_singleton (x := (0 : ℝ))).preimage (by fun_prop : Continuous fun t : ℝ => 1+a*t)
  have h0s : (0 : ℝ) ∈ s := by simp [s]
  have hf (t : ℝ) (ht : t ∈ s) : ContDiffAt ℝ ∞ f t :=
    contDiffAt_const.mul (lineAngle_smoothAt a b t ht)
  have heq : g ∘ f = fun t => evaluate P (circlePoint k z (lineAngle a b t)) := by
    funext t
    simp only [g, f, G, Function.comp_apply, ← mul_assoc, inv_mul_cancel₀ hD.ne', one_mul]
  have hCg (i : ℕ) (hi : i ≤ j) :
      ‖iteratedFDeriv ℝ i g (f 0)‖ ≤ (2 * (d : ℝ) + 1) * M := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    unfold g
    rw [iteratedDeriv_comp_const_smul (hG.of_le (by simp : (i : ℕ∞ω) ≤ ∞)) D⁻¹, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ D⁻¹ ^ i)]
    calc
      _ ≤ D⁻¹ ^ i * ((2 * (d : ℝ) + 1) * M * D ^ i) :=
        mul_le_mul_of_nonneg_left (circlePolynomial_jet_le P hd k z hM i _) (by positivity)
      _ = _ := by rw [mul_left_comm, ← mul_pow, inv_mul_cancel₀ hD.ne', one_pow, mul_one]
  have hDf (i : ℕ) (hi₁ : 1 ≤ i) (hi : i ≤ j) :
      ‖iteratedFDerivWithin ℝ i f s 0‖ ≤ (Bmax * D) ^ i := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn ((hf _ h0s).of_le (by simp)) h0s,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    change ‖iteratedDeriv i (fun t => D • lineAngle a b t) 0‖ ≤ _
    rw [iteratedDeriv_fun_const_smul_field D, norm_smul, Real.norm_of_nonneg hD.le, mul_pow]
    refine (mul_le_mul_of_nonneg_left (hB i a b ha hb) hD.le).trans ?_
    rw [mul_comm]
    exact mul_le_mul ((hBmax i hi).trans (le_self_pow₀ hBmax₁ (by omega)))
      (le_self_pow₀ (show 1 ≤ D from le_add_of_nonneg_left (Nat.cast_nonneg d)) (by omega))
      hD.le (by positivity)
  have h := norm_iteratedFDerivWithin_comp_le hg.contDiffOn
    (fun t ht => (hf t ht).contDiffWithinAt) (by simp : (j : ℕ∞ω) ≤ ∞)
    uniqueDiffOn_univ hs.uniqueDiffOn (mapsTo_univ _ _) h0s
    (by simpa only [iteratedFDerivWithin_univ] using hCg) hDf
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn
      ((hg.contDiffAt.comp 0 (hf _ h0s)).of_le (by simp)) h0s,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, heq] at h
  refine h.trans ?_
  rw [mul_pow, pow_succ]
  have hdeg : 2 * (d : ℝ) + 1 ≤ 2 * D := by dsimp [D]; linarith
  calc
    _ ≤ (j.factorial : ℝ) * (2 * D * M) * (Bmax ^ j * D ^ j) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hdeg hM₀) (by positivity)) (by positivity)
    _ = _ := by dsimp [D]; ring

/-- The radial-constant Cartesian extension costs one degree power per
derivative, with one degree power for the finite Fourier sum. -/
theorem angularDegree_jet_le (j : ℕ) :
    ∃ C ≥ 0, ∀ {d : ℕ} {f : Angle → ℂ}, AngularDegree d f →
      ∀ {M : ℝ}, (∀ k, ‖f k‖ ≤ M) →
      ∀ u k : Space3, ‖u‖ = 1 → ‖k‖ = 1 →
      ‖directionalJet u j (angularExtension f) k‖ ≤ C * M * ((d : ℝ) + 1) ^ (j + 1) := by
  obtain ⟨C, hC, h⟩ := circleLine_reparam_jet_le j
  refine ⟨max 1 C, zero_le_one.trans (le_max_left _ _), ?_⟩
  intro d f hf M hM u k hu hk
  have hk₀ : k ≠ 0 := norm_ne_zero_iff.mp (hk.trans_ne one_ne_zero)
  have hM₀ := (norm_nonneg _).trans (hM ⟨k, mem_sphere_zero_iff_norm.mpr hk⟩)
  rw [directionalJet_eq_iteratedDeriv u k j (angularExtension_smooth hf hk₀)]
  let a := ⟪k,u⟫_ℝ
  let v := u - a • k
  have ha : |a| ≤ 1 := by simpa [a, Real.norm_eq_abs, hk, hu] using norm_inner_le_norm (𝕜 := ℝ) k u
  have hv : ⟪k,v⟫_ℝ = 0 := by simp [v, a, inner_sub_right, inner_smul_right, hk]
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + a*t :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simp)
  by_cases hv₀ : v = 0
  · have he : (fun t => angularExtension f (k + t • u)) =ᶠ[𝓝 (0 : ℝ)]
        fun _ => f ⟨k, mem_sphere_zero_iff_norm.mpr hk⟩ := by
      filter_upwards [hnear] with t ht
      have hu' : u = a • k := sub_eq_zero.mp hv₀
      have he : k + t • u = (1 + a*t) • k := by rw [hu']; module
      simp only [he, angularExtension, dite_eq_right (smul_ne_zero ht.ne' hk₀),
        direction_pos_smul hk ht]
    rw [he.iteratedDeriv_eq (n := j), iteratedDeriv_const]
    by_cases hj : j = 0
    · simp only [hj, ite_true, zero_add, pow_one]
      calc
        _ ≤ M := hM _
        _ ≤ 1 * M * ((d : ℝ) + 1) :=
          (show M ≤ M * ((d : ℝ)+1) from le_mul_of_one_le_right hM₀ (le_add_of_nonneg_left (Nat.cast_nonneg d))).trans_eq (by ring)
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · simp only [hj, ite_false, norm_zero]
      positivity
  · let b := ‖v‖
    let z := b⁻¹ • v
    have hb : 0 < b := norm_pos_iff.mpr hv₀
    have hz : ‖z‖ = 1 := by simp [z, b, norm_smul, norm_ne_zero_iff.mpr hv₀]
    have hvz : b • z = v := by simp [z, smul_smul, hb.ne']
    have horth : ⟪k,z⟫_ℝ = 0 := by simp [z, inner_smul_right, hv]
    have hub : u = a • k + b • z := by rw [hvz]; unfold v; module
    have hb1 : b ≤ 1 := by
      have h := norm_sub_sq_real u (a • k)
      have hku : ⟪u,k⟫_ℝ = a := real_inner_comm _ _
      simp only [inner_smul_right, hku, norm_smul, hu, hk, mul_one, Real.norm_eq_abs, sq_abs] at h
      have hb' : b ^ 2 = 1 - a ^ 2 := by unfold b v; nlinarith [h]
      nlinarith [sq_nonneg a]
    obtain ⟨P, hP, heval⟩ := hf
    have hMP (t : ℝ) : ‖evaluate P (circlePoint k z t)‖ ≤ M :=
      (congrArg norm (heval ⟨_, mem_sphere_zero_iff_norm.mpr (circlePoint_norm hk hz horth t)⟩)).le.trans (hM _)
    have he : (fun t => angularExtension f (k + t • u)) =ᶠ[𝓝 (0 : ℝ)]
        fun t => evaluate P (circlePoint k z (lineAngle a b t)) := by
      have hNZ : ∀ᶠ t : ℝ in 𝓝 0, k + t • u ≠ 0 :=
        (by fun_prop : ContinuousAt (fun t : ℝ => k + t • u) 0).eventually_ne (by simpa using hk₀)
      filter_upwards [hnear, hNZ] with t ht hkt
      have hline : k + t • u = (1 + a*t) • k + (b*t) • z := by rw [hub]; module
      have hdir : direction (k + t • u) = circlePoint k z (lineAngle a b t) := by
        rw [hline, direction_circlePoint hk hz horth ht]
        rfl
      simp only [angularExtension, dite_eq_right hkt]
      rw [← hdir]
      exact (heval ⟨_, _⟩).symm
    rw [he.iteratedDeriv_eq (n := j)]
    refine (h P hP k z hMP a b (abs_le.mp ha) ⟨by linarith, hb1⟩).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hM₀) (by positivity)

/-- Pass from degree and sup-norm costs to the actual Cauchy angular
jet budget. The one extra degree factor is independent of jet order. -/
theorem angularFamily_unitJetBounds (f : ℝ → Angle → ℂ) (d : ℝ → ℕ)
    (hcut : ∀ R, 1 ≤ R → AngularDegree (d R) (f R)) {A B K β : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hdegree : ∀ R, 1 ≤ R → (d R : ℝ) + 1 ≤ A * R ^ β)
    (hSup : ∀ R, 1 ≤ R → ∀ k : Angle, ‖f R k‖ ≤ B * R ^ K) :
    UnitJetBounds (K + β) β (fun R => angularExtension (f R)) := by
  intro j
  obtain ⟨C, hC, h⟩ := angularDegree_jet_le j
  refine ⟨C * B * A ^ (j + 1), by positivity, fun R hR u k hu hk => ?_⟩
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  calc
    _ ≤ C * (B * R ^ K) * ((d R : ℝ) + 1) ^ (j + 1) :=
      h (hcut R hR) (hSup R hR) u k hu hk
    _ ≤ C * (B * R ^ K) * (A * R ^ β) ^ (j + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hdegree R hR) _) (by positivity)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hR₀.le,
        show K + β + β * (j : ℝ) = K + β * ((j + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_add hR₀]
      ring

private theorem angularCut_add_three_le (R : ℝ) (hR : 1 ≤ R) :
    (angularCut R : ℝ) + 3 ≤ 4 * R ^ (1 / 3 : ℝ) := by
  have hpow : 1 ≤ R ^ (1 / 3 : ℝ) := Real.one_le_rpow hR (by norm_num)
  have h := Nat.floor_le (show 0 ≤ R ^ (1 / 3 : ℝ) from by positivity)
  unfold angularCut
  linarith

theorem canonicalScalarCut_unitJetBounds (f : ℝ → Angle → Fibre)
    (hcut : ∀ R, 1 ≤ R → f R ∈ scalarModeCutSpan (angularCut R))
    {B K : ℝ} (hB : 0 ≤ B) (a : Component)
    (hSup : ∀ R, 1 ≤ R → ∀ k : Angle, ‖f R k a‖ ≤ B * R ^ K) :
    UnitJetBounds (K + 1 / 3) (1 / 3) (fun R => angularExtension (fun k => f R k a)) :=
  angularFamily_unitJetBounds (fun R k => f R k a) angularCut
    (fun R hR => scalarModeCutSpan_angularDegree (hcut R hR) a) (A := 4) (by norm_num) hB
    (fun R hR => (show (angularCut R : ℝ) + 1 ≤ (angularCut R : ℝ) + 3 by linarith).trans
      (angularCut_add_three_le R hR)) hSup

theorem canonicalTensorCut_unitJetBounds (f : ℝ → Angle → Fibre)
    (hcut : ∀ R, 1 ≤ R → f R ∈ tensorCutSpan (angularCut R))
    {B K : ℝ} (hB : 0 ≤ B) (a : Component)
    (hSup : ∀ R, 1 ≤ R → ∀ k : Angle, ‖f R k a‖ ≤ B * R ^ K) :
    UnitJetBounds (K + 1 / 3) (1 / 3) (fun R => angularExtension (fun k => f R k a)) :=
  angularFamily_unitJetBounds (fun R k => f R k a) (fun R => angularCut R + 2)
    (fun R hR => tensorCutSpan_angularDegree (hcut R hR) a) (A := 4) (by norm_num) hB
    (fun R hR => by simpa only [Nat.cast_add, Nat.cast_ofNat, add_assoc, show (2 : ℝ) + 1 = 3 by norm_num]
      using angularCut_add_three_le R hR) hSup

/-- The canonical unit-radial mode also includes the inverse-radius
Jacobian factor. Its fixed smooth multiplier leaves the power budget. -/
def radialAngularExtension (f : Angle → ℂ) (k : Space3) : ℂ :=
  ((‖k‖⁻¹ : ℝ) : ℂ) * angularExtension f k

theorem radialAngularExtension_mode (i : ModeIndex) (a : Component) :
    radialAngularExtension (fun k => (angularFiber modes i k.val a : ℂ)) =
      fun k => mode modes i (fun _ => 1) k a := by
  funext k
  by_cases hk : k = 0
  · subst k
    simp [radialAngularExtension, mode]
  · simp only [radialAngularExtension, angularExtension, dite_eq_right hk, direction, mode, one_mul,
      div_eq_mul_inv, Complex.ofReal_inv]
    ring

theorem radialAngularExtension_unitJetBounds (f : ℝ → Angle → ℂ) (d : ℝ → ℕ)
    (hcut : ∀ R, 1 ≤ R → AngularDegree (d R) (f R)) {K β : ℝ} (hβ : 0 ≤ β)
    (hF : UnitJetBounds K β (fun R => angularExtension (f R))) :
    UnitJetBounds K β (fun R => radialAngularExtension (f R)) := by
  let m (k : Space3) : ℂ := (‖k‖⁻¹ : ℝ)
  have hm (k : Space3) (hk : k ≠ 0) : ContDiffAt ℝ ∞ m k :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp k
      ((contDiffAt_norm ℝ hk).inv (norm_ne_zero_iff.mpr hk))
  have hhom : Homogeneous (-1) m := by
    intro r hr k hk
    simp [m, norm_smul, Real.norm_of_nonneg hr.le, mul_inv_rev, Real.rpow_neg_one,
      Complex.real_smul, mul_comm]
  have hM : UnitJetBounds 0 0 (fun _ => m) := by
    intro j
    obtain ⟨C, hC, h⟩ := homogeneous_jet_le (-1) hm hhom j
    refine ⟨C, hC, fun R hR u k hu hk => ?_⟩
    simpa only [zero_mul, add_zero, Real.rpow_zero, mul_one, hk, Real.one_rpow] using
      h u k hu (norm_ne_zero_iff.mp (hk.trans_ne one_ne_zero))
  exact UnitJetBounds.fixed_mul hβ hm
    (fun R hR k hk => angularExtension_smooth (hcut R hR) hk) hM hF

/-- The installed scalar and tensor banks may be summed before applying
the physical radial factor, inverse Cotton multiplier, and Cauchy weight.
The orbital amplitude estimate supplies the sup norm of that same sum. -/
theorem canonicalCut_potentialSymbol_unitJetBounds (f : ℝ → Angle → Fibre)
    (hcut : ∀ R, 1 ≤ R → ∃ g ∈ scalarModeCutSpan (angularCut R),
      ∃ t ∈ tensorCutSpan (angularCut R), f R = g + t)
    {B K h : ℝ} (hB : 0 ≤ B) (hh : 0 < h) (b : Bool) (a : Component)
    (hSup : ∀ R, 1 ≤ R → ∀ k : Angle, ∀ c : Component, ‖f R k c‖ ≤ B * R ^ K) :
    let A (R : ℝ) : Amp := fun k c => radialAngularExtension (fun s => f R s c) k
    UnitJetBounds (K + 1 / 3) (1 / 3) (fun R k => QG.Scalar.Evaporation.TerminalCottonInverse.potentialSymbol h b (A R) k a) := by
  intro A
  let d (R : ℝ) := angularCut R + 2
  have hF (R : ℝ) (hR : 1 ≤ R) (c : Component) :
      AngularDegree (d R) (fun k => f R k c) := by
    obtain ⟨g, hg, t, ht, he⟩ := hcut R hR
    obtain ⟨P, hP, hp⟩ := scalarModeCutSpan_angularDegree hg c
    rw [he]
    exact angularDegree_add ⟨P, hP.trans (Nat.le_add_right _ _), hp⟩
      (tensorCutSpan_angularDegree ht c)
  have hdegree (R : ℝ) (hR : 1 ≤ R) : (d R : ℝ) + 1 ≤ 4 * R ^ (1 / 3 : ℝ) := by
    simpa only [d, Nat.cast_add, Nat.cast_ofNat, add_assoc, show (2 : ℝ) + 1 = 3 by norm_num]
      using angularCut_add_three_le R hR
  have hJ (c : Component) : UnitJetBounds (K + 1 / 3) (1 / 3) (fun R k => A R k c) :=
    radialAngularExtension_unitJetBounds (fun R k => f R k c) d (fun R hR => hF R hR c) (by norm_num)
      (angularFamily_unitJetBounds (fun R k => f R k c) d (fun R hR => hF R hR c)
        (A := 4) (by norm_num) hB hdegree (fun R hR k => hSup R hR k c))
  have hA (R : ℝ) (hR : 1 ≤ R) (k : Space3) (hk : k ≠ 0) (c : Component) :
      ContDiffAt ℝ ∞ (fun x => A R x c) k := by
    have hInv : ContDiffAt ℝ ∞ (fun x : Space3 => ((‖x‖⁻¹ : ℝ) : ℂ)) k :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp k
        ((contDiffAt_norm ℝ hk).inv (norm_ne_zero_iff.mpr hk))
    exact hInv.mul (angularExtension_smooth (hF R hR c) hk)
  exact potentialSymbol_unitJetBounds hh b (by norm_num) A hA hJ a

end QG.Scalar.Evaporation.TerminalAngularJetBounds
