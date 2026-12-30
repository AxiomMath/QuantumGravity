import QG.Scalar.Measurements.Survey.Launches.PilotGrazingGaussianDecay
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-! Polynomial Gaussian envelopes in the physical real Schwartz space. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MvPolynomial QG.ScalarModel QG.Scalar.Laboratory
open scoped Matrix SchwartzMap ContDiff
open private grazingEval_quadratic from QG.Scalar.Measurements.Survey.Launches.PilotGrazingGaussianEval

set_option autoImplicit false
set_option maxHeartbeats 650000

local notation "coeff " a:arg p:arg => AddMonoidAlgebra.coeff p a
local notation "basis" => EuclideanSpace.basisFun (Fin 3) ℝ

private def grazingSchwartzEval (Z : Matrix (Fin 3) (Fin 3) ℂ) (p : MvPolynomial (Fin 3) ℂ)
    (x : Space3) : ℂ :=
  pilotGrazingEval Z p (fun i => x i)

private theorem grazingSchwartz_smooth (Z : Matrix (Fin 3) (Fin 3) ℂ) (p : MvPolynomial (Fin 3) ℂ) :
    ContDiff ℝ ∞ (grazingSchwartzEval Z p) := by
  have hCoord (i : Fin 3) : ContDiff ℝ ∞ (fun x : Space3 => (x i : ℂ)) :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).contDiff
  have hEval (x : Space3) :
      eval (fun i => (x i : ℂ)) p =
        ∑ a ∈ p.support, coeff a p * a.prod (fun i d => (x i : ℂ) ^ d) := by
    conv_lhs => rw [p.as_sum, map_sum]
    simp only [eval_monomial]
  change ContDiff ℝ ∞ (fun x : Space3 => pilotGrazingEval Z p (fun i => x i))
  simp only [pilotGrazingEval, grazingEval_quadratic, map_one, mul_one,
    hEval, Finsupp.prod]
  fun_prop

private theorem grazingSchwartz_direction (Z : Matrix (Fin 3) (Fin 3) ℂ) (hZ : Zᵀ = Z)
    (p : MvPolynomial (Fin 3) ℂ) (x : Space3) (i : Fin 3) :
    fderiv ℝ (grazingSchwartzEval Z p) x (basis i) =
      Complex.I * grazingSchwartzEval Z (pilotGrazingD Z i p) x := by
  have hDiff : DifferentiableAt ℝ (grazingSchwartzEval Z p) x :=
    (grazingSchwartz_smooth Z p).differentiable (by simp) x
  have hLine : HasDerivAt (fun s : ℝ => x + s • basis i) (basis i) 0 := by
    simpa only [one_smul] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const (basis i)).const_add x)
  have h := hDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine (by simp)
  have hPoint (s : ℝ) :
      (fun j => (x + s • basis i) j) = (fun j => x j) + s • Pi.single i 1 := by
    ext j
    by_cases hji : j = i <;>
      simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.basisFun_apply, hji]
  simp only [Function.comp_def, grazingSchwartzEval, hPoint] at h
  exact h.unique (pilotGrazingEval_space Z hZ p (fun j => x j) i)

private theorem grazingSchwartz_iterated (Z : Matrix (Fin 3) (Fin 3) ℂ) (hZ : Zᵀ = Z)
    (p : MvPolynomial (Fin 3) ℂ) (r : ℕ) (c : Fin r → Fin 3) (x : Space3) :
    iteratedFDeriv ℝ r (grazingSchwartzEval Z p) x (fun i => basis (c i)) =
      Complex.I ^ r * grazingSchwartzEval Z ((List.ofFn c).foldr (pilotGrazingD Z) p) x := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    let q := (List.ofFn (Fin.tail c)).foldr (pilotGrazingD Z) p
    have hDiff : DifferentiableAt ℝ (iteratedFDeriv ℝ r (grazingSchwartzEval Z p)) x :=
      (grazingSchwartz_smooth Z p).contDiffAt.differentiableAt_iteratedFDeriv
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top r))
    have hTail : (fun y => iteratedFDeriv ℝ r (grazingSchwartzEval Z p) y
        (Fin.tail (fun i => basis (c i)))) = fun y => Complex.I ^ r * grazingSchwartzEval Z q y :=
      funext fun y => ih (Fin.tail c) y
    have hQ : DifferentiableAt ℝ (grazingSchwartzEval Z q) x :=
      (grazingSchwartz_smooth Z q).differentiable (by simp) x
    rw [hDiff.iteratedFDeriv_succ_apply_left', hTail, fderiv_const_mul hQ]
    simp only [smul_apply, smul_eq_mul, grazingSchwartz_direction Z hZ,
      pow_succ, List.ofFn_succ, List.foldr_cons, mul_assoc, q]
    rfl

private theorem grazingSchwartz_norm_basis {r : ℕ} (A : Space3 [×r]→L[ℝ] ℂ)
    {K : ℝ} (hK : 0 ≤ K) (h : ∀ c : Fin r → Fin 3, ‖A (fun i => basis (c i))‖ ≤ K) :
    ‖A‖ ≤ (3 : ℝ)^r * K := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  have hm (i : Fin r) : (∑ j : Fin 3, m i j • basis j) = m i := by
    simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (m i)
  have hExpand : A m = ∑ c : Fin r → Fin 3, (∏ i, m i (c i)) • A (fun i => basis (c i)) := by
    calc
      A m = A (fun i => ∑ j : Fin 3, m i j • basis j) := by simp only [hm]
      _ = ∑ c : Fin r → Fin 3, A (fun i => m i (c i) • basis (c i)) :=
        A.toMultilinearMap.map_sum (fun i j => m i j • basis j)
      _ = _ := Finset.sum_congr rfl fun c _ =>
        A.toMultilinearMap.map_smul_univ (fun i => m i (c i)) (fun i => basis (c i))
  rw [hExpand]
  calc
    _ ≤ ∑ _c : Fin r → Fin 3, (∏ i, ‖m i‖) * K := by
      refine norm_sum_le_of_le _ fun c _ => ?_
      rw [norm_smul, norm_prod]
      exact mul_le_mul
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => PiLp.norm_apply_le (m i) (c i))
        (h c) (norm_nonneg _) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      ring

theorem pilotGrazingSchwartz (n : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ S : ℕ × ℕ → ℝ, (∀ q, 0 ≤ S q) ∧
    ∀ (Z : Matrix (Fin 3) (Fin 3) ℂ) (p : MvPolynomial (Fin 3) ℂ), Zᵀ = Z →
      (∀ i j, ‖Z i j‖ ≤ R) →
      (∀ x : Space3, (1/2:ℝ)*‖x‖^2 ≤ grazingGaussianImag Z x) →
      p.totalDegree ≤ n → (∀ h, ‖coeff h p‖ ≤ R) →
      ∃ f : 𝓢(Space3, ℂ), (∀ x, f x = pilotGrazingEval Z p (fun i => x i)) ∧
        ∀ q, schwartzSeminormFamily ℝ Space3 ℂ q f ≤ S q := by
  have hDecay := fun q : ℕ × ℕ => pilotGrazingGaussianDecay (Fin 3) n q.1 q.2 hR
  choose K hK hBound using hDecay
  let S (q : ℕ × ℕ) := (3 : ℝ)^q.2 * K q
  have hK₀ (q : ℕ × ℕ) : 0 ≤ K q := zero_le_one.trans (hK q)
  have hS (q : ℕ × ℕ) : 0 ≤ S q := mul_nonneg (by positivity) (hK₀ q)
  refine ⟨S, hS, ?_⟩
  intro Z p hs hZ hImag hp hc
  have hSchwartz (q : ℕ × ℕ) (x : Space3) :
      ‖x‖ ^ q.1 * ‖iteratedFDeriv ℝ q.2 (grazingSchwartzEval Z p) x‖ ≤ S q := by
    let A := ‖x‖ ^ q.1 • iteratedFDeriv ℝ q.2 (grazingSchwartzEval Z p) x
    suffices ‖A‖ ≤ S q by
      simpa only [A, norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) _)] using this
    refine grazingSchwartz_norm_basis A (hK₀ q) fun c => ?_
    rw [show A (fun i => basis (c i)) =
      ‖x‖ ^ q.1 • iteratedFDeriv ℝ q.2 (grazingSchwartzEval Z p) x (fun i => basis (c i)) from rfl,
      norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) _), grazingSchwartz_iterated Z hs]
    simp only [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, grazingSchwartzEval]
    rw [← pilotGrazingMomentum_word_eval hs]
    have hw : (List.ofFn c).length ≤ q.2 := by simp
    have h := (hBound q Z hs hZ hImag p hp hc (List.ofFn c) hw).2.2.2 x
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg x) (by linarith) _) (norm_nonneg _)).trans h
  let f : 𝓢(Space3, ℂ) :=
    ⟨grazingSchwartzEval Z p, grazingSchwartz_smooth Z p,
      fun m r => ⟨S (m, r), hSchwartz (m, r)⟩⟩
  refine ⟨f, fun _ => rfl, fun q => ?_⟩
  exact SchwartzMap.seminorm_le_bound ℝ q.1 q.2 f (hS q) (hSchwartz q)

end QG.Scalar.Measurements.Stations
