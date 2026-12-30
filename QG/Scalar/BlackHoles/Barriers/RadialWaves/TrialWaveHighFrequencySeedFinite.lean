import QG.Scalar.BlackHoles.Barriers.RadialWaves.TrialWaveHighFrequencySeedSymbol
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! The shock seed as an exact finite sum of its two affine phases. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.BH
open scoped BigOperators ContDiff Interval

namespace QG.Scalar.Barriers

private theorem legendre_smooth (l : ℕ) : ContDiff ℝ ∞ (legendre l) := by
  have hP : ContDiff ℝ ∞ (fun t : ℝ => (t^2-1)^l) :=
    ((contDiff_id.pow 2).sub contDiff_const).pow l
  have hD (j : ℕ) : ContDiff ℝ ∞ (iteratedDeriv j (fun t : ℝ => (t^2-1)^l)) := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using hP
    | succ j ih => simpa only [iteratedDeriv_succ] using ih.deriv' (n := ∞)
  exact (hD l).div_const _

private theorem polynomial_eval_iteratedDeriv (P : Polynomial ℝ) (j : ℕ) :
    iteratedDeriv j (fun t => P.eval t) = fun t => (Polynomial.derivative^[j] P).eval t := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']
    exact funext fun _ => Polynomial.deriv _

private theorem legendre_deriv_eq_zero (l : ℕ) :
    iteratedDeriv (l+1) (legendre l) = 0 := by
  let P : Polynomial ℝ := (Polynomial.X^2-1)^l
  have hP : P.natDegree ≤ 2*l := by
    have h := Polynomial.natDegree_sub_le (Polynomial.X^2 : Polynomial ℝ) 1
    norm_num [Polynomial.natDegree_X_pow,Polynomial.natDegree_one] at h
    simpa only [P,mul_comm l 2] using Polynomial.natDegree_pow_le_of_le l h
  have hR : (fun t : ℝ => (t^2-1)^l) = fun t => P.eval t := by
    funext t
    simp [P]
  have hLeg : legendre l =
      fun t => (((2:ℝ)^l*l.factorial)⁻¹)*iteratedDeriv l (fun t => P.eval t) t := by
    funext t
    unfold legendre
    rw [hR,div_eq_inv_mul]
  funext t
  rw [hLeg,iteratedDeriv_const_mul_field]
  have he : iteratedDeriv (l+1) (iteratedDeriv l (fun t => P.eval t)) =
      iteratedDeriv ((l+1)+l) (fun t => P.eval t) := by
    simp only [iteratedDeriv_eq_iterate,Function.iterate_add_apply]
  rw [congrFun he t,congrFun (polynomial_eval_iteratedDeriv P _) t]
  simp [Polynomial.iterate_derivative_eq_zero (show P.natDegree < (l+1)+l by omega)]

private theorem iteratedDeriv_ofReal {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    iteratedDeriv j (fun t => (f t : ℂ)) = fun t => ((iteratedDeriv j f t : ℝ) : ℂ) := by
  have hSmooth (j : ℕ) : ContDiff ℝ ∞ (iteratedDeriv j f) := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using hf
    | succ j ih => simpa only [iteratedDeriv_succ] using ih.deriv' (n := ∞)
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    funext t
    exact (((hSmooth j).differentiable (by simp) t).hasDerivAt.ofReal_comp).deriv

private theorem affine_integral_finite {s : ℝ} (hs : 0 < s) {a b : ℝ}
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (N : ℕ)
    (hN : iteratedDeriv N f = 0) :
    let c : ℂ := (Complex.I*(s : ℂ))⁻¹
    (∫ t in a..b, f t*cis (s*t)) =
      c * (∑ j ∈ Finset.range N, (-c)^j *
        (iteratedDeriv j f b*cis (s*b) - iteratedDeriv j f a*cis (s*a))) := by
  intro c
  induction N generalizing f with
  | zero =>
    rw [iteratedDeriv_zero] at hN
    simp [hN]
  | succ N ih =>
    have hD : iteratedDeriv N (deriv f) = 0 := by
      rw [← iteratedDeriv_succ']
      exact hN
    have he := trialWave_phase_integral_parts (a := a) (b := b) (φ := id)
      hs (fun _ _ => contDiffAt_id) (fun _ _ => hf.contDiffAt)
    simp only [deriv_id,Complex.ofReal_one,one_mul,id_eq] at he
    rw [he,ih (hf.deriv' (n := ∞)) hD,Finset.sum_range_succ']
    simp only [iteratedDeriv_zero,pow_zero,one_mul,iteratedDeriv_succ',pow_succ]
    rw [show (∑ j ∈ Finset.range N, (-c)^j*(-c)*
        (iteratedDeriv j (deriv f) b*cis (s*b)-iteratedDeriv j (deriv f) a*cis (s*a))) =
        (-c)*(∑ j ∈ Finset.range N, (-c)^j*
        (iteratedDeriv j (deriv f) b*cis (s*b)-iteratedDeriv j (deriv f) a*cis (s*a))) by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring]
    dsimp only [c]
    ring

/-- The shock's normalized fixed-phase and outgoing symbols are finite
polynomials with real coefficients given by the actual Rodrigues jets.
The formula holds at every positive radius and frequency. -/
theorem trialWave_shock_finite_symbol {m k x : ℝ} (hm : 0 < m) (hk : 0 < k) (hx : 0 < x)
    (l : ℕ) :
    let c : ℂ := (Complex.I*(k : ℂ)*(m : ℂ)*(x : ℂ))⁻¹
    shock m l k x =
      incomingPrimitive k 0 * (∑ j ∈ Finset.range (l+1), c^j*((iteratedDeriv j (legendre l) 1 : ℝ) : ℂ)) -
      incomingPrimitive k (-2*m*x) * (∑ j ∈ Finset.range (l+1), c^j*((iteratedDeriv j (legendre l) (-1) : ℝ) : ℂ)) := by
  intro c
  let A (t : ℝ) : ℂ := legendre l (1-2*t)
  let s := 2*k*m*x
  let d : ℂ := (Complex.I*(s : ℂ))⁻¹
  have hs : 0 < s := by dsimp [s]; positivity
  have hA : ContDiff ℝ ∞ A := Complex.ofRealCLM.contDiff.comp
    ((legendre_smooth l).comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have hAj (j : ℕ) (t : ℝ) : iteratedDeriv j A t =
      (-2:ℂ)^j * ((iteratedDeriv j (legendre l) (1-2*t) : ℝ) : ℂ) := by
    have hSmooth : ContDiff ℝ ∞ (fun t => legendre l (1-2*t)) :=
      (legendre_smooth l).comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
    rw [show A = (fun t => (legendre l (1-2*t) : ℂ)) from rfl,iteratedDeriv_ofReal hSmooth]
    rw [show (fun a : ℝ => legendre l (1-2*a)) = fun a => (fun b => legendre l (1+b)) ((-2)*a) by
      funext a
      rw [show 1-2*a = 1+(-2)*a by ring] ]
    have hShift : ContDiff ℝ j (fun b : ℝ => legendre l (1+b)) :=
      ((legendre_smooth l).comp (contDiff_const.add contDiff_id)).of_le (by simp)
    rw [iteratedDeriv_comp_const_mul hShift (-2)]
    simp only [iteratedDeriv_comp_const_add,Complex.ofReal_mul,
      Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_ofNat]
    rw [show 1+(-2)*t = 1-2*t by ring]
  have hN : iteratedDeriv l (deriv A) = 0 := by
    rw [← iteratedDeriv_succ']
    funext t
    simp [hAj,legendre_deriv_eq_zero]
  have hpart := trialWave_shock_affine_parts hm hk hx l
  have hfin := affine_integral_finite hs (a := 0) (b := 1) (hA.deriv' (n := ∞)) l hN
  have hzero : cis 0 = 1 := by simp [cis]
  simp only [mul_one,mul_zero,hzero,← iteratedDeriv_succ'] at hfin
  change shock m l k x = _
  rw [hpart,hfin,Finset.sum_range_succ',Finset.sum_range_succ']
  have hd : (-d)*(-2) = c := by
    simp only [c,d,s,Complex.ofReal_mul,Complex.ofReal_ofNat]
    field_simp [Complex.I_ne_zero,Complex.ofReal_ne_zero.mpr hm.ne',
      Complex.ofReal_ne_zero.mpr hk.ne',Complex.ofReal_ne_zero.mpr hx.ne']
  have hq : -k*(-2*m*x)=s := by dsimp [s]; ring
  have hp : (Real.sqrt (k/(4*Real.pi)) : ℂ)/(Complex.I*(k : ℂ)) = -incomingPrimitive k 0 := by
    simp [incomingPrimitive,cis,div_neg]
  have hv : incomingPrimitive k (-2*m*x) = incomingPrimitive k 0 * cis s := by
    unfold incomingPrimitive
    rw [hq,mul_zero,hzero,mul_one]
  rw [hp,hv]
  simp only [hAj,iteratedDeriv_zero,mul_one,mul_zero,sub_zero,show (1:ℝ)-2 = -1 by norm_num,
    pow_zero,one_mul]
  have hterm (j : ℕ) : d*(-d)^j*(-2:ℂ)^(j+1) = -c^(j+1) := by
    rw [pow_succ,show d*(-d)^j*((-2:ℂ)^j*(-2)) = -( (-d)*(-2))*(((-d)*(-2))^j) by
      rw [mul_pow]
      ring,hd,pow_succ]
    ring
  have hcoeff (u : ℝ) :
      d*(∑ j ∈ Finset.range l, (-d)^j*((-2:ℂ)^(j+1)*((iteratedDeriv (j+1) (legendre l) u : ℝ) : ℂ))) =
        -(∑ j ∈ Finset.range l, c^(j+1)*((iteratedDeriv (j+1) (legendre l) u : ℝ) : ℂ)) := by
    rw [Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc,← mul_assoc,hterm]
    ring
  have hsum :
      d*(∑ j ∈ Finset.range l, (-d)^j*(
        (-2:ℂ)^(j+1)*((iteratedDeriv (j+1) (legendre l) (-1) : ℝ) : ℂ)*cis s -
        (-2:ℂ)^(j+1)*((iteratedDeriv (j+1) (legendre l) 1 : ℝ) : ℂ))) =
        -(∑ j ∈ Finset.range l, c^(j+1)*((iteratedDeriv (j+1) (legendre l) (-1) : ℝ) : ℂ))*cis s +
        (∑ j ∈ Finset.range l, c^(j+1)*((iteratedDeriv (j+1) (legendre l) 1 : ℝ) : ℂ)) := by
    simp only [mul_sub,Finset.sum_sub_distrib,mul_assoc]
    rw [show (∑ j ∈ Finset.range l, (-d)^j * ((-2:ℂ)^(j+1) *
        (((iteratedDeriv (j+1) (legendre l) (-1) : ℝ) : ℂ)*cis s))) =
        (∑ j ∈ Finset.range l, (-d)^j*((-2:ℂ)^(j+1)*
          ((iteratedDeriv (j+1) (legendre l) (-1) : ℝ) : ℂ)))*cis s by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring]
    rw [← mul_assoc d,hcoeff (-1),hcoeff 1]
    ring
  rw [hsum]
  ring

end QG.Scalar.Barriers
