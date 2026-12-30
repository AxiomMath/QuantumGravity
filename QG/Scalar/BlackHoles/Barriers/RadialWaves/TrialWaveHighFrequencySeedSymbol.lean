import QG.Scalar.BlackHoles.Barriers.RadialWaves.TrialWaveHighFrequencyEdgePhase

/-! The actual Rodrigues endpoint coefficients of the shock seed. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.BH
open scoped ContDiff BigOperators Interval

namespace QG.Scalar.Barriers

/-- All the coefficients at either endpoint of the Rodrigues polynomial.
The descending factorial is zero beyond the degree. -/
theorem trialWave_legendre_endpoint_deriv (l j : ℕ) {a : ℝ} (ha : a^2 = 1) :
    iteratedDeriv j (legendre l) a =
      ((l+j).choose l : ℝ) * (l.descFactorial j : ℝ) * a^(l-j) / 2^j := by
  let R (x : ℝ) := (x^2-1)^l
  let P (x : ℝ) := (x-a)^l
  let Q (x : ℝ) := (x+a)^l
  have hR : R = fun x => P x*Q x := by
    funext x
    simp only [R,P,Q,← mul_pow]
    rw [show x^2-1 = (x-a)*(x+a) by nlinarith only [ha] ]
  have hP : ContDiff ℝ ∞ P := (contDiff_id.sub contDiff_const).pow l
  have hQ : ContDiff ℝ ∞ Q := (contDiff_id.add contDiff_const).pow l
  have hPj (i : ℕ) : iteratedDeriv i P a = if i = l then (l.factorial : ℝ) else 0 := by
    simp only [show P = fun x => (·^l) (x-a) from rfl,
      iteratedDeriv_comp_sub_const (f := fun x : ℝ => x^l), sub_self, iteratedDeriv_fun_pow_zero]
    split_ifs <;> simp
  have hQj (i : ℕ) : iteratedDeriv i Q a = (l.descFactorial i : ℝ)*(2*a)^(l-i) := by
    simp only [show Q = fun x => (·^l) (x+a) from rfl,
      iteratedDeriv_comp_add_const (f := fun x : ℝ => x^l), iteratedDeriv_pow]
    congr 2
    ring
  have hsum : iteratedDeriv (l+j) R a =
      ((l+j).choose l : ℝ)*(l.factorial : ℝ)*((l.descFactorial j : ℝ)*(2*a)^(l-j)) := by
    rw [hR, iteratedDeriv_fun_mul ((hP.of_le (by simp)).contDiffAt)
      ((hQ.of_le (by simp)).contDiffAt)]
    rw [Finset.sum_eq_single l]
    · rw [hPj,hQj,ite_eq_left rfl,Nat.add_sub_cancel_left]
    · intro i _ hil
      rw [hPj,ite_eq_right hil,mul_zero,zero_mul]
    · intro hl
      exact False.elim (hl (Finset.mem_range.mpr (by omega)))
  have hLeg : legendre l = fun x => (((2:ℝ)^l*l.factorial)⁻¹)*iteratedDeriv l R x := by
    funext x
    exact div_eq_inv_mul _ _
  have hIter : iteratedDeriv j (iteratedDeriv l R) = iteratedDeriv (l+j) R := by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      Nat.add_comm l j, Function.iterate_add]
    rfl
  rw [hLeg,iteratedDeriv_const_mul_field,hIter,hsum]
  by_cases hj : j ≤ l
  · have hfact : (l.factorial : ℝ) ≠ 0 := by positivity
    have hp : (2 : ℝ)^l = 2^(l-j)*2^j := by rw [← pow_add, Nat.sub_add_cancel hj]
    rw [mul_pow]
    field_simp [hfact]
    rw [hp]
    ring
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hj)]
    simp

/-- The first two nonleading jets at the actual outgoing shock endpoint. -/
theorem trialWave_legendre_outgoing_two_jets (l : ℕ) :
    let L : ℝ := l*(l+1)
    deriv (legendre l) (-1) = -(-1:ℝ)^l*L/2 ∧
    iteratedDeriv 2 (legendre l) (-1) = (-1:ℝ)^l*L*(L-2)/8 := by
  dsimp only
  constructor
  · rw [← iteratedDeriv_one, trialWave_legendre_endpoint_deriv l 1 (by norm_num),
      Nat.choose_succ_self_right,Nat.descFactorial_one]
    rcases eq_or_ne l 0 with rfl | hl
    · norm_num
    · have hpow : (-1:ℝ)^l = (-1)^(l-1)*(-1) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hpow]
      push_cast
      ring
  · rw [trialWave_legendre_endpoint_deriv l 2 (by norm_num)]
    by_cases hl : 2 ≤ l
    · have hpow : (-1:ℝ)^l = (-1)^(l-2) := by
        conv_lhs => rw [← Nat.sub_add_cancel hl, pow_add]
        norm_num
      have hchoose := Nat.choose_mul_succ_eq (l+1) l
      simp only [Nat.choose_succ_self_right, show l+1+1 = l+2 by omega,
        show l+2-l = 2 by omega] at hchoose
      have hc : ((l+2).choose l : ℝ)*2 = ((l:ℝ)+1)*(l+2) := by exact_mod_cast hchoose.symm
      rw [hpow,Nat.descFactorial_succ,Nat.descFactorial_one,Nat.cast_mul,Nat.cast_sub (by omega)]
      calc
        _ = (((l+2).choose l : ℝ)*2)*((l:ℝ)-1)*l*(-1:ℝ)^(l-2)/8 := by ring
        _ = _ := by rw [hc]; ring
    · obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
      all_goals norm_num [Nat.descFactorial_succ, Nat.descFactorial_one]

/-- The actual shock has all its oscillatory terms at the fixed zero
phase and the outgoing affine phase, with an exact signed residual. -/
theorem trialWave_shock_endpoint_expansion (m x : ℝ) {k : ℝ} (hk : 0 < k) (l n : ℕ) :
    let a := -2*m*x
    let φ (v : ℝ) := -v
    let g (v : ℝ) : ℂ := legendre l (1+v/(m*x))
    let r := (Complex.I*(k : ℂ))⁻¹
    shock m l k x = (Real.sqrt (k/(4*Real.pi)) : ℂ) *
      (trialWavePhaseEndpoint φ 0 r n g - trialWavePhaseEndpoint φ a r n g*cis (k*φ a) +
        (-r)^n * (∫ v in a..0, trialWavePhaseResidual φ n g v*cis (k*φ v))) := by
  dsimp only
  let φ (v : ℝ) := -v
  let g (v : ℝ) : ℂ := legendre l (1+v/(m*x))
  have hP : ContDiff ℝ ∞ (fun v : ℝ => (v^2-1)^l) :=
    ((contDiff_id.pow 2).sub contDiff_const).pow l
  have hD (j : ℕ) : ContDiff ℝ ∞ (iteratedDeriv j (fun v : ℝ => (v^2-1)^l)) := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using hP
    | succ j ih => simpa only [iteratedDeriv_succ] using ih.deriv' (n := ∞)
  have hLeg : ContDiff ℝ ∞ (legendre l) := (hD l).div_const _
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp
    (hLeg.comp (contDiff_const.add (contDiff_id.div_const _)))
  have hφ : ∀ v : ℝ, deriv φ v ≠ 0 := by
    intro v
    have hd : HasDerivAt φ (-1) v := (hasDerivAt_id' v).neg
    rw [hd.deriv]
    norm_num
  have hE := trialWave_phase_endpoint_expansion (a := -2*m*x) (b := 0) (φ := φ)
    (g := g) hk (fun _ _ => contDiffAt_id.neg) (fun v _ => hφ v)
    (fun _ _ => hg.contDiffAt) n
  have hS : shock m l k x = (Real.sqrt (k/(4*Real.pi)) : ℂ) *
      ∫ v in (-2*m*x)..0, g v*cis (k*φ v) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro v _
    simp only [jin,g,φ,mul_neg,neg_mul]
    ring
  simpa only [φ,g,neg_zero,mul_zero,show cis 0 = 1 by simp [cis],mul_one] using
    hS.trans (congrArg ((Real.sqrt (k/(4*Real.pi)) : ℂ) * ·) hE)

end QG.Scalar.Barriers
