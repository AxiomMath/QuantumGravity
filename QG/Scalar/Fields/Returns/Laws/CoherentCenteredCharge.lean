import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Uniform moments for the centered and normalized compound Poisson law. -/

noncomputable section
open MeasureTheory
open Filter Asymptotics
open scoped Topology
namespace QG.Scalar.Fields

private theorem bounded_exp_jets {ι : Type*} (f : ι → ℝ → ℂ)
    (hf : ∀ s (m : ℕ), ContDiff ℝ m (f s))
    (hzero : ∀ s, f s 0 = 0)
    (hb : ∀ m : ℕ, ∃ B : ℝ, ∀ s, ‖iteratedDeriv m (f s) 0‖ ≤ B) (m : ℕ) :
    ∃ B : ℝ, ∀ s, ‖iteratedDeriv m (fun t => Complex.exp (f s t)) 0‖ ≤ B := by
  choose C hC using hb
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => exact ⟨1, fun s => by simp [hzero s]⟩
    | succ m =>
      have hI (j : Fin (m + 1)) := ih (m - j.val) (by omega)
      choose D hD using hI
      refine ⟨∑ j : Fin (m + 1), (m.choose j.val : ℝ) * (C (j.val + 1) * D j), fun s => ?_⟩
      let g (t : ℝ) := Complex.exp (f s t)
      have hg : ContDiff ℝ m g := Complex.contDiff_exp.comp (hf s m)
      have he : deriv g = fun t => deriv (f s) t * g t := by
        funext t
        simpa only [g, mul_comm] using (((hf s 1).differentiable (by norm_num) t).hasDerivAt.cexp).deriv
      change ‖iteratedDeriv (m + 1) g 0‖ ≤ _
      have hdf : ContDiff ℝ m (deriv (f s)) := ContDiff.deriv' (by simpa only [Nat.cast_add, Nat.cast_one] using hf s (m + 1))
      rw [iteratedDeriv_succ', he, iteratedDeriv_fun_mul
        hdf.contDiffAt hg.contDiffAt,
        ← Fin.sum_univ_eq_sum_range]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      simp only [norm_mul, Complex.norm_natCast, ← iteratedDeriv_succ']
      have hCb := hC (j.val + 1) s
      have hDb : ‖iteratedDeriv (m - j.val) g 0‖ ≤ D j := hD j s
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hCb hDb (norm_nonneg _)
        ((norm_nonneg _).trans hCb)) (Nat.cast_nonneg _)

/-- The log characteristic of a compound Poisson law with jump intensity
`ρ`, centered by its mean and divided by the square root of its intensity
factor. Here the factor is `s²`. -/
def centeredPoissonExponent (ρ : Measure ℝ) (s t : ℝ) : ℂ :=
  (s ^ 2 : ℝ) * (charFun ρ (s⁻¹ * t) - (ρ.real Set.univ : ℂ) -
    (s⁻¹ * t : ℝ) * (∫ p, p ∂ρ) * Complex.I)

private theorem centeredPoissonExponent_smooth {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : ∀ m : ℕ, MemLp id m ρ) (s : ℝ) (m : ℕ) :
    ContDiff ℝ m (centeredPoissonExponent ρ s) := by
  unfold centeredPoissonExponent
  have hl : ContDiff ℝ m (fun t : ℝ => (s⁻¹ * t : ℝ) * ((∫ p, p ∂ρ : ℝ) : ℂ) * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).mul contDiff_const
  exact contDiff_const.mul ((((contDiff_charFun (hρ m)).comp (by fun_prop)).sub contDiff_const).sub hl)

private theorem centeredPoissonExponent_zero {ρ : Measure ℝ} [IsFiniteMeasure ρ] (s : ℝ) :
    centeredPoissonExponent ρ s 0 = 0 := by
  simp [centeredPoissonExponent, charFun_zero]

private theorem centeredPoissonExponent_first {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : ∀ m : ℕ, MemLp id m ρ) (s : ℝ) :
    iteratedDeriv 1 (centeredPoissonExponent ρ s) 0 = 0 := by
  have hcomp : ContDiff ℝ 1 (fun t => charFun ρ (s⁻¹ * t)) :=
    (contDiff_charFun (hρ 1)).comp (by fun_prop)
  let ℓ (t : ℝ) : ℂ := (s⁻¹ * t : ℝ) * (∫ p, p ∂ρ) * Complex.I
  have hℓ : ContDiff ℝ 1 ℓ :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).mul contDiff_const
  unfold centeredPoissonExponent
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub (hcomp.sub contDiff_const).contDiffAt
    hℓ.contDiffAt, iteratedDeriv_fun_sub hcomp.contDiffAt contDiffAt_const,
    iteratedDeriv_const, ite_eq_right (by decide : 1 ≠ 0), sub_zero]
  have hc := congrFun (iteratedDeriv_comp_const_smul (contDiff_charFun (hρ 1)) s⁻¹) 0
  simp only [mul_zero, Complex.real_smul] at hc
  rw [hc, iteratedDeriv_charFun_zero (hρ 1)]
  have hℓ' : iteratedDeriv 1 ℓ 0 = (s⁻¹ : ℝ) * (∫ p, p ∂ρ) * Complex.I := by
    rw [iteratedDeriv_one]
    have h := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul ((s⁻¹ : ℝ) : ℂ)).mul_const
      ((∫ p, p ∂ρ : ℝ) : ℂ)).mul_const Complex.I
    simpa only [ℓ, Complex.ofReal_mul, Complex.ofRealCLM_apply,
      Complex.ofReal_one, mul_one] using h.deriv
  rw [hℓ']
  simp only [pow_one]
  ring

private theorem centeredPoissonExponent_higher {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : ∀ m : ℕ, MemLp id m ρ) {m : ℕ} (hm : 2 ≤ m) (s : ℝ) :
    iteratedDeriv m (centeredPoissonExponent ρ s) 0 =
      ((s ^ 2 * (s⁻¹) ^ m : ℝ) : ℂ) * iteratedDeriv m (charFun ρ) 0 := by
  have hcomp : ContDiff ℝ m (fun t => charFun ρ (s⁻¹ * t)) :=
    (contDiff_charFun (hρ m)).comp (by fun_prop)
  let ℓ (t : ℝ) : ℂ := (s⁻¹ * t : ℝ) * (∫ p, p ∂ρ) * Complex.I
  have hℓ : ContDiff ℝ m ℓ :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).mul contDiff_const
  unfold centeredPoissonExponent
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub (hcomp.sub contDiff_const).contDiffAt
    hℓ.contDiffAt, iteratedDeriv_fun_sub hcomp.contDiffAt contDiffAt_const,
    iteratedDeriv_const, ite_eq_right (by omega : m ≠ 0), sub_zero]
  have hc := congrFun (iteratedDeriv_comp_const_smul (contDiff_charFun (hρ m)) s⁻¹) 0
  simp only [mul_zero, Complex.real_smul] at hc
  rw [hc]
  have hℓ' : iteratedDeriv m ℓ 0 = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    have he : deriv ℓ = fun _ : ℝ => (s⁻¹ : ℝ) * (∫ p, p ∂ρ) * Complex.I := by
      funext t
      have h := (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ((s⁻¹ : ℝ) : ℂ)).mul_const
        ((∫ p, p ∂ρ : ℝ) : ℂ)).mul_const Complex.I
      simpa only [ℓ, Complex.ofReal_mul, Complex.ofRealCLM_apply,
        Complex.ofReal_one, mul_one] using h.deriv
    rw [show 2 + j = (j+1)+1 by omega, iteratedDeriv_succ', he,
      iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero j)]
  rw [hℓ', sub_zero, Complex.ofReal_mul, mul_assoc]

/-- The moments of every fixed even order are bounded uniformly for
compound Poisson intensities `s²` with `s ≥ 1`, after centering and dividing
by `s`. Only the finite moments of the jump measure enter the bound. -/
theorem centered_compoundPoisson_even_moment_bound {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : ∀ m : ℕ, MemLp id m ρ) (μ : ℝ → Measure ℝ)
    (hμ : ∀ s, IsFiniteMeasure (μ s))
    (hI : ∀ s (m : ℕ), MemLp id m (μ s))
    (hchar : ∀ s t, 1 ≤ s → charFun (μ s) t = Complex.exp (centeredPoissonExponent ρ s t))
    (k : ℕ) : ∃ B : ℝ, ∀ s, 1 ≤ s → (∫ p, p ^ (2*k) ∂μ s) ≤ B := by
  let f (s : Set.Ici (1 : ℝ)) := centeredPoissonExponent ρ s.val
  have hJet (m : ℕ) : ∃ B : ℝ, ∀ s : Set.Ici (1 : ℝ), ‖iteratedDeriv m (f s) 0‖ ≤ B := by
    by_cases hm : m < 2
    · refine ⟨0, fun s => ?_⟩
      have h : m = 0 ∨ m = 1 := by omega
      rcases h with rfl | rfl
      · simp [f, centeredPoissonExponent_zero]
      · simp [f, centeredPoissonExponent_first hρ]
    · refine ⟨‖iteratedDeriv m (charFun ρ) 0‖, fun s => ?_⟩
      have hs : 1 ≤ (s : ℝ) := s.property
      have hp : 0 < (s : ℝ) := zero_lt_one.trans_le hs
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m by omega)
      have hc : (s : ℝ)^2 * (s.val⁻¹)^(2+j) = (s.val⁻¹)^j := by
        rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp.ne', one_pow, one_mul]
      dsimp only [f]
      rw [centeredPoissonExponent_higher hρ (by omega), norm_mul, hc,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (inv_nonneg.mpr hp.le)
        (inv_le_one_of_one_le₀ hs))
  obtain ⟨B, hB⟩ := bounded_exp_jets f (fun s => centeredPoissonExponent_smooth hρ s)
    (fun s => centeredPoissonExponent_zero s) hJet (2*k)
  refine ⟨B, fun s hs => ?_⟩
  let _ := hμ s
  have he : charFun (μ s) = fun t => Complex.exp (f ⟨s, hs⟩ t) := funext fun t => hchar s t hs
  have hb := hB ⟨s, hs⟩
  rw [← he, iteratedDeriv_charFun_zero (hI s (2*k)), norm_mul, norm_pow,
    Complex.norm_I, one_pow, one_mul, Complex.norm_real, Real.norm_of_nonneg] at hb
  · exact hb
  · exact integral_nonneg fun p => by rw [pow_mul]; positivity

/-- For a finite jump measure with a second moment, the centered Poisson log
characteristic at unit argument converges to minus half that jump moment. -/
theorem centeredPoissonExponent_tendsto {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : MemLp id 2 ρ) :
    Tendsto (fun s : ℝ => centeredPoissonExponent ρ s 1) atTop
      (𝓝 (-(((∫ p : ℝ, p ^ 2 ∂ρ) : ℝ) : ℂ) / 2)) := by
  let m : ℝ := ∫ p, p ∂ρ
  let Q : ℝ := ∫ p : ℝ, p ^ 2 ∂ρ
  let P (t : ℝ) : ℂ := (ρ.real Set.univ : ℂ) + m * t * Complex.I - (Q * t^2 : ℝ) / 2
  have hT (t : ℝ) : taylorWithinEval (charFun ρ) 2 Set.univ 0 t = P t := by
    rw [taylorWithinEval_charFun_zero (n := 2) hρ]
    simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, integral_const,
      smul_eq_mul, mul_comm (ρ.real Set.univ) (1 : ℝ), one_mul, Nat.factorial_one, pow_one,
      Nat.factorial_two, Nat.cast_ofNat, P, m, Q, Complex.ofReal_mul, Complex.ofReal_pow, mul_pow,
      Complex.I_sq]
    ring
  have hSmall := taylor_isLittleO_univ (x₀ := (0 : ℝ)) (n := 2) (contDiff_charFun hρ)
  simp only [sub_zero, hT] at hSmall
  have hRatio := hSmall.tendsto_inv_smul_nhds_zero.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hAdd := hRatio.add_const (-((Q : ℝ) : ℂ) / 2)
  rw [zero_add] at hAdd
  apply hAdd.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  dsimp only [Function.comp_def]
  have hC : s ^ 2 * (s⁻¹)^2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hs.ne', one_pow]
  rw [show ((s⁻¹)^2 : ℝ)⁻¹ = s^2 by simp [inv_pow], Complex.real_smul,
    centeredPoissonExponent, mul_one]
  simp only [P, Complex.ofReal_mul, Complex.ofReal_pow]
  have hCc := congrArg Complex.ofReal hC
  push_cast at hCc
  simp only [Complex.ofReal_inv]
  linear_combination -((Q : ℝ) : ℂ) / 2 * (hCc.symm)

end QG.Scalar.Fields
