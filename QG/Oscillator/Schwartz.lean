import QG.Oscillator.Hermite
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.MeasureTheory.Function.L2Space

/-! The canonical position and momentum operators on the Lebesgue Schwartz space. -/

noncomputable section

open MeasureTheory MvPolynomial
open scoped BigOperators ComplexConjugate ContDiff InnerProductSpace LineDeriv

namespace QG.Oscillator
open ScalarModel

variable {n : ℕ} {hbar : ℝ}

private def coordinateCLM (i : Fin n) : Coord n →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj i)

private theorem coordinate_hasTemperateGrowth (i : Fin n) :
    (fun x : Coord n => (x i : ℂ)).HasTemperateGrowth :=
  (coordinateCLM i).hasTemperateGrowth

/-- The canonical position or momentum operator preserving the Schwartz space. -/
def schwartzCanonical (hbar : ℝ) (v : Variable n) (f : SchwartzMap (Coord n) ℂ) :
    SchwartzMap (Coord n) ℂ :=
  match v with
  | .inl i => SchwartzMap.smulLeftCLM ℂ (fun x : Coord n => (x i : ℂ)) f
  | .inr i => (-Complex.I * (hbar : ℂ)) • ∂_{EuclideanSpace.single i (1 : ℝ)} f

theorem schwartzCanonical_apply (hbar : ℝ) (v : Variable n) (f : SchwartzMap (Coord n) ℂ)
    (x : Coord n) : schwartzCanonical hbar v f x = canonical hbar v f x := by
  cases v with
  | inl i =>
    rw [schwartzCanonical, SchwartzMap.smulLeftCLM_apply_apply (coordinate_hasTemperateGrowth i)]
    rfl
  | inr i => rfl

private theorem schwartz_inner_eq_integral (f g : SchwartzMap (Coord n) ℂ) :
    ⟪f.toLp 2 volume, g.toLp 2 volume⟫_ℂ = ∫ x, ⟪f x, g x⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with x hf hg
  rw [hf, hg]

/-- Each canonical generator is symmetric in the Lebesgue L² inner product on Schwartz maps. -/
theorem schwartzCanonical_symmetric (hbar : ℝ) (v : Variable n)
    (f g : SchwartzMap (Coord n) ℂ) :
    ⟪(schwartzCanonical hbar v f).toLp 2 volume, g.toLp 2 volume⟫_ℂ =
      ⟪f.toLp 2 volume, (schwartzCanonical hbar v g).toLp 2 volume⟫_ℂ := by
  rw [schwartz_inner_eq_integral, schwartz_inner_eq_integral]
  simp only [schwartzCanonical_apply, RCLike.inner_apply']
  cases v with
  | inl i =>
    congr 1
    funext x
    simp only [canonical, map_mul, Complex.conj_ofReal]
    ring
  | inr i =>
    let u : Coord n := EuclideanSpace.single i 1
    let L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
      (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap
    have hibp : (∫ x, conj (f x) * (∂_{u} g) x) = -∫ x, conj ((∂_{u} f) x) * g x :=
      SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume) f g L u
    change (∫ x, conj (-Complex.I * (hbar : ℂ) * (∂_{u} f) x) * g x) =
      ∫ x, conj (f x) * (-Complex.I * (hbar : ℂ) * (∂_{u} g) x)
    calc
      _ = (Complex.I * (hbar : ℂ)) * ∫ x, conj ((∂_{u} f) x) * g x := by
        rw [← integral_const_mul]
        congr 1
        funext x
        simp only [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal, mul_assoc]
      _ = (-Complex.I * (hbar : ℂ)) * ∫ x, conj (f x) * (∂_{u} g) x := by
        rw [hibp]
        ring
      _ = _ := by
        rw [← integral_const_mul]
        congr 1
        funext x
        ring

private theorem polyAt_hasTemperateGrowth (p : CorePoly n) :
    (polyAt p).HasTemperateGrowth := by
  unfold polyAt
  induction p using MvPolynomial.induction_on with
  | C z => simpa only [eval_C] using Function.HasTemperateGrowth.const z
  | add p q hp hq => simpa only [map_add, Pi.add_def] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, eval_X, Pi.mul_def] using (hp.mul (coordinate_hasTemperateGrowth i))

private theorem realize_smooth (p : CorePoly n) : ContDiff ℝ ∞ (realize hbar p) := by
  have hGauss : ContDiff ℝ ∞ (gaussian hbar : Wave n) :=
    Complex.ofRealCLM.contDiff.comp (((contDiff_norm_sq ℝ).neg.div_const (2 * hbar)).exp)
  exact (polyAt_hasTemperateGrowth p).1.mul hGauss

private theorem gaussian_weight_bound (hh : 0 < hbar) (m : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (1 + r) ^ m * Real.exp (-r ^ 2 / (2 * hbar)) ≤ (m.factorial : ℝ) * Real.exp (1 + hbar / 2) := by
  have hfac : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hpow := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (1 + r) (by positivity) m)
  calc
    _ ≤ (Real.exp (1 + r) * (m.factorial : ℝ)) * Real.exp (-r ^ 2 / (2 * hbar)) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (m.factorial : ℝ) * Real.exp (1 + r + -r ^ 2 / (2 * hbar)) := by
      rw [Real.exp_add (1 + r)]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hfac.le
      have hexp : r - hbar / 2 ≤ r ^ 2 / (2 * hbar) := by
        apply (le_div_iff₀ (show 0 < 2 * hbar by positivity)).mpr
        nlinarith [sq_nonneg (r - hbar)]
      rw [neg_div]
      linarith

private def derivativePoly (hbar : ℝ) (p : CorePoly n) (i : Fin n) : CorePoly n :=
  pderiv i p - (hbar : ℂ)⁻¹ • (X i * p)

private theorem realize_fderiv_single (p : CorePoly n) (x : Coord n) (i : Fin n) :
    fderiv ℝ (realize hbar p) x (EuclideanSpace.single i 1) = realize hbar (derivativePoly hbar p i) x := by
  change fderiv ℝ (polyAt p * gaussian hbar) x (EuclideanSpace.single i 1) = _
  rw [fderiv_mul (polyAt_diff p x) (gaussian_diff hbar x), add_apply, smul_apply, smul_apply,
    polyAt_deriv, gaussian_deriv hbar]
  simp only [derivativePoly, realize_apply, polyAt, smul_eq_C_mul, smul_eq_mul, map_mul, map_sub,
    eval_C, eval_X, div_eq_mul_inv]
  ring

private def coordinateMultiplier (i : Fin n) : ℂ →L[ℝ] Coord n →L[ℝ] ℂ :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight (coordinateCLM i)).restrictScalars ℝ

private theorem realize_fderiv_sum (p : CorePoly n) :
    fderiv ℝ (realize hbar p) = fun x => ∑ i, coordinateMultiplier i (realize hbar (derivativePoly hbar p i) x) := by
  funext x
  ext y : 1
  have hy : ∑ i : Fin n, y i • EuclideanSpace.single i (1 : ℝ) = y := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr y
  calc
    fderiv ℝ (realize hbar p) x y = fderiv ℝ (realize hbar p) x (∑ i : Fin n, y i • EuclideanSpace.single i 1) :=
      congrArg _ hy.symm
    _ = _ := by
      simp only [sum_apply, map_sum, map_smul, realize_fderiv_single]
      apply Finset.sum_congr rfl
      intro i hi
      change (y i : ℝ) • realize hbar (derivativePoly hbar p i) x =
        realize hbar (derivativePoly hbar p i) x * (y i : ℂ)
      rw [Complex.real_smul, mul_comm]

private theorem realize_rapid_decay (hh : 0 < hbar) (k j : ℕ) (p : CorePoly n) :
    ∃ C : ℝ, ∀ x : Coord n, ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (realize hbar p) x‖ ≤ C := by
  induction j generalizing p with
  | zero =>
    obtain ⟨d, A, hA, h⟩ := (polyAt_hasTemperateGrowth p).norm_iteratedFDeriv_le_uniform 0
    refine ⟨A * ((k + d).factorial : ℝ) * Real.exp (1 + hbar / 2), fun x => ?_⟩
    have hpoly : ‖polyAt p x‖ ≤ A * (1 + ‖x‖) ^ d := by
      simpa only [norm_iteratedFDeriv_zero] using h 0 le_rfl x
    rw [norm_iteratedFDeriv_zero, realize_apply, norm_mul, gaussian, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ (1 + ‖x‖) ^ k * (A * (1 + ‖x‖) ^ d * Real.exp (-‖x‖ ^ 2 / (2 * hbar))) := by
        gcongr
        linarith
      _ = A * ((1 + ‖x‖) ^ (k + d) * Real.exp (-‖x‖ ^ 2 / (2 * hbar))) := by
        rw [pow_add]
        ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (gaussian_weight_bound hh _ _ (norm_nonneg x)) hA
  | succ j ih =>
    choose C hC using fun i => ih (derivativePoly hbar p i)
    refine ⟨∑ i, ‖coordinateMultiplier i‖ * C i, fun x => ?_⟩
    let f (i : Fin n) := realize hbar (derivativePoly hbar p i)
    have hf (i : Fin n) : ContDiff ℝ j (f i) := (realize_smooth _).of_le (by simp)
    have hs (i : Fin n) : ContDiff ℝ j (coordinateMultiplier i ∘ f i) :=
      (coordinateMultiplier i).contDiff.comp (hf i)
    rw [← norm_iteratedFDeriv_fderiv, realize_fderiv_sum]
    change ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (fun y => ∑ i, (coordinateMultiplier i ∘ f i) y) x‖ ≤ _
    rw [iteratedFDeriv_fun_sum_apply (fun i _ => (hs i).contDiffAt)]
    calc
      _ ≤ ‖x‖ ^ k * ∑ i, ‖iteratedFDeriv ℝ j (coordinateMultiplier i ∘ realize hbar (derivativePoly hbar p i)) x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        calc
          _ ≤ ‖x‖ ^ k * (‖coordinateMultiplier i‖ * ‖iteratedFDeriv ℝ j (realize hbar (derivativePoly hbar p i)) x‖) :=
            mul_le_mul_of_nonneg_left ((coordinateMultiplier i).norm_iteratedFDeriv_comp_left
              (hf i).contDiffAt le_rfl) (by positivity)
          _ = ‖coordinateMultiplier i‖ * (‖x‖ ^ k * ‖iteratedFDeriv ℝ j (realize hbar (derivativePoly hbar p i)) x‖) := by
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hC i x) (norm_nonneg (coordinateMultiplier i))

/-- A Hermite core polynomial realized as a Schwartz map with the common Gaussian. -/
def schwartzRealize (hh : 0 < hbar) (p : CorePoly n) : SchwartzMap (Coord n) ℂ where
  toFun := realize hbar p
  smooth' := realize_smooth p
  decay' k j := realize_rapid_decay hh k j p

theorem schwartzRealize_apply (hh : 0 < hbar) (p : CorePoly n) (x : Coord n) :
    schwartzRealize hh p x = realize hbar p x := rfl

end QG.Oscillator
