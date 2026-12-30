import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Taylor bounds on signed intervals, with the actual derivatives at zero. -/

noncomputable section
open Set Metric ContinuousLinearMap
open scoped ContDiff
namespace QG.Scalar.Geometry.Dirichlet

/-- Rescaling a smooth real ray scales its (k)-th derivative by (c^k)
at each point whose image stays in the open regularity interval. -/
theorem iteratedDeriv_comp_scale_on_open {f : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V)
    {k : ℕ} (hf : ContDiffOn ℝ k f V) {c x : ℝ} (hx : c*x ∈ V) :
    iteratedDeriv k (fun s => f (c*s)) x = c^k * iteratedDeriv k f (c*x) := by
  let L := c • (ContinuousLinearMap.id ℝ ℝ)
  have hOpen : IsOpen (L ⁻¹' V) := hV.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right hf hV.uniqueDiffOn hOpen.uniqueDiffOn
    (show L x ∈ V from hx) (i := k) le_rfl
  have h₁ : x ∈ L ⁻¹' V := hx
  rw [iteratedFDerivWithin_of_isOpen _ hOpen h₁, iteratedFDerivWithin_of_isOpen _ hV (show L x ∈ V from hx)] at h
  simp_rw [iteratedDeriv_eq_iteratedFDeriv]
  change _ = c^k * (iteratedFDeriv ℝ k f (c*x)) (fun _ => 1)
  have hL (u : ℝ) : L u = c*u := rfl
  change (iteratedFDeriv ℝ k (f ∘ ⇑L) x) (fun _ => 1) = _
  have he' : (iteratedFDeriv ℝ k (f ∘ ⇑L) x) (fun _ => 1) =
      (iteratedFDeriv ℝ k f (c*x)) (fun _ => c) := by
    have he := congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) ℝ => T (fun _ => 1)) h
    simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hL, mul_one] using he
  rw [he']
  have hScale := (iteratedFDeriv ℝ k f (c*x)).map_smul_univ
    (fun _ : Fin k => c) (fun _ => (1 : ℝ))
  simpa only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hScale

/-- The first- and second-order Taylor polynomials on any signed
segment strictly inside a common smooth ball. -/
theorem signedTaylor_remainders {r C : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (ball 0 r))
    (hC : ∀ u ∈ ball (0 : ℝ) r, ∀ k, k = 2 ∨ k = 3 → ‖iteratedDeriv k f u‖ ≤ C)
    {s : ℝ} (hs : s ∈ ball (0 : ℝ) r) :
    |f s - (f 0+s*deriv f 0)| ≤ C*|s|^2 ∧
      |f s - (f 0+s*deriv f 0+s^2*iteratedDeriv 2 f 0/2)| ≤ C*|s|^3/2 := by
  let g (u : ℝ) := f (s*u)
  let I := Icc (0 : ℝ) 1
  let V := (fun u : ℝ => s*u) ⁻¹' ball (0 : ℝ) r
  have hLin : ContDiff ℝ 3 (fun u : ℝ => s*u) := contDiff_const.mul contDiff_id
  have hV : IsOpen V := isOpen_ball.preimage hLin.continuous
  have hNeu (u : ℝ) (hu : u ∈ I) : u ∈ V := by
    change s*u ∈ ball (0 : ℝ) r
    rw [mem_ball, dist_zero_right, norm_mul, Real.norm_of_nonneg hu.1]
    exact (mul_le_of_le_one_right (norm_nonneg _) hu.2).trans_lt (by
      simpa only [mem_ball,dist_zero_right] using hs)
  have hg : ContDiffOn ℝ 3 g V := hf.comp hLin.contDiffOn (fun _ h => h)
  have hUnique : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one
  have hDer (u : ℝ) (hu : u ∈ I) (k : ℕ) (hk : k ≤ 3) :
      iteratedDerivWithin k g I u = s^k * iteratedDeriv k f (s*u) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hUnique
      ((hg.contDiffAt (hV.mem_nhds (hNeu u hu))).of_le (by exact_mod_cast hk)) hu]
    exact iteratedDeriv_comp_scale_on_open isOpen_ball (hf.of_le (by exact_mod_cast hk)) (hNeu u hu)
  have hBd (u : ℝ) (hu : u ∈ I) (k : ℕ) (hk : k = 2 ∨ k = 3) :
      ‖iteratedDerivWithin k g I u‖ ≤ C*|s|^k := by
    rw [hDer u hu k (by omega),norm_mul,norm_pow,Real.norm_eq_abs s,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC _ (hNeu u hu) k hk) (by positivity)
  have h01 : (0 : ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
  have h11 : (1 : ℝ) ∈ I := ⟨zero_le_one,le_rfl⟩
  have hOne := taylor_mean_remainder_bound (f := g) (n := 1) (C := C*|s|^2) zero_le_one
    ((hg.mono hNeu).of_le (by norm_num)) h11 (fun u hu => hBd u hu 2 (Or.inl rfl))
  have hTwo := taylor_mean_remainder_bound (f := g) (n := 2) (C := C*|s|^3) zero_le_one
    (hg.mono hNeu) h11 (fun u hu => hBd u hu 3 (Or.inr rfl))
  have hd₁ : iteratedDerivWithin 1 g I 0 = s*deriv f 0 := by
    simpa only [pow_one, mul_zero, iteratedDeriv_one] using hDer 0 h01 1 (by decide)
  have hd₂ : iteratedDerivWithin 2 g I 0 = s^2*iteratedDeriv 2 f 0 := by
    simpa only [mul_zero] using hDer 0 h01 2 (by decide)
  have hPoly₁ : taylorWithinEval g 1 I 0 1 = f 0+s*deriv f 0 := by
    rw [show taylorWithinEval g 1 I 0 1 = _ from taylorWithinEval_succ g 0 I 0 1,
      taylor_within_zero_eval, hd₁]
    norm_num [g]
  have hPoly₂ : taylorWithinEval g 2 I 0 1 = f 0+s*deriv f 0+s^2*iteratedDeriv 2 f 0/2 := by
    rw [show taylorWithinEval g 2 I 0 1 = _ from taylorWithinEval_succ g 1 I 0 1,
      hPoly₁, hd₂]
    norm_num
    ring
  change ‖g 1 - taylorWithinEval g 1 I 0 1‖ ≤ _ at hOne
  change ‖g 1 - taylorWithinEval g 2 I 0 1‖ ≤ _ at hTwo
  rw [hPoly₁] at hOne
  rw [hPoly₂] at hTwo
  exact ⟨by simpa [g, Real.norm_eq_abs] using hOne,
    by simpa [g, Real.norm_eq_abs, Nat.factorial_succ] using hTwo⟩

end QG.Scalar.Geometry.Dirichlet
