import QG.Scalar.Laboratory.Resets.ResetShellIntegral
import QG.Scalar.Fields.Returns.Sharp.SharpReturnShearKernel

/-! The actual white spin symbol with the sharper dyadic ratio retained
before taking the square integral. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson WhiteSymbol
open private legScale_eq constantScale constantScale_pos sqrt_mul_radius_div
  from QG.Boson.WhiteSymbol.Scaling
open private cutoff_weight_permute integral_diagonal_average
  from QG.Scalar.Fields.Returns.Sharp.SharpReturnSupportedSymbol
open private trilinear_eq_of_diagonal from QG.Scalar.Fields.Returns.Sharp.SharpReturnShearKernel

private theorem resetCutRatio_permute (cut : ShearCut) (k : Shell 3)
    (σ : Equiv.Perm (Fin 3)) : resetCutRatio cut (k ∘ σ) = resetCutRatio cut k := by
  unfold resetCutRatio
  rw [cutoff_weight_permute]
  simp only [Function.comp_apply, Equiv.sum_comp σ (fun j => ‖k j‖),
    Equiv.prod_comp σ (fun j => ‖k j‖)]

private theorem scaledSymbol_ratio (c : Constants) (cut : ShearCut)
    {T : Shell 3 → Spins 3 → ℂ} {C : ℝ}
    (hT : ∀ k, (∀ j, k j ≠ 0) → ∀ a, ‖T k a‖ ≤ C * (∑ j, ‖k j‖) / ∏ j, ‖k j‖)
    (k : Shell 3) (a : Spins 3) :
    ‖scaledSymbol c cut T k a‖ ≤ (constantScale c * C) * resetCutRatio cut k := by
  by_cases hw : cut.weight k = 0
  · simp [scaledSymbol, resetCutRatio, hw]
  let P := ∏ j, ‖k j‖
  let R := ∑ j, ‖k j‖
  have hk := (weight_small cut k hw).2
  have hP : 0 < P := Finset.prod_pos fun j _ => norm_pos_iff.mpr (hk j)
  have hFac : 0 ≤ cut.weight k * (constantScale c * Real.sqrt P) :=
    mul_nonneg (weight_bounds cut k).1
      (mul_nonneg (constantScale_pos c).le (Real.sqrt_nonneg _))
  rw [scaledSymbol, norm_mul, Complex.norm_real, legScale_eq, Real.norm_of_nonneg hFac]
  calc
    _ ≤ cut.weight k * (constantScale c * Real.sqrt P) * (C * R / P) :=
      mul_le_mul_of_nonneg_left (hT k hk a) hFac
    _ = (constantScale c * C) * (cut.weight k * (Real.sqrt P * (R / P))) := by ring
    _ = _ := by
      rw [sqrt_mul_radius_div R P hP, ← mul_div_assoc]
      rfl

private theorem average_ratio (cut : ShearCut) {K : Shell 3 → Spins 3 → ℂ} {C : ℝ}
    (hK : ∀ k a, ‖K k a‖ ≤ C * resetCutRatio cut k) (k : Shell 3) (a : Spins 3) :
    ‖WhiteSymbol.average K k a‖ ≤ C * resetCutRatio cut k := by
  have h : ‖∑ σ : Equiv.Perm (Fin 3), rotate K σ k a‖ ≤ 6 * (C * resetCutRatio cut k) := by
    calc
      _ ≤ ∑ σ : Equiv.Perm (Fin 3), ‖rotate K σ k a‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Equiv.Perm (Fin 3), C * resetCutRatio cut k := by
        apply Finset.sum_le_sum
        intro σ _
        simpa only [rotate, resetCutRatio_permute] using hK (k ∘ σ) (a ∘ σ)
      _ = _ := by norm_num [Fintype.card_perm]
  simp only [WhiteSymbol.average, norm_mul]
  rw [show ‖(1 / 6 : ℂ)‖ = 1 / 6 by norm_num [norm_div]]
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring)

set_option maxHeartbeats 600000 in
/-- The installed trilinear has a measurable presentation bounded by the
sharp cut ratio with a constant depending only on the fixed field constants. -/
theorem resetPhysicalSymbol_exists (c : Constants) :
    ∃ C > (0 : ℝ), ∀ A : Shear c, ∃ K : Shell 3 → Spins 3 → ℂ,
      (∀ a, Measurable (fun k => K k a)) ∧
      (∀ k a (σ : Equiv.Perm (Fin 3)), K (k ∘ σ) (a ∘ σ) = K k a) ∧
      (∀ k a, ‖K k a‖ ≤ C * resetCutRatio A.cut k) ∧
      ∀ u v w, A.A u v w = (∑ a : Spins 3, ∫ p,
        spinTriple (a 0) (a 1) (a 2) (fun k => K k a)
          (frameRep u) (frameRep v) (frameRep w) p).re := by
  obtain ⟨T, C, hC, hMeas, hT⟩ := cubic_symbol c
  obtain ⟨D, hD, hd⟩ := dyadic_bound
  let B := constantScale c * C
  refine ⟨B, mul_pos (constantScale_pos c) hC, fun A => ?_⟩
  let G := scaledSymbol c A.cut T
  let K := WhiteSymbol.average G
  have hG (a : Spins 3) : Measurable (fun k => G k a) := measurable_scaledSymbol c A.cut hMeas a
  have hR (k : Shell 3) (a : Spins 3) : ‖G k a‖ ≤ B * resetCutRatio A.cut k :=
    scaledSymbol_ratio c A.cut (fun k hk => (hT k hk).2) k a
  let M (k : Space3) := (B * D) * shellMajorant A.cut.first k
  have hGM (k : Shell 3) (a : Spins 3) (i : Fin 3) :
      ‖G k a‖ ≤ M (k i) :=
    (hR k a).trans ((mul_le_mul_of_nonneg_left (hd A.cut k i)
      (mul_nonneg (constantScale_pos c).le hC.le)).trans_eq (mul_assoc _ _ _).symm)
  have hM : MemLp M 2 volume := (shellMajorant_mem A.cut.first).const_mul (B * D)
  obtain ⟨U, hU, hU₁, hU₂, _⟩ :=
    spin_form (measurable_average hG) (average_invariant G) hM (average_bound hGM)
  refine ⟨K, measurable_average hG, average_invariant G, average_ratio A.cut hR, ?_⟩
  have he (u : realFrameSpace) : A.A u u u = U u u u := by
    let f := frameRep u
    have hf := (frameRep_real u).1
    have hI (a : Spins 3) :
        Integrable (spinTriple (a 0) (a 1) (a 2) (fun k => G k a) f f f) :=
      spinTriple_integrable (a 0) (a 1) (a 2) (hG a) hM (fun k => hGM k a 1) hf hf hf
    have hRot (σ : Equiv.Perm (Fin 3)) (a : Spins 3) :
        Integrable (spinTriple (a 0) (a 1) (a 2) (fun k => rotate G σ k a) f f f) :=
      spinTriple_integrable (a 0) (a 1) (a 2) (measurable_rotate hG σ a) hM
        (fun k => rotate_bound hGM σ k a 1) hf hf hf
    have hden : cutDensity c A.cut (white c.hbar f) = fun p => ∑ a : Spins 3,
        spinTriple (a 0) (a 1) (a 2) (fun k => G k a) f f f p :=
      funext (cutDensity_scaledSymbol c A.cut (fun k hk => (hT k hk).1) f)
    calc
      A.A u u u = (∫ p, cutDensity c A.cut (white c.hbar f) p).re := (A.diagonal u).symm
      _ = (∑ a : Spins 3, ∫ p,
          spinTriple (a 0) (a 1) (a 2) (fun k => G k a) f f f p).re :=
        congrArg Complex.re (hden ▸ integral_finsetSum _ (fun a _ => hI a))
      _ = (∑ a : Spins 3, ∫ p,
          spinTriple (a 0) (a 1) (a 2) (fun k => K k a) f f f p).re :=
        congrArg Complex.re (integral_diagonal_average G f hI hRot).symm
      _ = U u u u := (hU u u u).symm
  have heq := trilinear_eq_of_diagonal A.A U he A.swap₁ A.swap₂ hU₁ hU₂
  intro u v w
  rw [heq]
  exact hU u v w

/-- The actual spin symbol inherits the weighted outgoing-leg integral bound.
It holds at every nonzero incoming momentum and every spin triple. -/
theorem resetPhysicalSymbol_outgoingWeighted (cut : ShearCut) {C L : ℝ}
    (hL : 0 ≤ L) {K : Shell 3 → Spins 3 → ℂ} {a : Spins 3}
    (hm : Measurable fun k => K k a)
    (hK : ∀ k, ‖K k a‖ ≤ C * resetCutRatio cut k)
    {w : Space3} (hw : w ≠ 0) (m : ℕ) :
    let r := ‖w‖
    let ell := Real.sqrt (Real.log (2 + 2 / r))
    let V := ((volume : Measure Space3) (Metric.closedBall 0 1)).toReal
    let g (q : Space3) := ‖K (planeTriple (w,q)) a‖ ^ 2 *
      (1 + L * ‖q‖ + L * ‖-w-q‖) ^ (2*m)
    Integrable g ∧
      (∫ q, g q) ≤ C ^ 2 * (576 * V * r ^ 2 * ell ^ 6 * (1 + 4 * L * r * ell) ^ (2*m)) := by
  dsimp only
  let W (q : Space3) := (1 + L * ‖q‖ + L * ‖-w-q‖) ^ (2*m)
  let f (q : Space3) := resetCutRatio cut (planeTriple (w,q)) ^ 2 * W q
  let g (q : Space3) := ‖K (planeTriple (w,q)) a‖ ^ 2 * W q
  obtain ⟨hf, hmass⟩ := resetShell_outgoingWeighted cut hw hL m
  change Integrable f at hf
  change Integrable g ∧ _ ≤ _
  have hbound (q : Space3) : g q ≤ C ^ 2 * f q := by
    calc
      _ ≤ (C * resetCutRatio cut (planeTriple (w,q))) ^ 2 * W q :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hK _) 2) (by dsimp [W]; positivity)
      _ = _ := by dsimp [f]; ring
  have hg : Measurable g := ((hm.comp (firstLeg_plane_measurable w)).norm.pow_const 2).mul (by
    dsimp [W]
    fun_prop)
  have hdom : Integrable (fun q => C ^ 2 * f q) := hf.const_mul _
  have hgi := hdom.mono' hg.aestronglyMeasurable (ae_of_all _ fun q => by
    rw [Real.norm_of_nonneg (show 0 ≤ g q by dsimp [g, W]; positivity)]
    exact hbound q)
  refine ⟨hgi, (integral_mono hgi hdom hbound).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hmass (sq_nonneg C)

end QG.Scalar.Laboratory
