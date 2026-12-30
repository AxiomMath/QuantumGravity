import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesEven
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Pointwise product cosine reconstruction on the whole closed cube. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Fields

open private wickShellCosine wickShellCosine_deriv from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesCosine

private def wickShellHeadCoeff {d : ℕ} (f : (Fin (d+1) → ℝ) → ℂ)
    (k : ℕ) (y : Fin d → ℝ) : ℂ :=
  (if k = 0 then 1 else 2) * relativeEntry_wickShellCosineCoeff (fun z => f (Fin.cons z y)) k

/-- Iterated cosine integrals on the unit cube, with the factor two for each
positive frequency. The sum uses the unscaled cosine in each coordinate. -/
def relativeEntry_wickShellCubeCoeff :
    {d : ℕ} → ((Fin d → ℝ) → ℂ) → (Fin d → ℕ) → ℂ
  | 0, f, _ => f (fun j => Fin.elim0 j)
  | _+1, f, n => relativeEntry_wickShellCubeCoeff (wickShellHeadCoeff f (n 0)) (Fin.tail n)

private theorem wickShell_continuousCons {d : ℕ} :
    Continuous (fun p : (Fin d → ℝ) × ℝ => (Fin.cons p.2 p.1 : Fin (d+1) → ℝ)) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using (continuous_snd : Continuous (Prod.snd : (Fin d → ℝ) × ℝ → ℝ))
  · simpa [Function.comp_def] using (continuous_apply j).comp
      (continuous_fst : Continuous (Prod.fst : (Fin d → ℝ) × ℝ → (Fin d → ℝ)))

private theorem wickShell_headCoeffContinuous {d : ℕ} {f : (Fin (d+1) → ℝ) → ℂ}
    (hf : Continuous f) (k : ℕ) : Continuous (wickShellHeadCoeff f k) := by
  unfold wickShellHeadCoeff relativeEntry_wickShellCosineCoeff
  apply Continuous.const_mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (hf.comp wickShell_continuousCons).mul
    ((continuous_iff_continuousAt.mpr fun x => (wickShellCosine_deriv k x).continuousAt).comp
      continuous_snd)

private theorem wickShell_cosineProduct_norm_le {d : ℕ} (n : Fin d → ℕ) (x : Fin d → ℝ) :
    ‖∏ j, wickShellCosine (n j) (x j)‖ ≤ 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_succ, norm_mul]
    have h₀ : ‖wickShellCosine (n 0) (x 0)‖ ≤ 1 := by
      simpa only [wickShellCosine, Complex.norm_real, Real.norm_eq_abs] using Real.abs_cos_le_one _
    exact (mul_le_of_le_one_left (norm_nonneg _) h₀).trans
      (ih (Fin.tail n) (Fin.tail x))

/-- Absolute summability of the iterated coefficients suffices for pointwise
reconstruction, including all cube faces. The induction obtains summability
of each one-coordinate series from the full absolute coefficient sum. -/
theorem relativeEntry_wickShellCube_reconstruct {d : ℕ} (f : (Fin d → ℝ) → ℂ)
    (hf : Continuous f) (hc : Summable fun n => ‖relativeEntry_wickShellCubeCoeff f n‖)
    (x : Fin d → ℝ) (hx : ∀ j, x j ∈ Icc (0 : ℝ) 1) :
    HasSum (fun n : Fin d → ℕ => relativeEntry_wickShellCubeCoeff f n *
      ∏ j, wickShellCosine (n j) (x j)) (f x) := by
  induction d with
  | zero =>
    have : Unique (Fin 0 → ℕ) :=
      ⟨⟨fun n => Fin.elim0 n⟩, fun f => funext fun n => Fin.elim0 n⟩
    have hX : x = fun j => Fin.elim0 j := funext fun j => Fin.elim0 j
    simp [relativeEntry_wickShellCubeCoeff, hX]
  | succ d ih =>
    let e := Fin.consEquiv (fun _ : Fin (d+1) => ℕ)
    let y := Fin.tail x
    let a (k : ℕ) := wickShellHeadCoeff f k
    let b (k : ℕ) (n : Fin d → ℕ) := relativeEntry_wickShellCubeCoeff (a k) n
    have hb : Summable (fun p : ℕ × (Fin d → ℕ) => ‖b p.1 p.2‖) := by
      simpa [Function.comp_def, e, Fin.consEquiv, relativeEntry_wickShellCubeCoeff, b, a] using
        hc.comp_injective e.injective
    have hSlice (k : ℕ) :
        HasSum (fun n => b k n * ∏ j, wickShellCosine (n j) (y j)) (a k y) :=
      ih (a k) (wickShell_headCoeffContinuous hf k) (hb.prod_factor k) y (fun j => hx j.succ)
    have hSliceNorm (k : ℕ) : Summable
        (fun n => ‖b k n * ∏ j, wickShellCosine (n j) (y j)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hb.prod_factor k)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (wickShell_cosineProduct_norm_le n y)
    have ha : Summable fun k => ‖a k y‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hb.prod
      rw [← (hSlice k).tsum_eq]
      refine (norm_tsum_le_tsum_norm (hSliceNorm k)).trans ?_
      refine (hSliceNorm k).tsum_le_tsum (fun n => ?_) (hb.prod_factor k)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (wickShell_cosineProduct_norm_le n y)
    let g (z : ℝ) := f (Fin.cons z y)
    have hg : Continuous g :=
      (hf.comp wickShell_continuousCons).comp (continuous_const.prodMk continuous_id)
    have haRaw : Summable fun k => ‖relativeEntry_wickShellCosineCoeff g k‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) ha
      change _ ≤ ‖(if k = 0 then (1 : ℂ) else 2) * relativeEntry_wickShellCosineCoeff g k‖
      rw [norm_mul]
      split <;> simp [two_mul, le_add_of_nonneg_left (norm_nonneg _)]
    have hOuter : HasSum (fun k => a k y * wickShellCosine k (x 0)) (f x) := by
      simpa [a, wickShellHeadCoeff, g, y, Fin.cons_self_tail] using
        relativeEntry_wickShellCosine_reconstruct g hg haRaw (x 0) (hx 0)
    apply e.hasSum_iff.mp
    let term (p : ℕ × (Fin d → ℕ)) :=
      b p.1 p.2 * (wickShellCosine p.1 (x 0) * ∏ j, wickShellCosine (p.2 j) (y j))
    change HasSum (fun p => relativeEntry_wickShellCubeCoeff f (e p) *
      ∏ j, wickShellCosine (e p j) (x j)) (f x)
    have hEq (p : ℕ × (Fin d → ℕ)) :
        relativeEntry_wickShellCubeCoeff f (e p) *
          (∏ j, wickShellCosine (e p j) (x j)) = term p := by
      rw [Fin.prod_univ_succ]
      simp [term, e, Fin.consEquiv, relativeEntry_wickShellCubeCoeff, b, a, y, Fin.tail]
    simp_rw [hEq]
    have hTermNorm : Summable (fun p => ‖term p‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hb
      rw [← hEq p, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (wickShell_cosineProduct_norm_le (e p) x)
    have hTerm := hTermNorm.of_norm
    apply hTerm.hasSum_iff.mpr
    rw [hTerm.tsum_prod, ← hOuter.tsum_eq]
    apply tsum_congr
    intro k
    have h := (hSlice k).mul_right (wickShellCosine k (x 0))
    exact (h.congr_fun (fun n => by dsimp [term]; ring)).tsum_eq

end QG.Scalar.Fields
