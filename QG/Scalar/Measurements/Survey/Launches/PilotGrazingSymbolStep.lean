import QG.ScalarModel.Observables

/-! Directional differentiation preserves the weighted grazing symbol estimates. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel
open scoped ContDiff InnerProductSpace

set_option autoImplicit false

private abbrev Phase := Space3 × Space3

private def symbolMultiplier (v : Space3) : Phase →L[ℝ] ℂ :=
  Complex.I • (Complex.ofRealCLM.comp ((innerSL ℝ v).comp
    (ContinuousLinearMap.snd ℝ Space3 Space3)))

private theorem symbolMultiplier_jets (v : Space3) (hv : ‖v‖ ≤ 1) (n : ℕ) (p : Phase) :
    ‖iteratedFDeriv ℝ n (symbolMultiplier v) p‖ ≤ 1 + ‖p.2‖ := by
  let L := symbolMultiplier v
  have hValue (q : Phase) : ‖L q‖ ≤ ‖q.2‖ := by
    change ‖Complex.I * (⟪v, q.2⟫_ℝ : ℂ)‖ ≤ ‖q.2‖
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    exact (norm_inner_le_norm (𝕜 := ℝ) v q.2).trans
      (mul_le_of_le_one_left (norm_nonneg _) hv)
  have hLinear : ‖L‖ ≤ 1 :=
    L.opNorm_le_bound zero_le_one fun q => by
      simpa only [one_mul] using (hValue q).trans (norm_snd_le q)
  cases n with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (hValue p).trans (le_add_of_nonneg_left zero_le_one)
  | succ n =>
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_one, (symbolMultiplier v).fderiv]
      exact hLinear.trans (le_add_of_nonneg_right (norm_nonneg _))
    | succ n =>
      rw [← norm_iteratedFDeriv_fderiv]
      have hDeriv : fderiv ℝ (symbolMultiplier v) = fun _ => L :=
        funext fun _ => L.fderiv
      rw [hDeriv, iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      positivity

/-- The symbol of a directional derivative satisfies the same position weight,
with new derivative bounds independent of the direction in the unit ball. -/
theorem pilotGrazingSymbolStep (d : ℕ) (m : ℕ → ℕ) (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n) :
    ∃ (m' : ℕ → ℕ) (T' : ℕ → ℝ), (∀ n, 0 ≤ T' n) ∧
    ∀ (R : Space3 × Space3 → ℂ), ContDiff ℝ ∞ R →
    (∀ n p, ‖iteratedFDeriv ℝ n R p‖ ≤
      (1+‖p.1‖)^d * T n * (1+‖p.2‖)^(m n)) →
    ∀ v : Space3, ‖v‖ ≤ 1 →
    let D := fun p : Space3 × Space3 =>
      fderiv ℝ R p (v,0) + Complex.I * (⟪v,p.2⟫_ℝ:ℂ) * R p
    ContDiff ℝ ∞ D ∧ ∀ n p, ‖iteratedFDeriv ℝ n D p‖ ≤
      (1+‖p.1‖)^d * T' n * (1+‖p.2‖)^(m' n) := by
  let M (n : ℕ) := max (m (n + 1)) ((Finset.range (n + 1)).sup fun i => m (n - i) + 1)
  let S (n : ℕ) := T (n + 1) + ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * T (n - i)
  refine ⟨M, S, fun n => add_nonneg (hT _) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (Nat.cast_nonneg _) (hT _)), ?_⟩
  intro R hR hRBound v hv D
  let A (p : Phase) := fderiv ℝ R p (v, 0)
  let B (p : Phase) := symbolMultiplier v p * R p
  have hF : ContDiff ℝ ∞ (fderiv ℝ R) := hR.fderiv_right (m := ∞) (by simp)
  have hA : ContDiff ℝ ∞ A := hF.clm_apply contDiff_const
  have hL : ContDiff ℝ ∞ (symbolMultiplier v) := (symbolMultiplier v).contDiff
  have hB : ContDiff ℝ ∞ B := hL.mul hR
  change ContDiff ℝ ∞ (A + B) ∧ _
  refine ⟨hA.add hB, fun n p => ?_⟩
  change ‖iteratedFDeriv ℝ n (A + B) p‖ ≤ _
  let a := (1 + ‖p.1‖)^d
  let b := 1 + ‖p.2‖
  have ha : 0 ≤ a := by positivity
  have hb : 1 ≤ b := le_add_of_nonneg_right (norm_nonneg _)
  have hv' : ‖(v, (0 : Space3))‖ ≤ 1 := by simpa using hv
  have hAJet : ‖iteratedFDeriv ℝ n A p‖ ≤ a * T (n + 1) * b^(M n) := by
    have h := norm_iteratedFDeriv_clm_apply_const (c := (v, (0 : Space3))) (n := n) (x := p)
      hF.contDiffAt (by simp)
    rw [norm_iteratedFDeriv_fderiv] at h
    refine h.trans ((mul_le_of_le_one_left (norm_nonneg _) hv').trans ((hRBound (n + 1) p).trans ?_))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (le_max_left _ _)) (mul_nonneg ha (hT _))
  have hBJet : ‖iteratedFDeriv ℝ n B p‖ ≤
      a * (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * T (n - i)) * b^(M n) := by
    refine (norm_iteratedFDeriv_mul_le hL hR p (by simp)).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hm : m (n - i) + 1 ≤ M n :=
      (Finset.le_sup (f := fun j => m (n - j) + 1) hi).trans (le_max_right _ _)
    calc
      _ ≤ (n.choose i : ℝ) * b * (a * T (n - i) * b^(m (n - i))) := by
        gcongr
        · exact symbolMultiplier_jets v hv i p
        · exact hRBound (n - i) p
      _ = a * ((n.choose i : ℝ) * T (n - i)) * b^(m (n - i) + 1) := by
        rw [pow_succ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb hm)
        (mul_nonneg ha (mul_nonneg (Nat.cast_nonneg _) (hT _)))
  rw [iteratedFDeriv_add_apply (hA.of_le (by simp)).contDiffAt (hB.of_le (by simp)).contDiffAt]
  refine (norm_add_le _ _).trans ((add_le_add hAJet hBJet).trans_eq ?_)
  simp only [S, mul_add, add_mul, a, b]

end QG.Scalar.Measurements.Stations
