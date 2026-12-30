import QG.Canonical.AppliedStress
import QG.Witness.Squares
import QG.Recognition.Fourier

/-! Presentation invariance of the proper stress square read. -/

noncomputable section

open Filter InnerProductSpace MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Lab Recognition Canonical.AppliedStress

variable {c : Constants} {x : Realized c} {R : Smoothing} {C d : ℝ}
  {I : Set ℝ} {g : Metric4} {p : Four}
  {T : Table x R C d I g} {L : Clock R I d g p} {ρ : Width d}

private theorem proper_wait_inverse (t : ℝ) (v : x.H.E) :
    (x.wait t).symm v = x.wait (-t) v := by
  apply (x.wait t).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  change v = x.D.S.act (.wait t) (x.D.S.act (.wait (-t)) v)
  rw [x.D.S.wait_add, add_neg_cancel]
  have hzero : x.wait 0 v = v := by
    rw [Realized.wait, x.D.wait, forwardWave, neg_zero, zero_div, waveZero, boundedOne]
  exact hzero.symm

/-- Symmetry survives averaging, because the two signed waits in each
integrand are inverse unitary maps. -/
theorem properAverage_symmetric (A : Average T L ρ) (i j : Index)
    (u v : transported x p.1 L.kernel L.date) :
    ⟪u.val, A.map i j v⟫_ℂ = ⟪A.map i j u, v.val⟫_ℂ := by
  have hleft : ⟪u.val, A.map i j v⟫_ℂ = ∫ s, ⟪u.val, properIntegrand T L ρ i j v s⟫_ℂ := by
    rw [A.value, integral_inner (A.integrable i j v)]
  have hright : ⟪A.map i j u, v.val⟫_ℂ = ∫ s, ⟪properIntegrand T L ρ i j u s, v.val⟫_ℂ := by
    rw [← inner_conj_symm (A.map i j u) v.val, A.value, ← integral_inner (A.integrable i j u), ← integral_conj]
    exact integral_congr_ae (Eventually.of_forall fun s => inner_conj_symm _ _)
  rw [hleft, hright]
  apply integral_congr_ae (Eventually.of_forall fun s => ?_)
  by_cases hs : s ∈ tsupport L.kernel
  · simp only [properIntegrand, dite_eq_left hs, appliedAt, inner_smul_right_eq_smul, inner_smul_left_eq_smul]
    apply congrArg ((L.kernel s : ℝ) • ·)
    have inverse (z : x.H.E) : x.wait (p.1 - L.date s) z = (x.wait (L.date s - p.1)).symm z := by
      rw [proper_wait_inverse, neg_sub]
    simp only [inverse]
    let U := x.wait (L.date s - p.1)
    calc
      ⟪u.val, U.symm ((T ⟨L.date s, L.inside s hs⟩ p.2 ρ).row p.2 i j (onColumn L v s hs))⟫_ℂ =
          ⟪(onColumn L u s hs).val, (T ⟨L.date s, L.inside s hs⟩ p.2 ρ).row p.2 i j (onColumn L v s hs)⟫_ℂ := by
        rw [← U.inner_map_map, U.apply_symm_apply]
        rfl
      _ = ⟪(T ⟨L.date s, L.inside s hs⟩ p.2 ρ).row p.2 i j (onColumn L u s hs),
          (onColumn L v s hs).val⟫_ℂ := (T _ _ _).symmetric _ _ _ _ _
      _ = _ := by
        change _ = ⟪U.symm ((T ⟨L.date s, L.inside s hs⟩ p.2 ρ).row p.2 i j
          (onColumn L u s hs)), v.val⟫_ℂ
        rw [← U.inner_map_map (U.symm _) v.val, U.apply_symm_apply]
        rfl
  · simp [properIntegrand, hs]

private theorem continuous_squareTests {H : Hilbert} {v : ℕ → H.E}
    (hv : Summable (fun n => ‖v n‖ ^ 2)) :
    Continuous (fun y : H.E => ∑' n, ‖⟪y, v n⟫_ℂ‖ ^ 2) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  apply tendsto_tsum_of_dominated_convergence (hv.mul_left ((‖y‖ + 1)^2))
  · intro n
    exact ((continuous_id.inner continuous_const).norm.pow 2).continuousAt
  · filter_upwards [((continuous_norm : Continuous fun z : H.E => ‖z‖).continuousAt (x := y)).eventually_lt_const
      (show ‖y‖ < ‖y‖ + 1 by linarith)] with z hz n
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _) _ _
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hz.le (norm_nonneg _))

/-- The total proper-row mass is a reading of the density when the
common transported domain is dense. Both square presentations use the
same physical operator and their own reached fifth-power columns. -/
theorem properMeanSquare_eq_of_read {σ τ : State x.H}
    (A : Average T L ρ) (D : ReachedColumns L σ) (E : ReachedColumns L τ)
    {M : ℝ} (hM : 0 ≤ M) (hG : GraphBound T ρ M) (i j : Index)
    (B : SquareRows T L D ρ i j) (B' : SquareRows T L E ρ i j)
    (hDense : Dense (transported x p.1 L.kernel L.date : Set x.H.E))
    (hEq : ∀ P, σ.read P = τ.read P) :
    meanSquare A D i j = meanSquare A E i j := by
  let f (n : ℕ) := A.map i j (D.col n)
  let h (n : ℕ) := A.map i j (E.col n)
  have hSquare {σ' : State x.H} {D' : ReachedColumns L σ'}
      (Z : SquareRows T L D' ρ i j) : Summable (fun n => ‖A.map i j (D'.col n)‖ ^ 2) := by
    simpa only [Z.integralValue hM hG A, ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (∫ s, Z.row s)).summable (by norm_num)
  have hf : Summable (fun n => ‖f n‖ ^ 2) := hSquare B
  have hh : Summable (fun n => ‖h n‖ ^ 2) := hSquare B'
  have hTests (y : x.H.E) : (∑' n, ‖⟪y, f n⟫_ℂ‖ ^ 2) = (∑' n, ‖⟪y, h n⟫_ℂ‖ ^ 2) := by
    have hclosed : IsClosed {y : x.H.E | (∑' n, ‖⟪y, f n⟫_ℂ‖ ^ 2) =
        (∑' n, ‖⟪y, h n⟫_ℂ‖ ^ 2)} :=
      isClosed_eq (continuous_squareTests hf) (continuous_squareTests hh)
    apply (hclosed.closure_subset_iff.mpr ?_) (hDense y)
    intro w hw
    let u : transported x p.1 L.kernel L.date := ⟨w, hw⟩
    have he := congrArg Complex.re (hEq (rankOne ℂ (A.map i j u) (A.map i j u)))
    simp only [Density.read, Witness.diagonalSquares, ← Complex.ofReal_tsum, Complex.ofReal_re] at he
    change (∑' n, ‖⟪u.val, f n⟫_ℂ‖ ^ 2) = (∑' n, ‖⟪u.val, h n⟫_ℂ‖ ^ 2)
    simpa only [f, h, properAverage_symmetric A i j u, D.same, E.same] using he
  have total : (∑' n, ‖h n‖ ^ 2) = (∑' n, ‖f n‖ ^ 2) := by
    have hs := Witness.squareMass hf (w := h) (fun u => ?_)
    · exact hs.tsum_eq
    · simp only [Witness.diagonalSquares, ← Complex.ofReal_tsum, hTests u]
      exact Complex.hasSum_ofReal.mpr (Witness.rowSquares hh u).hasSum
  unfold meanSquare
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hf,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hh, total]

end QG.Scalar.Laboratory
