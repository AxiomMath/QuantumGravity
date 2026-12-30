import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSum

/-! Norm summation of the count-inserted contacts and their ordered spectral averages. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition Oscillator

open private countRowCost from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountBlock
open private countMiddleTranslate from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact
open private wickShell_average_linear from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSum

/-- The operator-norm price for one upward contact on the original
`(1+m)` to `(2+m)` sector, with the normalized translation integral.
The middle occupation cap is independent of these outer sectors. -/
def relativeEntry_wickShellSeriesCost (m cap : ℕ) (Mf Mh : ℝ) : ℝ :=
  ((2 * Real.pi)^3)⁻¹ * (Real.sqrt ((cap : ℝ)+1) * countRowCost (m+1) Mf * countRowCost m Mh)

theorem relativeEntry_wickShellSeriesCost_nonneg (m cap : ℕ) (Mf Mh : ℝ) :
    0 ≤ relativeEntry_wickShellSeriesCost m cap Mf Mh := by
  unfold relativeEntry_wickShellSeriesCost countRowCost
  positivity

/-- A normalized count-inserted contact has the native Fock block bound
in terms of the two outer mode suprema and the cap. -/
theorem relativeEntry_wickShellSeries_cutBound {H : Hilbert} (S : Sectors H)
    {hbar : ℝ} (hh : hbar ≠ 0) (m cap : ℕ) {d : ℕ} (T : Columns H (Occupation d))
    (j : Fin d) (F : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1)
    {f h : Amp} (hf : Amplitude f) (hh' : Amplitude h)
    {Mf Mh : ℝ} (hMf : ∀ i, ∀ᵐ q ∂volume, ‖f q i‖ ≤ Mf)
    (hMh : ∀ i, ∀ᵐ q ∂volume, ‖h q i‖ ≤ Mh) :
    let L (b : Space3) := relativeEntry_countAnnihilation S (m+1) (relativeEntry_countProbe_memLp hf b)
    let R (b : Space3) := relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp hh' b)
    ∃ B : Op H, ‖B‖ ≤ relativeEntry_wickShellSeriesCost m cap Mf Mh ∧
      ∀ u v, ⟪u, B v⟫_ℂ = (∫ b, ⟪L b u, countMiddleTranslate S hbar
        (relativeEntry_countMiddle T cap j F) b (R b v)⟫_ℂ) / ((2 * Real.pi)^3 : ℝ) := by
  intro L R
  obtain ⟨B, hB, hContact⟩ :=
    relativeEntry_countPhysical_block S hh T cap j F hF (m+1) m hf hh' hMf hMh
  let z : ℂ := (((2 * Real.pi)^3 : ℝ) : ℂ)⁻¹
  refine ⟨z • B, ?_, ?_⟩
  · rw [norm_smul]
    have hz : ‖z‖ = ((2 * Real.pi)^3)⁻¹ := by
      dsimp only [z]
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hz]
    exact mul_le_mul_of_nonneg_left hB (by positivity)
  · intro u v
    rw [smul_apply, inner_smul_right, hContact, div_eq_inv_mul]
    simp_rw [ContinuousLinearMap.adjoint_inner_right]
    rfl

private def wickShellSeriesAverage {H : Hilbert} (A : Spectrum H) (w : ℝ)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) : Op H →L[ℂ] Op H :=
  let proof := wickShell_average_linear A w hψ
  proof.choose.mkContinuous (∫ t, ‖ψ t‖) fun B =>
    (congrArg norm (proof.choose_spec B)).le.trans (relativeEntry_countAverage_norm A w B hψ)

private theorem wickShellSeriesAverage_apply {H : Hilbert} (A : Spectrum H) (w : ℝ)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) (B : Op H) :
    wickShellSeriesAverage A w hψ B = relativeEntry_countAverage A w B hψ :=
  (wickShell_average_linear A w hψ).choose_spec B

/-- Coefficient summability with the two outer suprema gives operator
norm convergence for the count-inserted shell and its adjoint. Both
spectral averages commute with its sum, in their prescribed order. -/
theorem relativeEntry_wickShellSeries_ordered {H : Hilbert} {ι : Type*}
    (E Sq : Spectrum H) (wE wSq : ℝ) {ψ : ℝ → ℂ} (hψ : Integrable ψ)
    (B : ι → Op H) (c : ι → ℂ) (cost : ι → ℝ) (hB : ∀ i, ‖B i‖ ≤ cost i)
    (hc : Summable fun i => ‖c i‖ * cost i) :
    let row (i : ι) := c i • B i + (c i • B i).adjoint
    let average := fun T => relativeEntry_countOrderedAverages E Sq wE wSq T hψ
    HasSum row (∑' i, row i) ∧
      HasSum (fun i => average (row i)) (average (∑' i, row i)) := by
  intro row average
  have hPrice (i : ι) : ‖row i‖ ≤ 2 * (‖c i‖ * cost i) := by
    refine (norm_add_le _ _).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map, norm_smul, ← two_mul]
    gcongr
    exact hB i
  have hSum : Summable (fun i => ‖row i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hPrice (hc.mul_left 2)
  have hRow := hSum.of_norm.hasSum
  let A := (wickShellSeriesAverage Sq wSq hψ).comp (wickShellSeriesAverage E wE hψ)
  have hA (T : Op H) : A T = average T := by
    change wickShellSeriesAverage Sq wSq hψ (wickShellSeriesAverage E wE hψ T) = _
    rw [wickShellSeriesAverage_apply, wickShellSeriesAverage_apply]
    rfl
  refine ⟨hRow, ?_⟩
  rw [← hA]
  exact (hRow.mapL A).congr_fun (fun i => (hA (row i)).symm)

end QG.Scalar.Fields
