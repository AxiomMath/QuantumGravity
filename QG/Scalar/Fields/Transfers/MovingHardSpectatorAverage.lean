import QG.Scalar.Fields.Transfers.MovingHardSpectatorShift
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Bounded Fourier averages of separated transfers on labelled hard lists. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

variable {a l : ℕ} {X : Type*} [MeasurableSpace X]
variable {Q : X → Shell l}

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev HardSpectatorL2 (a l : ℕ) := Lp ℂ 2 (dm ((a+1)+l))

private theorem hardSpectatorAverage_integrable {ρ : Measure X} {w : X → ℂ} (hQ : Measurable Q)
    (hw : Integrable w ρ) (u : HardSpectatorL2 a l) :
    Integrable (fun q => w q • hardSpectatorTranslate a (Q q) u) ρ := by
  refine Integrable.mono' (hw.norm.mul_const ‖u‖) ?_ ?_
  · exact hw.aestronglyMeasurable.smul
      ((continuous_hardSpectatorTranslate a u).comp_aestronglyMeasurable hQ.aestronglyMeasurable)
  · exact Eventually.of_forall fun q => by rw [norm_smul, LinearIsometry.norm_map]

/-- Translation averaged against the complex density of a Fourier measure.
The reference measure can include atoms, as needed for the identity
part of a separated position factor. -/
def hardSpectatorAverage {ρ : Measure X} {w : X → ℂ} (hQ : Measurable Q) (hw : Integrable w ρ) :
    HardSpectatorL2 a l →L[ℂ] HardSpectatorL2 a l :=
  let T : HardSpectatorL2 a l →ₗ[ℂ] HardSpectatorL2 a l :=
    { toFun := fun u => ∫ q, w q • hardSpectatorTranslate a (Q q) u ∂ρ
      map_add' := fun u v => by
        simp only [map_add, smul_add]
        exact integral_add (hardSpectatorAverage_integrable hQ hw u) (hardSpectatorAverage_integrable hQ hw v)
      map_smul' := fun c u => by
        simp only [map_smul, RingHom.id_apply, smul_comm (w _) c]
        exact integral_smul c _ }
  T.mkContinuous (∫ q, ‖w q‖ ∂ρ) fun u => by
    change ‖∫ q, w q • hardSpectatorTranslate a (Q q) u ∂ρ‖ ≤ _
    calc
      _ ≤ ∫ q, ‖w q • hardSpectatorTranslate a (Q q) u‖ ∂ρ := norm_integral_le_integral_norm _
      _ = _ := by simp only [norm_smul, LinearIsometry.norm_map, integral_mul_const]

theorem hardSpectatorAverage_apply {ρ : Measure X} {w : X → ℂ} (hQ : Measurable Q)
    (hw : Integrable w ρ) (u : HardSpectatorL2 a l) :
    hardSpectatorAverage hQ hw u = ∫ q, w q • hardSpectatorTranslate a (Q q) u ∂ρ := rfl

/-- The total-variation majorant on the original carrier has no wave
number or energy factor. -/
theorem hardSpectatorAverage_norm {ρ : Measure X} {w : X → ℂ} (hQ : Measurable Q)
    (hw : Integrable w ρ) :
    ‖hardSpectatorAverage (a := a) hQ hw‖ ≤ ∫ q, ‖w q‖ ∂ρ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg (fun _ => norm_nonneg _))
  intro u
  rw [hardSpectatorAverage_apply]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_smul, LinearIsometry.norm_map, integral_mul_const]

private theorem hardSpectatorTranslate_restrict_zero
    {A B : Set (Modes ((a+1)+l))} (hB : MeasurableSet B) {q : Shell l}
    (hSep : ∀ p ∈ B, hardSpectatorShift a q p ∉ A)
    {u : HardSpectatorL2 a l} (hu : ∀ᵐ p ∂dm ((a+1)+l), p ∉ A → u p = 0) :
    LpToLpRestrictCLM _ ℂ ℂ _ 2 B (hardSpectatorTranslate a q u) = 0 := by
  apply Lp.ext
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ B (hardSpectatorTranslate a q u),
    ae_restrict_of_ae (hardSpectatorTranslate_ae a q u),
    ae_restrict_of_ae ((hardSpectatorShift_preserving a q).quasiMeasurePreserving.ae hu),
    ae_restrict_mem hB, Lp.coeFn_zero ℂ 2 ((dm ((a+1)+l)).restrict B)]
    with p h₁ h₂ h₃ h₄ h₅
  exact h₁.trans (h₂.trans ((h₃ (hSep p h₄)).trans h₅.symm))

/-- The supported Fourier densities propagate only along the exact
momentum transfers. This applies to arbitrary measurable restrictions
on the labelled carrier. -/
theorem hardSpectatorAverage_restrict_zero {ρ : Measure X} {w : X → ℂ} (hQ : Measurable Q)
    (hw : Integrable w ρ) {A B : Set (Modes ((a+1)+l))} (hB : MeasurableSet B)
    (hSep : ∀ᵐ q ∂ρ, w q ≠ 0 → ∀ p ∈ B, hardSpectatorShift a (Q q) p ∉ A)
    {u : HardSpectatorL2 a l} (hu : ∀ᵐ p ∂dm ((a+1)+l), p ∉ A → u p = 0) :
    LpToLpRestrictCLM _ ℂ ℂ _ 2 B (hardSpectatorAverage hQ hw u) = 0 := by
  let P := LpToLpRestrictCLM (Modes ((a+1)+l)) ℂ ℂ (dm ((a+1)+l)) 2 B
  change P (hardSpectatorAverage hQ hw u) = 0
  rw [hardSpectatorAverage_apply, ← P.integral_comp_comm (hardSpectatorAverage_integrable hQ hw u)]
  apply integral_eq_zero_of_ae
  filter_upwards [hSep] with q hq
  change _ = 0
  by_cases h : w q = 0
  · simp [h]
  rw [map_smul, hardSpectatorTranslate_restrict_zero hB (hq h) hu, smul_zero]

/-- If every retained spectator shift has length bounded by the same
edge, the full free energy moves by at most twice the edge times the
number of spectators, in physical units. -/
theorem hardSpectatorAverage_energy_restrict {ρ : Measure X} {w : X → ℂ} (hQ : Measurable Q)
    (hw : Integrable w ρ) (h : ℝ) {R : ℝ}
    (hR : ∀ᵐ q ∂ρ, w q ≠ 0 → ∀ j, ‖Q q j‖ ≤ R)
    {A B : Set ℝ} (hB : MeasurableSet B)
    (hSep : ∀ x ∈ B, ∀ y ∈ A, 2 * |h| * (l * R) < |x-y|)
    {u : HardSpectatorL2 a l}
    (hu : ∀ᵐ p ∂dm ((a+1)+l), (freeTotal h p.1).1 ∉ A → u p = 0) :
    LpToLpRestrictCLM _ ℂ ℂ _ 2 {p | (freeTotal h p.1).1 ∈ B}
      (hardSpectatorAverage hQ hw u) = 0 := by
  have hm : Measurable (fun p : Modes ((a+1)+l) => (freeTotal h p.1).1) :=
    by
      simp only [freeTotal_time]
      exact Finset.measurable_sum _ fun j _ =>
        (((measurable_pi_apply j).comp measurable_fst).norm.const_mul h)
  refine hardSpectatorAverage_restrict_zero hQ hw (hB.preimage hm) ?_ hu
  filter_upwards [hR] with q hq hqw p hp hShift
  have hh := hardSpectatorShift_energy h (Q q) p
  have hsum : ∑ j, ‖Q q j‖ ≤ l * R := by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin l))) (fun j _ => hq hqw j)
  have hh' := hh.trans (mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * |h| by positivity))
  rw [abs_sub_comm] at hh'
  exact (not_lt_of_ge hh') (hSep _ hp _ hShift)

end QG.Scalar.Fields
