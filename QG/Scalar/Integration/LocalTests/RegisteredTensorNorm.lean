import QG.Scalar.Integration.LocalTests.RegisteredTensorAxial
import QG.Scalar.Integration.LocalTests.RegisteredTensorDirection
import QG.Scalar.Integration.LocalTests.RegisteredTensorWitness

/-! The actual squared normalization is strictly positive across
the closed dyad. The relative two-body integral is the incoming
Euclidean spin norm, including both transverse tensor polarizations. -/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Integration.RegisteredTensor

open ScalarModel
open Fields.ScalarConversion (closedLowBand lowLower)

set_option autoImplicit false

theorem low_ne_zero {a : ℝ} (ha : 0 < a) {j : ℕ} {p : Space3} (hp : p ∈ closedLowBand a j) :
    p ≠ 0 := by
  have hl : 0 < lowLower a j := by unfold lowLower; positivity
  exact norm_pos_iff.mp (hl.trans_le hp.1)

theorem mass_pos {a : ℝ} (ha : 0 < a) {j : ℕ} {p : Space3} (hp : p ∈ closedLowBand a j) :
    0 < mass a j p := by
  obtain ⟨k, s, hk⟩ := raw_witness ha hp
  let H := fun l : Space3 => ∑ t, ‖raw a j (‖p‖ • axis 0) l (axialTensor 1 0) t‖ ^ 2
  have hc : Continuous H :=
    continuous_finsetSum _ fun t _ =>
      (((raw_smooth ha j _ t).continuous.comp (continuous_const.prodMk continuous_id)).norm.pow 2)
  have pos : 0 < H k :=
    lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hk) 2)
      (Finset.single_le_sum (f := fun t => ‖raw a j (‖p‖ • axis 0) k (axialTensor 1 0) t‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ s))
  exact half_pos (integral_pos_of_integrable_nonneg_nonzero hc
    (density_integrable ha j _ _) (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) pos.ne')

/-- Each normalization extends smoothly and positively across both endpoints. -/
theorem normalization_smoothAt {a : ℝ} (ha : 0 < a) {j : ℕ} {p : Space3}
    (hp : p ∈ closedLowBand a j) :
    ContDiffAt ℝ ∞ (fun q => Real.sqrt (mass a j q)) p ∧ 0 < Real.sqrt (mass a j p) :=
  ⟨(mass_smoothAt ha j (low_ne_zero ha hp)).sqrt (mass_pos ha hp).ne',
    Real.sqrt_pos.2 (mass_pos ha hp)⟩

theorem profile_integrable {a : ℝ} (ha : 0 < a) (j : ℕ) (p : Space3) (v : Fibre) :
    Integrable (fun k : Space3 => ∑ s, ‖profile a j p k v s‖ ^ 2) volume := by
  simp only [profile, norm_div, div_pow, ← Finset.sum_div]
  exact (density_integrable ha j p v).div_const _

/-- Lebesgue measure in the first momentum at fixed physical total. -/
theorem profile_isometry {a : ℝ} (ha : 0 < a) {j : ℕ} {p : Space3}
    (hp : p ∈ closedLowBand a j) {v : Fibre} (hv : Screen p v) (hs : v sc = 0) :
    (∫ k : Space3, ∑ s, ‖profile a j p k v s‖ ^ 2) = ∑ d, ‖v d‖ ^ 2 := by
  have h := mass_pos ha hp
  have pow : power a j p v = (∑ d, ‖v d‖ ^ 2) * mass a j p := by
    obtain ⟨x, y, h₁, h₂⟩ := exists_axial a j (low_ne_zero ha hp) hv hs
    rw [h₁, h₂, power_axial ha, mass]
    ring
  simp only [profile, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, Real.sq_sqrt h.le, ← Finset.sum_div, integral_div]
  exact (div_eq_iff h.ne').mpr pow

end QG.Scalar.Integration.RegisteredTensor
