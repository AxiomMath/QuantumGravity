import QG.Scalar.Geometry.Spacetime.HarmonicDifferenceBounds
import QG.Scalar.Fields.Slices.ADMScalarWave

/-! The frozen harmonic metric and scalar differences in ADM wave variables. -/

noncomputable section
open QG.ScalarModel Matrix
open scoped Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open Fields Gauge

abbrev HarmonicFieldIndex := Option (Index × Index)

def harmonicDifferenceField (g k : Metric4) (φ ψ : Function4) : HarmonicFieldIndex → Function4
  | none => φ - ψ
  | some (i,j) => (fun z => g z i j) - (fun z => k z i j)

def harmonicDifferenceState (N : Function4) (V : Four → Axis → ℝ)
    (g k : Metric4) (φ ψ : Function4) (p : Four) (i : HarmonicFieldIndex) : ADMFirstOrderState :=
  admScalarWaveState N V (harmonicDifferenceField g k φ ψ i) p

def admJetFactor (N : ℝ) (V : Axis → ℝ) : ℝ := 1 + (|N| + ∑ j, |V j|)

theorem admJetFactor_ge_one (N : ℝ) (V : Axis → ℝ) : 1 ≤ admJetFactor N V := by
  unfold admJetFactor
  exact le_add_of_nonneg_right (by positivity)

theorem adm_wave_state_first_jet {N : Function4} {V : Four → Axis → ℝ}
    (u : Function4) {p : Four} (hN : N p ≠ 0) (i : Index) :
    |d4 u i p| ≤ admJetFactor (N p) (V p) * ‖admScalarWaveState N V u p‖ := by
  let U := admScalarWaveState N V u p
  have hU : |U.1| ≤ ‖U‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_fst_le U
  have hW (j : Axis) : |U.2.1 j| ≤ ‖U‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm U.2.1 j).trans ((norm_fst_le U.2).trans (norm_snd_le U))
  refine Fin.cases ?_ (fun j => ?_) i
  · have he : d4 u 0 p = N p * U.1 + ∑ j, V p j * U.2.1 j := by
      change _ = N p * ((d4 u 0 p - _) / N p) + _
      change _ = N p * ((d4 u 0 p - ∑ j, V p j * d4 u j.succ p) / N p) +
        ∑ j, V p j * d4 u j.succ p
      rw [mul_div_cancel₀ _ hN, sub_add_cancel]
    change |d4 u 0 p| ≤ admJetFactor (N p) (V p) * ‖U‖
    rw [he]
    calc
      _ ≤ |N p * U.1| + |∑ j, V p j * U.2.1 j| := abs_add_le _ _
      _ ≤ |N p| * ‖U‖ + ∑ j, |V p j| * ‖U‖ := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hU (abs_nonneg _))
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hW j) (abs_nonneg _)))
      _ ≤ _ := by
        rw [← Finset.sum_mul, ← add_mul]
        exact mul_le_mul_of_nonneg_right (by unfold admJetFactor; linarith) (norm_nonneg _)
  · exact (hW j).trans (le_mul_of_one_le_left (norm_nonneg _) (admJetFactor_ge_one ..))

private theorem tensor_norm_le_of_entries (A : Tensor) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i j, |A i j| ≤ B) : ‖A‖ ≤ 4 * B := by
  have hs : (∑ i : Index, ∑ j : Index, ‖A i j‖ ^ (2 : ℝ)) ≤ (4 * B) ^ 2 := by
    simp only [Real.rpow_two, Real.norm_eq_abs]
    calc
      _ ≤ ∑ i : Index, ∑ j : Index, B ^ 2 := by
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          pow_le_pow_left₀ (abs_nonneg _) (h i j) _
      _ = _ := by norm_num [Finset.sum_const]; ring
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  exact (Real.sqrt_le_sqrt hs).trans_eq (Real.sqrt_sq (by positivity))

theorem harmonicDifferenceState_controls {N : Function4} {V : Four → Axis → ℝ}
    {g k : Metric4} {φ ψ : Function4} {p : Four} (hN : N p ≠ 0)
    (hg : ∀ i j, DifferentiableAt ℝ (fun q => g q i j) p)
    (hk : ∀ i j, DifferentiableAt ℝ (fun q => k q i j) p)
    (hφ : DifferentiableAt ℝ φ p) (hψ : DifferentiableAt ℝ ψ p) :
    metricScalarDifference g k φ ψ p ≤
      (4 + 5 * admJetFactor (N p) (V p)) * ‖harmonicDifferenceState N V g k φ ψ p‖ := by
  let U := harmonicDifferenceState N V g k φ ψ p
  let D := admJetFactor (N p) (V p)
  have hD : 0 ≤ D := (show (0:ℝ) ≤ 1 by norm_num).trans (admJetFactor_ge_one ..)
  have hv (i : HarmonicFieldIndex) : |harmonicDifferenceField g k φ ψ i p| ≤ ‖U‖ := by
    change ‖(U i).2.2‖ ≤ ‖U‖
    exact ((norm_snd_le (U i).2).trans (norm_snd_le (U i))).trans (norm_le_pi_norm U i)
  have hd (i : HarmonicFieldIndex) (j : Index) :
      |d4 (harmonicDifferenceField g k φ ψ i) j p| ≤ D * ‖U‖ :=
    (adm_wave_state_first_jet _ hN j).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm U i) hD)
  have he (i j : Index) : |(g p - k p) i j| ≤ ‖U‖ := hv (some (i,j))
  have hm (a : Index) (i j : Index) :
      |(matrixD g a p - matrixD k a p) i j| ≤ D * ‖U‖ := by
    simpa only [harmonicDifferenceField, d4, fderiv_sub (hg i j) (hk i j), _root_.sub_apply,
      Matrix.sub_apply, matrixD_apply] using hd (some (i,j)) a
  have hp (a : Index) : |d4 φ a p - d4 ψ a p| ≤ D * ‖U‖ := by
    simpa only [harmonicDifferenceField, d4, fderiv_sub hφ hψ, _root_.sub_apply] using hd none a
  have hG := tensor_norm_le_of_entries (g p - k p) (norm_nonneg U) he
  have hDG : ‖fun a => matrixD g a p - matrixD k a p‖ ≤ 4 * (D * ‖U‖) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a =>
      tensor_norm_le_of_entries _ (by positivity) (hm a)
  have hP : ‖fun a => d4 φ a p - d4 ψ a p‖ ≤ D * ‖U‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => by
      rw [Real.norm_eq_abs]
      exact hp a
  calc
    _ ≤ 4 * ‖U‖ + 4 * (D * ‖U‖) + D * ‖U‖ := add_le_add (add_le_add hG hDG) hP
    _ = _ := by dsimp only [D,U]; ring

end QG.Scalar.Geometry
