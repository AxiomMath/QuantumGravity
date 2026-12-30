import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupation
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpectatorSchur
import QG.Scalar.Scattering.Collision.Occupation.PairEnergyWave
import QG.Scalar.Scattering.Collision.Generators.OrdinaryEnergy

/-! Averaging weighted active-leg removals on a single physical occupation. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private def spectatorActiveEmbedding (a : ℕ) : (n : ℕ) → Fin (2+a) ↪ Fin (2+(a+n))
  | 0 => Function.Embedding.refl _
  | n+1 => (spectatorActiveEmbedding a n).trans ⟨Fin.castSucc, Fin.castSucc_injective _⟩

private theorem spectatorActiveShell_eq_comp (a n : ℕ) (q : Shell (2+(a+n))) :
    spectatorActiveShell a n q = q ∘ spectatorActiveEmbedding a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change spectatorActiveShell a n (Fin.init q) = _
    rw [ih]
    rfl

private theorem measurable_comp_embedding {r m : ℕ} (e : Fin r ↪ Fin m) :
    Measurable (fun q : Shell m => q ∘ e) := by
  rw [measurable_pi_iff]
  exact fun i => measurable_pi_apply (e i)

/-- Each ordered choice of active slots has the same weighted integral
against a permutation-invariant density. -/
theorem lintegral_fixedTotal_active_weight_sum (a n : ℕ) {P : Four} (hP : P ∈ futureCone)
    {w : Shell (2+a) → ℝ≥0∞} (hw : Measurable w)
    {F : Shell (2+(a+n)) → ℝ≥0∞} (hF : Measurable F)
    (hsym : ∀ (σ : Equiv.Perm (Fin (2+(a+n)))) q, F (q ∘ σ) = F q) :
    (Fintype.card (Fin (2+a) ↪ Fin (2+(a+n))) : ℝ≥0∞) *
      (∫⁻ q, w (spectatorActiveShell a n q) * F q ∂occupationFibreMeasure (a+n) P) =
      ∫⁻ q, (∑ e : Fin (2+a) ↪ Fin (2+(a+n)), w (q ∘ e)) * F q ∂occupationFibreMeasure (a+n) P := by
  let E := Fin (2+a) ↪ Fin (2+(a+n))
  let ν := occupationFibreMeasure (a+n) P
  let e₀ := spectatorActiveEmbedding a n
  let g (e : E) (q : Shell (2+(a+n))) := w (q ∘ e) * F q
  have hg (e : E) : Measurable (g e) := (hw.comp (measurable_comp_embedding e)).mul hF
  have hi (e : E) : (∫⁻ q, g e q ∂ν) = ∫⁻ q, g e₀ q ∂ν := by
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair e₀ e e₀.injective e.injective
    rw [← lintegral_occupationFibreMeasure_comp_perm hP σ (hg e₀)]
    exact lintegral_congr fun q => by
      have he : (q ∘ σ) ∘ e₀ = q ∘ e := funext fun i => congrArg q (hσ i)
      simp only [g, hsym, he]
  simp only [spectatorActiveShell_eq_comp, Finset.sum_mul]
  change _ * (∫⁻ q, g e₀ q ∂ν) = ∫⁻ q, ∑ e : E, g e q ∂ν
  rw [lintegral_finsetSum _ (fun e _ => hg e)]
  simp only [hi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rfl

private theorem measurable_total_energy {n : ℕ} : Measurable (fun q : Shell n => (total q).1) := by
  unfold total nullVec
  fun_prop

private theorem total_energy_nonnegative {n : ℕ} (q : Shell n) : 0 ≤ (total q).1 := by
  simp only [total, Prod.fst_sum, nullVec]
  positivity

/-- The ordered removal average of the pair energy gives the exact
linear-count multiplier in the pair estimate. -/
theorem lintegral_fixedTotal_pair_energy (n : ℕ) {P : Four} (hP : P ∈ futureCone)
    {F : Shell (2+(0+n)) → ℝ≥0∞} (hF : Measurable F)
    (hsym : ∀ (σ : Equiv.Perm (Fin (2+(0+n)))) q, F (q ∘ σ) = F q) :
    (Fintype.card (Fin 2 ↪ Fin (2+(0+n))) : ℝ≥0∞) *
      (∫⁻ q, ENNReal.ofReal (total (spectatorActiveShell 0 n q)).1 * F q ∂occupationFibreMeasure (0+n) P) =
      ENNReal.ofReal (2 * ((n+1 : ℕ) : ℝ) * P.1) * ∫⁻ q, F q ∂occupationFibreMeasure (0+n) P := by
  rw [lintegral_fixedTotal_active_weight_sum 0 n hP measurable_total_energy.ennreal_ofReal hF hsym,
    ← lintegral_const_mul _ hF]
  apply lintegral_congr_ae
  filter_upwards [ae_occupationFibreMeasure_total (0+n) P] with q hq
  refine congrArg (fun z : ℝ≥0∞ => z * F q) ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun (e : Fin 2 ↪ Fin (2+(0+n))) _ =>
      total_energy_nonnegative (q ∘ e)),
    ← hq]
  congr 1
  have h := ordered_pair_energy_add_sum (fun i : Fin (2+(0+n)) => ‖q i‖)
  rw [show 2+(0+n)-1 = n+1 by omega] at h
  simpa only [total, Prod.fst_sum, nullVec, Fin.sum_univ_two, Prod.fst_add, Function.comp_apply] using h

/-- The all-active energy product has a count-independent bound after
averaging over ordered removals. This is the weight needed to compensate
every active leg of the higher ordinary arities. -/
theorem lintegral_fixedTotal_active_energy_product_le (a n : ℕ) {P : Four} (hP : P ∈ futureCone)
    {F : Shell (2+(a+n)) → ℝ≥0∞} (hF : Measurable F)
    (hsym : ∀ (σ : Equiv.Perm (Fin (2+(a+n)))) q, F (q ∘ σ) = F q) :
    (Fintype.card (Fin (2+a) ↪ Fin (2+(a+n))) : ℝ≥0∞) *
      (∫⁻ q, ENNReal.ofReal (activeEnergyProduct (spectatorActiveShell a n q)) * F q
        ∂occupationFibreMeasure (a+n) P) ≤
      ENNReal.ofReal (P.1 ^ (2+a)) * ∫⁻ q, F q ∂occupationFibreMeasure (a+n) P := by
  rw [lintegral_fixedTotal_active_weight_sum a n hP continuous_activeEnergyProduct.measurable.ennreal_ofReal hF hsym,
    ← lintegral_const_mul _ hF]
  apply lintegral_mono_ae
  filter_upwards [ae_occupationFibreMeasure_total (a+n) P] with q hq
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun (e : Fin (2+a) ↪ Fin (2+(a+n))) _ =>
    activeEnergyProduct_nonneg (q ∘ e)), ← hq]
  exact ENNReal.ofReal_le_ofReal (sum_activeEnergyProduct_embeddings_le q)

end QG.Scalar.Scattering
