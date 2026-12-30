import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationWeightedPairing
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkEnergyRow

/-! Averaging over both hard legs of the marked transition on a common total. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

open private measurable_mixedFibreDensity mixedFibreDensity_perm from QG.Scalar.Scattering.Collision.Mixed.MixedFibrePairing

theorem measurable_hardEnergyProduct {m : ℕ} (i j : Fin m) :
    Measurable (fun p : Shell m => hardEnergyProduct p i j) := by
  unfold hardEnergyProduct
  fun_prop

theorem hardEnergyProduct_nonneg {m : ℕ} (p : Shell m) (i j : Fin m) :
    0 ≤ hardEnergyProduct p i j :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

private theorem fixedTotalHardPair_budget (a n : ℕ) {P : Four} (hP : P ∈ futureCone)
    (i j : Fin (2+a)) (u : FixedTotalOccupationSum P hP)
    (B : ℝ) (hB : ∀ q : Shell (2+(a+n)), total q = P →
      (∑ e : Fin (2+a) ↪ Fin (2+(a+n)), hardEnergyProduct (q ∘ e) i j) ≤ B) :
    let F := mixedFibreDensity (fixedTotalOccupationSumWave u (a+n))
    (Fintype.card (Fin (2+a) ↪ Fin (2+(a+n))) : ℝ≥0∞) *
      (∫⁻ q, ENNReal.ofReal (hardEnergyProduct (spectatorActiveShell a n q) i j) * F q
        ∂occupationFibreMeasure (a+n) P) ≤
      ENNReal.ofReal B * ENNReal.ofReal (‖u (a+n)‖ ^ 2) := by
  intro F
  have hFm : Measurable F := measurable_mixedFibreDensity
    (measurable_fixedTotalOccupationWave (u (a+n)))
  have hFs := mixedFibreDensity_perm (fixedTotalOccupationWave_perm (u (a+n)))
  have hnorm : (∫⁻ q, F q ∂occupationFibreMeasure (a+n) P) =
      ENNReal.ofReal (‖u (a+n)‖ ^ 2) := fixedTotalOccupationWave_norm (u (a+n))
  rw [lintegral_fixedTotal_active_weight_sum a n hP
    (measurable_hardEnergyProduct i j).ennreal_ofReal hFm hFs, ← hnorm, ← lintegral_const_mul _ hFm]
  apply lintegral_mono_ae
  filter_upwards [ae_occupationFibreMeasure_total (a+n) P] with q hq
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← ENNReal.ofReal_sum_of_nonneg
    (f := fun e : Fin (2+a) ↪ Fin (2+(a+n)) => hardEnergyProduct (q ∘ e) i j)
    (fun e _ => hardEnergyProduct_nonneg (q ∘ e) i j)]
  exact ENNReal.ofReal_le_ofReal (hB q hq)

theorem fixedTotalMarkedIncoming_budget (n : ℕ) {P : Four} (hP : P ∈ futureCone)
    (u : FixedTotalOccupationSum P hP) :
    let F := mixedFibreDensity (fixedTotalOccupationSumWave u (0+n))
    (Fintype.card (Fin 2 ↪ Fin (2+(0+n))) : ℝ≥0∞) *
      (∫⁻ q, ENNReal.ofReal (hardEnergyProduct (spectatorActiveShell 0 n q) 0 1) * F q
        ∂occupationFibreMeasure (0+n) P) ≤
      ENNReal.ofReal (P.1 ^ 2) * ENNReal.ofReal (‖u (0+n)‖ ^ 2) := by
  apply fixedTotalHardPair_budget 0 n hP 0 1 u (P.1 ^ 2)
  intro q hq
  have h := (removal_energy_array_sq_bounds q (D := P.1) (congrArg Prod.fst hq).le).1
  simp_rw [Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h
  exact h

theorem fixedTotalMarkedOutgoing_budget (n : ℕ) {P : Four} (hP : P ∈ futureCone)
    (v : FixedTotalOccupationSum P hP) (σ : Equiv.Perm (Fin 3)) :
    let F := mixedFibreDensity (fixedTotalOccupationSumWave v (1+n))
    (Fintype.card (Fin 3 ↪ Fin (2+(1+n))) : ℝ≥0∞) *
      (∫⁻ q, ENNReal.ofReal (hardEnergyProduct
        (spectatorActiveShell 1 n q) (σ 0) (σ 1)) * F q ∂occupationFibreMeasure (1+n) P) ≤
      ENNReal.ofReal (((n+1 : ℕ) : ℝ) * P.1 ^ 2) * ENNReal.ofReal (‖v (1+n)‖ ^ 2) := by
  apply fixedTotalHardPair_budget 1 n hP (σ 0) (σ 1) v (((n+1 : ℕ) : ℝ) * P.1 ^ 2)
  intro q hq
  have h := removal_triple_branch_sq_bound q (D := P.1) (congrArg Prod.fst hq).le σ Finset.univ
  simpa only [hardEnergyProduct, Function.comp_apply, show 2+(1+n)-2 = n+1 by omega] using h

end QG.Scalar.Scattering
