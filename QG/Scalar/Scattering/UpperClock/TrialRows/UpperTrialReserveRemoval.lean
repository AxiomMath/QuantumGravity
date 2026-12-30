import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCount
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.CardEmbedding

/-! Energy bounds for the ordered triple removal before localization. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Boson

/-- The sum over distinct ordered removals is bounded by the full power
of the initial energy. This counts every spectator in the energy sum. -/
theorem trialOrderedRemoval_energy_pow {n d : ℕ} (e : Fin n → ℝ)
    (he : ∀ i, 0 ≤ e i) :
    (∑ α : Fin d ↪ Fin n, ∏ i, e (α i)) ≤ (∑ i, e i)^d := by
  classical
  rw [Fintype.sum_pow]
  let f : (Fin d → Fin n) → ℝ := fun α => ∏ i, e (α i)
  let j : (Fin d ↪ Fin n) ↪ (Fin d → Fin n) := ⟨fun α => α,
    fun _ _ h => Function.Embedding.ext (congrFun h)⟩
  calc
    _ = ∑ α ∈ Finset.univ.map j, f α := (Finset.sum_map _ _ _).symm
    _ ≤ ∑ α : Fin d → Fin n, f α :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun α _ _ =>
        Finset.prod_nonneg fun i _ => he (α i)
    _ = _ := rfl

/-- With a nonnegative reserve multiplier on the last removed leg,
the same initial energy pays the squared triple-removal cost. -/
theorem trialOrderedReserveRemoval_sq_bound {n : ℕ} (e ν : Fin n → ℝ) {C D : ℝ}
    (he : ∀ i, 0 ≤ e i) (hν : ∀ i, 0 ≤ ν i ∧ ν i ≤ C) (hC : 0 ≤ C)
    (hD : (∑ i, e i) ≤ D) :
    (∑ α : Fin 3 ↪ Fin n, (Real.sqrt (ν (α 2)) * ∏ i, Real.sqrt (e (α i)))^2) ≤ C*D^3 := by
  have hE : 0 ≤ ∑ i, e i := Finset.sum_nonneg fun i _ => he i
  calc
    _ ≤ ∑ α : Fin 3 ↪ Fin n, C * ∏ i, e (α i) := by
      apply Finset.sum_le_sum
      intro α _
      rw [mul_pow, ← Finset.prod_pow, Real.sq_sqrt (hν (α 2)).1]
      simp_rw [Real.sq_sqrt (he _)]
      exact mul_le_mul_of_nonneg_right (hν (α 2)).2 (Finset.prod_nonneg fun i _ => he (α i))
    _ = C * ∑ α : Fin 3 ↪ Fin n, ∏ i, e (α i) := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (∑ i, e i)^3 := mul_le_mul_of_nonneg_left (trialOrderedRemoval_energy_pow e he) hC
    _ ≤ C*D^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hE hD 3) hC

private def trialOrderedTripleWeight {n : ℕ} (e ν : Space3 → ℝ)
    (α : Fin 3 ↪ Fin n) (k : Shell n) : ℝ :=
  ν (k (α 2)) * ∏ i, e (k (α i))

/-- The full falling factorial on one triple of labelled legs is
exactly the sum over all distinct removals in a symmetric density. -/
theorem trialOrderedReserveRemoval_lintegral {n : ℕ} (e ν : Space3 → ℝ)
    (he : Measurable e) (hν : Measurable ν)
    {ρ : Shell n → ℝ≥0∞} (hρ : AEMeasurable ρ volume)
    (hSym : ∀ σ : Equiv.Perm (Fin n), ∀ᵐ k ∂volume, ρ (k ∘ σ) = ρ k)
    (a : Fin 3 ↪ Fin n) :
    (n.descFactorial 3 : ℝ≥0∞) *
        (∫⁻ k, ENNReal.ofReal (trialOrderedTripleWeight e ν a k) * ρ k) =
      ∫⁻ k, ∑ z : Fin 3 ↪ Fin n, ENNReal.ofReal (trialOrderedTripleWeight e ν z k) * ρ k := by
  classical
  let f (z : Fin 3 ↪ Fin n) (k : Shell n) :=
    ENNReal.ofReal (trialOrderedTripleWeight e ν z k) * ρ k
  have hm (z : Fin 3 ↪ Fin n) : AEMeasurable (f z) volume :=
    ((ENNReal.measurable_ofReal.comp ((hν.comp (measurable_pi_apply (z 2))).mul
      (Finset.measurable_prod _ fun i _ => he.comp (measurable_pi_apply (z i))))).aemeasurable).mul hρ
  change _ * (∫⁻ k, f a k) = ∫⁻ k, ∑ z, f z k
  rw [lintegral_finsetSum' _ fun z _ => hm z]
  have h (z : Fin 3 ↪ Fin n) : (∫⁻ k, f z k) = ∫⁻ k, f a k := by
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair a z a.injective z.injective
    let E := MeasurableEquiv.piCongrLeft (fun _ : Fin n => Space3) σ.symm
    have hEq (k : Shell n) : E k = k ∘ σ := by
      funext i
      simp [E, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    have hE : MeasurePreserving E (volume : Measure (Shell n)) volume := by
      change MeasurePreserving (⇑E : Shell n → Shell n) volume volume
      rw [funext hEq]
      exact shell_perm_preserving σ
    rw [← hE.lintegral_comp_emb E.measurableEmbedding (f a)]
    apply lintegral_congr_ae
    filter_upwards [hSym σ] with k hk
    simp [f, trialOrderedTripleWeight, hEq, hk, hσ]
  simp_rw [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_embedding_eq, Fintype.card_fin]

/-- Bound the divided triple removal on a capped physical sector. The
Cartesian density may vanish off the cap, as with a sharp energy cut. -/
theorem trialOrderedReserveRemoval_lintegral_le {n : ℕ} (e ν : Space3 → ℝ)
    (he : Measurable e) (hν : Measurable ν)
    (he₀ : ∀ k, 0 ≤ e k) {C D : ℝ} (hν₀ : ∀ k, 0 ≤ ν k ∧ ν k ≤ C) (hC : 0 ≤ C)
    {ρ : Shell n → ℝ≥0∞} (hρ : AEMeasurable ρ volume)
    (hSym : ∀ σ : Equiv.Perm (Fin n), ∀ᵐ k ∂volume, ρ (k ∘ σ) = ρ k)
    (hCap : ∀ᵐ k ∂volume, ρ k ≠ 0 → (∑ i, e (k i)) ≤ D)
    (a : Fin 3 ↪ Fin n) :
    (n.descFactorial 3 : ℝ≥0∞) *
        (∫⁻ k, ENNReal.ofReal (trialOrderedTripleWeight e ν a k) * ρ k) ≤
      ENNReal.ofReal (C*D^3) * ∫⁻ k, ρ k := by
  rw [trialOrderedReserveRemoval_lintegral e ν he hν hρ hSym,
    ← lintegral_const_mul'' _ hρ]
  apply lintegral_mono_ae
  filter_upwards [hCap] with k hk
  by_cases hZero : ρ k = 0
  · simp [hZero]
  simp only [trialOrderedTripleWeight]
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
    (fun z _ => mul_nonneg (hν₀ _).1 (Finset.prod_nonneg fun i _ => he₀ (k (z i))))]
  refine mul_le_mul_of_nonneg_right ?_ bot_le
  apply ENNReal.ofReal_le_ofReal
  have h := trialOrderedReserveRemoval_sq_bound (fun i => e (k i)) (fun i => ν (k i))
    (fun i => he₀ (k i)) (fun i => hν₀ (k i)) hC (hk hZero)
  simp_rw [mul_pow, ← Finset.prod_pow, Real.sq_sqrt (hν₀ _).1, Real.sq_sqrt (he₀ _)] at h
  exact h

end QG.Scalar.Scattering
