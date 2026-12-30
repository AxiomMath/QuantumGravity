import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpectators
import QG.Boson.Removal.Modes

/-! The translated annihilation row on the original Fock sector measure. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

set_option maxHeartbeats 1000000 in
private theorem countContact_finite_spins {X I : Type*} [MeasurableSpace X] [MeasurableSpace I]
    [Fintype I] [MeasurableSingletonClass I] {μ : Measure X} [SigmaFinite μ]
    {f : I → Space3 → ℂ} {u : (X × Space3) × I → ℂ}
    (hf : ∀ i, MemLp (f i) 2 volume)
    (hu : MemLp u 2 ((μ.prod volume).prod Measure.count)) {M : ℝ}
    (hSup : ∀ i, ∀ᵐ k ∂volume, ‖f i k‖ ≤ M) :
    let a (p : X × Space3) := ∑ i,
      regularRemovedFourier (fun k => conj (f i k) * u ((p.1, k), i)) p.2
    MemLp a 2 (μ.prod volume) ∧
      (∫ p, ‖a p‖ ^ 2 ∂μ.prod volume) ≤ (Fintype.card I : ℝ) * ((2 * Real.pi) ^ 3 * M ^ 2) *
        (∫ p, ‖u p‖ ^ 2 ∂(μ.prod volume).prod Measure.count) := by
  let a (i : I) (p : X × Space3) :=
    regularRemovedFourier (fun k => conj (f i k) * u ((p.1, k), i)) p.2
  have huI := hu.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have huRow (i : I) : MemLp (fun p => u (p, i)) 2 (μ.prod volume) :=
    (memLp_two_iff_integrable_sq_norm
      (Measure.ae_count_iff.mp hu.aestronglyMeasurable.prodMk_right i)).mpr
      (Measure.ae_count_iff.mp huI.prod_left_ae i)
  have ha (i : I) := relativeEntry_countContact_spectators (hf i) (huRow i) (hSup i)
  have hs : MemLp (fun p => ∑ i, a i p) 2 (μ.prod volume) :=
    memLp_finsetSum _ fun i _ => (ha i).1
  refine ⟨hs, ?_⟩
  have haI (i : I) := (ha i).1.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have ho (p : X × Space3) : ‖∑ i, a i p‖ ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, ‖a i p‖ ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (f := fun i => ‖a i p‖) (s := Finset.univ)
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      (by simpa only [Finset.card_univ] using h)
  change (∫ p, ‖∑ i, a i p‖ ^ 2 ∂μ.prod volume) ≤ _
  calc
    _ ≤ ∫ p, (Fintype.card I : ℝ) * ∑ i, ‖a i p‖ ^ 2 ∂μ.prod volume :=
      integral_mono (hs.integrable_norm_pow (by decide))
        ((integrable_finsetSum _ fun i _ => haI i).const_mul _) ho
    _ ≤ (Fintype.card I : ℝ) * ∑ i, ((2 * Real.pi) ^ 3 * M ^ 2) *
        (∫ p, ‖u (p, i)‖ ^ 2 ∂μ.prod volume) := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => haI i)]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (ha i).2) (by positivity)
    _ = _ := by rw [← Finset.mul_sum, integral_prod_symm _ huI, integral_count]; ring

private theorem countContact_join_preserving (n : ℕ) :
    MeasurePreserving
      (fun p : (Modes n × Space3) × Spins 1 =>
        join ((fun _ => p.1.2), p.2) p.1.1)
      (((dm n).prod volume).prod Measure.count) (dm (1+n)) := by
  let e := MeasurableEquiv.funUnique (Fin 1) Space3
  have he : MeasurePreserving e (volume : Measure (Shell 1)) volume :=
    volume_preserving_funUnique (Fin 1) Space3
  have h := (join_preserving 1 n).comp (Measure.measurePreserving_swap.comp
    (((MeasurePreserving.id (dm n)).prod ((he.symm e).prod
      (MeasurePreserving.id (Measure.count : Measure (Spins 1))))).comp
        (measurePreserving_prodAssoc (dm n) volume (Measure.count : Measure (Spins 1)))))
  exact h

set_option maxHeartbeats 600000 in
/-- The normalized translated annihilator column uses all spectator momenta
and spins. Only the removed leg is restricted to the active region. -/
theorem relativeEntry_countContact_fock_sector {n : ℕ} {u : Sector (1+n)}
    (hu : SymmetricSector u) {ann : Set Space3} (ha : MeasurableSet ann)
    {f : Amp} (hf : Amplitude f) {M : ℝ} (hSup : ∀ i, ∀ᵐ k ∂volume, ‖f k i‖ ≤ M) :
    let U (p : (Modes n × Space3) × Spins 1) := ann.indicator
      (fun _ => raw u ((fun _ => p.1.2), p.2) p.1.1) p.1.2
    let a (p : Modes n × Space3) := ∑ i : Spins 1,
      regularRemovedFourier (fun k => conj (f k (i 0)) * U ((p.1, k), i)) p.2
    MemLp a 2 ((dm n).prod volume) ∧
      (∫ p, ‖a p‖ ^ 2 ∂(dm n).prod volume) ≤ (Fintype.card (Spins 1) : ℝ) *
        ((2 * Real.pi) ^ 3 * M ^ 2) *
        ((n + 1 : ℝ) * (sectorInner u u).re) := by
  intro U a
  have hu' := (sector_memLp hu).comp_measurePreserving (countContact_join_preserving n)
  have hraw : MemLp (fun p : (Modes n × Space3) × Spins 1 =>
      raw u ((fun _ => p.1.2), p.2) p.1.1) 2 (((dm n).prod volume).prod Measure.count) := by
    exact hu'.const_mul _
  have hU : MemLp U 2 (((dm n).prod volume).prod Measure.count) := by
    have hmeas : Measurable (fun p : (Modes n × Space3) × Spins 1 => p.1.2) :=
      measurable_snd.comp measurable_fst
    exact hraw.indicator (hmeas ha).nullMeasurableSet
  obtain ⟨hs, hb⟩ := countContact_finite_spins (fun i => hf.1 (i 0)) hU (fun i => hSup (i 0))
  refine ⟨hs, hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  let w (p : (Modes n × Space3) × Spins 1) := raw u ((fun _ => p.1.2), p.2) p.1.1
  calc
    _ ≤ ∫ p, ‖w p‖ ^ 2 ∂((dm n).prod volume).prod Measure.count := by
      refine integral_mono (hU.integrable_norm_pow (by decide))
        (hraw.integrable_norm_pow (by decide)) fun p => ?_
      by_cases h : p.1.2 ∈ ann <;> simp [U, w, h]
    _ = _ := by
      have hn : (((1+n).factorial : ℝ) / n.factorial) = n + 1 := by
        rw [Nat.add_comm 1 n, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
          mul_div_cancel_right₀ _ (by positivity)]
      simp only [w, raw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, hn, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1)]
      rw [integral_const_mul]
      apply congrArg ((n + 1 : ℝ) * ·)
      rw [← sector_integral_sq hu]
      let g (p : Modes (1+n)) := ‖u p.1 p.2‖ ^ 2
      have h := countContact_join_preserving n
      have hg : AEStronglyMeasurable g (dm (1+n)) :=
        (sector_memLp hu).aestronglyMeasurable.norm.pow 2
      rw [← h.map_eq] at hg
      exact (integral_map h.measurable.aemeasurable hg).symm.trans (by rw [h.map_eq])

end QG.Scalar.Fields
