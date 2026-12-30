import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountBandFloor
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountFockContact
import QG.Boson.Removal

/-! The translation estimate counts only particles in the actual active band. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

open private countContact_finite_spins countContact_join_preserving
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountFockContact
open private permModes permModes_apply permModes_preserving from QG.Boson.Removal

private def wickVertexDyadicBandMass {n : ℕ} (ann : Set Space3) (u : Sector (1+n))
    (i : Fin (1+n)) (x : Modes (1+n)) : ℝ :=
  if x.1 i ∈ ann then ‖u x.1 x.2‖^2 else 0

private theorem wickVertexDyadicBandMass_integrable {n : ℕ} {ann : Set Space3}
    (ha : MeasurableSet ann) {u : Sector (1+n)} (hu : SymmetricSector u) (i : Fin (1+n)) :
    Integrable (wickVertexDyadicBandMass ann u i) (dm (1+n)) := by
  have hm := (sector_memLp hu).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  exact hm.indicator ((measurable_pi_apply i).comp measurable_fst ha)

private theorem wickVertexDyadicBandMass_same {n : ℕ} (ann : Set Space3)
    {u : Sector (1+n)} (hu : SymmetricSector u) (i : Fin (1+n)) :
    (∫ x, wickVertexDyadicBandMass ann u i x ∂dm (1+n)) =
      ∫ x, wickVertexDyadicBandMass ann u 0 x ∂dm (1+n) := by
  let σ := Equiv.swap (0 : Fin (1+n)) i
  rw [← (permModes_preserving σ).integral_comp']
  apply integral_congr_ae
  have hSymm : ∀ᵐ x : Modes (1+n) ∂dm (1+n),
      ∀ a, u (x.1 ∘ σ) (a ∘ σ) = u x.1 a :=
    Measure.quasiMeasurePreserving_fst.ae (hu.2.1 σ)
  filter_upwards [hSymm] with x hx
  simp only [wickVertexDyadicBandMass, Function.comp_apply, permModes_apply, hx x.2, σ,
    Equiv.swap_apply_right]

/-- In the translated one-removal bound, the full sector count is
replaced exactly by the integral of the active count against its sector
mass. The spin and spectator measures are unchanged. -/
theorem wickVertexDyadic_translation_band {n : ℕ} {u : Sector (1+n)}
    (hu : SymmetricSector u) {ann : Set Space3} (ha : MeasurableSet ann)
    {f : Amp} (hf : Amplitude f) {M : ℝ} (hSup : ∀ i, ∀ᵐ k ∂volume, ‖f k i‖ ≤ M) :
    let U (p : (Modes n × Space3) × Spins 1) := ann.indicator
      (fun _ => raw u ((fun _ => p.1.2), p.2) p.1.1) p.1.2
    let a (p : Modes n × Space3) := ∑ i : Spins 1,
      regularRemovedFourier (fun k => conj (f k (i 0)) * U ((p.1, k), i)) p.2
    MemLp a 2 ((dm n).prod volume) ∧
      (∫ p, ‖a p‖ ^ 2 ∂(dm n).prod volume) ≤ (Fintype.card (Spins 1) : ℝ) *
        ((2 * Real.pi) ^ 3 * M ^ 2) *
        (∫ x : Modes (1+n), (relativeEntry_countBandNumber ann ha).value (1+n) x.1 *
          ‖u x.1 x.2‖^2 ∂dm (1+n)) := by
  intro U a
  have hw := (sector_memLp hu).comp_measurePreserving (countContact_join_preserving n)
  have hraw : MemLp (fun p : (Modes n × Space3) × Spins 1 =>
      raw u ((fun _ => p.1.2), p.2) p.1.1) 2 (((dm n).prod volume).prod Measure.count) :=
    hw.const_mul _
  have hU : MemLp U 2 (((dm n).prod volume).prod Measure.count) :=
    hraw.indicator ((measurable_snd.comp measurable_fst) ha).nullMeasurableSet
  obtain ⟨hMem, hBound⟩ := countContact_finite_spins (fun i => hf.1 (i 0)) hU (fun i => hSup (i 0))
  refine ⟨hMem, hBound.trans_eq ?_⟩
  congr 1
  have hn : (((1+n).factorial : ℝ) / n.factorial) = n + 1 := by
    rw [Nat.add_comm 1 n, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      mul_div_cancel_right₀ _ (by positivity)]
  let q (p : (Modes n × Space3) × Spins 1) := join ((fun _ => p.1.2), p.2) p.1.1
  have hPoint (p : (Modes n × Space3) × Spins 1) :
      ‖U p‖^2 = ((n : ℝ)+1) * wickVertexDyadicBandMass ann u 0 (q p) := by
    have hFirst : (q p).1 0 = p.1.2 := by
      change Fin.append (fun _ : Fin 1 => p.1.2) p.1.1.1 (Fin.castAdd n 0) = _
      rw [Fin.append_left]
    by_cases hp : p.1.2 ∈ ann
    · simp only [U, indicator_of_mem hp, wickVertexDyadicBandMass, hFirst, hp, ite_true,
        raw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
      change (Real.sqrt (((1+n).factorial : ℝ) / n.factorial))^2 * ‖u (q p).1 (q p).2‖^2 = _
      rw [hn, Real.sq_sqrt (by positivity)]
    · simp only [U, indicator_of_notMem hp, norm_zero, wickVertexDyadicBandMass, hFirst, hp,
        ite_false, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  calc
    _ = ((n : ℝ)+1) * (∫ x, wickVertexDyadicBandMass ann u 0 x ∂dm (1+n)) := by
      simp only [hPoint, integral_const_mul]
      apply congrArg (((n : ℝ)+1) * ·)
      have h := countContact_join_preserving n
      have hMeas : AEStronglyMeasurable (wickVertexDyadicBandMass ann u 0) (dm (1+n)) :=
        (wickVertexDyadicBandMass_integrable ha hu 0).aestronglyMeasurable
      rw [← h.map_eq] at hMeas
      exact (integral_map h.measurable.aemeasurable hMeas).symm.trans (by rw [h.map_eq])
    _ = ∑ i : Fin (1+n), ∫ x, wickVertexDyadicBandMass ann u i x ∂dm (1+n) := by
      simp_rw [wickVertexDyadicBandMass_same ann hu]
      simp [nsmul_eq_mul, Nat.cast_add, add_comm]
    _ = _ := by
      rw [← integral_finsetSum _ (fun i _ => wickVertexDyadicBandMass_integrable ha hu i)]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change (∑ i, wickVertexDyadicBandMass ann u i x) =
          (∑ i : Fin (1+n), if x.1 i ∈ ann then (1 : ℝ) else 0) * ‖u x.1 x.2‖^2
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : x.1 i ∈ ann <;> simp [wickVertexDyadicBandMass, hi]

end QG.Scalar.Fields
