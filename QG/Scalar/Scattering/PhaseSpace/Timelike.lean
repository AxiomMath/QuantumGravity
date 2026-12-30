import QG.Scalar.Scattering.PhaseSpace.Spectator

/-! The sum of null leg momenta is a.e. timelike in every occupation at least two. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

private theorem ae_strict_pair_triangle :
    ∀ᵐ z : Space3 × Space3 ∂volume, ‖z.1 + z.2‖ < ‖z.1‖ + ‖z.2‖ := by
  have hmeas : MeasurableSet {z : Space3 × Space3 | ‖z.1 + z.2‖ < ‖z.1‖ + ‖z.2‖} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  change ∀ᵐ z : Space3 × Space3 ∂(volume : Measure Space3).prod volume,
    ‖z.1 + z.2‖ < ‖z.1‖ + ‖z.2‖
  apply (Measure.ae_prod_iff_ae_ae hmeas).mpr
  have hnonzero : ∀ᵐ p : Space3 ∂volume, p ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    exact measure_singleton (μ := (volume : Measure Space3)) (0 : Space3)
  filter_upwards [hnonzero] with p hp
  have hproper : Submodule.span ℝ ({p} : Set Space3) ≠ ⊤ := by
    intro h
    have hdim : Module.finrank ℝ (Submodule.span ℝ ({p} : Set Space3)) = 1 :=
      finrank_span_singleton hp
    rw [h, finrank_top] at hdim
    simp [Space3] at hdim
  have hnull : ∀ᵐ q : Space3 ∂volume, q ∉ Submodule.span ℝ ({p} : Set Space3) := by
    rw [ae_iff]
    simp only [not_not]
    exact Measure.addHaar_submodule (volume : Measure Space3) _ hproper
  filter_upwards [hnull] with q hq
  refine lt_of_le_of_ne (norm_add_le p q) fun h => hq ?_
  rw [Submodule.mem_span_singleton]
  refine ⟨‖q‖ / ‖p‖, ?_⟩
  rw [div_eq_inv_mul, mul_smul, norm_add_eq_iff_real.mp h,
    inv_smul_smul₀ (norm_ne_zero_iff.mpr hp)]

/-- Except on a volume-null set, an occupation with at least two legs
has total energy strictly greater than the magnitude of its spatial momentum. -/
theorem ae_timelike_freeTotal (c : Constants) {n : ℕ} (hn : 2 ≤ n) :
    ∀ᵐ k : Shell n ∂volume, ‖(freeTotal c.hbar k).2‖ < (freeTotal c.hbar k).1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hpair : ∀ᵐ p : Shell 2 ∂volume, ‖p 0 + p 1‖ < ‖p 0‖ + ‖p 1‖ :=
    (volume_preserving_piFinTwo (fun _ => Space3)).quasiMeasurePreserving.ae ae_strict_pair_triangle
  have hmeas : MeasurableSet {k : Shell (2 + m) | ‖(freeTotal c.hbar k).2‖ <
      (freeTotal c.hbar k).1} := by
    unfold freeTotal
    exact measurableSet_lt (by fun_prop) (by fun_prop)
  have happend := fin_append_volume_preserving (V := Space3) 2 m
  rw [← happend.map_eq, ae_map_iff happend.measurable.aemeasurable hmeas]
  have hfirst : ∀ᵐ z : Shell 2 × Shell m ∂(volume : Measure (Shell 2)).prod volume,
      ‖z.1 0 + z.1 1‖ < ‖z.1 0‖ + ‖z.1 1‖ :=
    Measure.quasiMeasurePreserving_fst.ae hpair
  filter_upwards [hfirst] with z hz
  simp only [freeTotal, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, ← Finset.smul_sum, norm_smul, Real.norm_of_nonneg c.quantum.le]
  apply mul_lt_mul_of_pos_left _ c.quantum
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.sum_univ_two]
  exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hz (norm_sum_le _ _))

end QG.Scalar.Scattering
