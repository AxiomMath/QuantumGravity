import QG.Scalar.BlackHoles.Microscopic.Emission.RadialFrameBanks

/-! Fixed radial reads are preserved by summation over disjoint physical
shape slots. The passage to the countable sum takes place in the
realized Fock Hilbert norm. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BindingRanges QG.Scalar.Binding
open scoped Classical Topology

namespace QG.Scalar.Microscopic.RadialInsertion

open private coordinate coordinate_ae from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyPatchBanks
open private fockCoordinates from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertMap

variable {c : Constants} {x : Realized c} {n : ℕ} {I : Set ℝ}

private theorem wave_sum_ae {u : ℕ → x.H.E} {v : x.H.E} (h : HasSum u v)
    (σ : Spins n)
    (hs : ∀ᵐ k ∂volume, Summable (fun j => ‖x.F.wave n (u j) k σ‖)) :
    ∀ᵐ k ∂volume, x.F.wave n v k σ = ∑' j, x.F.wave n (u j) k σ := by
  let T := coordinate x ⟨n, σ⟩
  have ht := (h.mapL T).tendsto_sum_nat
  obtain ⟨s, hmono, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have heq : ∀ᵐ k ∂volume, ∀ j, (∑ i ∈ Finset.range j, T (u i)) k =
      ∑ i ∈ Finset.range j, T (u i) k :=
    ae_all_iff.mpr (fun j => Lp.coeFn_fun_finsetSum _ _)
  have hc : ∀ᵐ k ∂volume, ∀ j, T (u j) k = x.F.wave n (u j) k σ :=
    ae_all_iff.mpr (fun j => coordinate_ae x ⟨n, σ⟩ (u j))
  filter_upwards [hlim, heq, hc, coordinate_ae x ⟨n, σ⟩ v, hs] with k hlim heq hc hv hs
  change T v k = x.F.wave n v k σ at hv
  have hall : Tendsto (fun j => ∑ i ∈ Finset.range (s j), x.F.wave n (u i) k σ)
      atTop (𝓝 (x.F.wave n v k σ)) := by
    simpa only [Function.comp_apply, heq, hc, hv] using hlim
  exact (hasSum_of_subseq_of_summable hs
    (tendsto_finset_range.comp hmono.tendsto_atTop) hall).tsum_eq.symm

private theorem wave_summable_of_disjoint {u : ℕ → x.H.E} (σ : Spins n)
    (Q : ℕ → Patch n) (hApart : Pairwise (fun i j => Disjoint (Q i).shapes (Q j).shapes))
    (hQ : ∀ j, (Q j).wave x I (u j)) :
    ∀ᵐ k ∂volume, Summable (fun j => ‖x.F.wave n (u j) k σ‖) := by
  filter_upwards [ae_all_iff.mpr hQ] with k hk
  by_cases h : ∃ j, x.F.wave n (u j) k σ ≠ 0
  · obtain ⟨j, hj⟩ := h
    have hz (l : ℕ) (hl : l ≠ j) : ‖x.F.wave n (u l) k σ‖ = 0 := by
      rw [norm_eq_zero]
      by_contra hnonzero
      exact Set.disjoint_left.mp (hApart hl) (hk l σ hnonzero).2.2.1 (hk j σ hj).2.2.1
    exact (hasSum_single j hz).summable
  · push Not at h
    simpa only [h, norm_zero] using (summable_zero : Summable (fun _ : ℕ => (0 : ℝ)))

/-- A common radial profile remains the exact profile after taking the
Fock-norm sum over distinct shape patches. -/
theorem profile_reads_hasSum {P : EmissionProfile.Profile n I} {u : ℕ → x.H.E}
    {v : x.H.E} (h : HasSum u v) (Q : ℕ → Patch n)
    (hApart : Pairwise (fun i j => Disjoint (Q i).shapes (Q j).shapes))
    (hQ : ∀ j, (Q j).wave x I (u j)) (hP : ∀ j, P.reads x (u j)) : P.reads x v := by
  choose a ha he using hP
  refine ⟨fun p y => ∑' j, a j p y, Measurable.tsum ha, ?_⟩
  have hw := wave_sum_ae h (fun _ => sc) (wave_summable_of_disjoint (fun _ => sc) Q hApart hQ)
  filter_upwards [hw, ae_all_iff.mpr he] with k hw he
  dsimp only
  rw [hw, ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr he

end QG.Scalar.Microscopic.RadialInsertion
