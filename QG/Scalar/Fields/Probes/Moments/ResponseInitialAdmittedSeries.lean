import QG.Scalar.Fields.Probes.Moments.ResponseMomentSynthesis

/-! Sum the depth-zero admitted columns in the two maximal response graphs. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Spectral QG.Boson
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open private response_moment_graph_spectral responseMomentMultiplier_measurable from
  QG.Scalar.Fields.Probes.Moments.ResponseMomentGraphCut
open private response_graph_finset_sum from QG.Scalar.Fields.Probes.Moments.ResponseMomentSynthesis

private theorem sum_admitted_columns {H : Hilbert} (v : ℕ → H.E)
    (apart : Pairwise fun j k => ⟪v j, v k⟫_ℂ = 0)
    {p : ℕ → ℝ} (hp : Summable p) (h : ∀ j, ‖v j‖ ^ 2 ≤ p j) :
    Summable v ∧ ‖∑' j, v j‖ ≤ Real.sqrt (∑' j, p j) := by
  let W (j : ℕ) := Submodule.span ℂ ({v j} : Set H.E)
  let V (j : ℕ) := (W j).subtypeₗᵢ
  have hV : OrthogonalFamily ℂ (fun j => W j) V := by
    intro j k hjk a b
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp a.property
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp b.property
    change ⟪(a : H.E), (b : H.E)⟫_ℂ = 0
    rw [← hs, ← ht, inner_smul_left, inner_smul_right, apart hjk, mul_zero, mul_zero]
  let a (j : ℕ) : W j := ⟨v j, Submodule.subset_span (Set.mem_singleton _)⟩
  have hs : Summable v := (hV.summable_iff_norm_sq_summable a).mpr
    (hp.of_nonneg_of_le (fun j => sq_nonneg ‖v j‖) h)
  refine ⟨hs, le_of_tendsto' hs.hasSum.norm (fun I => ?_)⟩
  have hSum := hV.norm_sum a I
  change ‖∑ j ∈ I, v j‖ ^ 2 = ∑ j ∈ I, ‖v j‖ ^ 2 at hSum
  rw [← Real.sqrt_sq (norm_nonneg (∑ j ∈ I, v j)), hSum]
  exact Real.sqrt_le_sqrt ((Finset.sum_le_sum (fun j _ => h j)).trans
    (hp.sum_le_tsum I fun j _ => (sq_nonneg ‖v j‖).trans (h j)))

/-- Admitted clock rows can be summed using orthogonality of their
physical spin coefficients, which persists for both scalar multipliers.
The input budget keeps the original order-23/15 prices. -/
theorem response_admitted_moment_series {H : Hilbert} (S : Sectors H) {hbar : ℝ}
    (v z m : ℕ → H.E) (p : ℕ → ℝ)
    (ha : Pairwise fun j k => ⟪v j, v k⟫_ℂ = 0)
    (hb : Pairwise fun j k => ⟪z j, z k⟫_ℂ = 0)
    (hc : Pairwise fun j k => ⟪m j, m k⟫_ℂ = 0)
    (hp : Summable p) (hv : ∀ j, ‖v j‖ ^ 2 ≤ p j)
    (hZ : ∀ j, Graph ((S.fock hbar).energy.power (1/2)) (v j) (z j) ∧ ‖z j‖ ^ 2 ≤ p j)
    (hM : ∀ j, ResponseMomentGraph S 2 (v j) (m j) ∧ ‖m j‖ ^ 2 ≤ p j) :
    Summable v ∧ ∃ Z M, Graph ((S.fock hbar).energy.power (1/2)) (∑' j, v j) Z ∧
      ResponseMomentGraph S 2 (∑' j, v j) M ∧ ‖Z‖ + ‖M‖ ≤ 2 * Real.sqrt (∑' j, p j) := by
  obtain ⟨hs, _⟩ := sum_admitted_columns v ha hp hv
  obtain ⟨hz, hzn⟩ := sum_admitted_columns z hb hp (fun j => (hZ j).2)
  obtain ⟨hm, hmn⟩ := sum_admitted_columns m hc hp (fun j => (hM j).2)
  refine ⟨hs, ∑' j, z j, ∑' j, m j, ?_, ?_, (add_le_add hzn hmn).trans_eq (by ring)⟩
  · exact graphLimit (multClosed _ (powerMeas (1/2))) hs.hasSum hz.hasSum
      (Filter.Eventually.of_forall fun I => response_graph_finset_sum I fun j _ => (hZ j).1)
  · apply (response_moment_graph_spectral S 2 _ _).mpr
    exact graphLimit (multClosed _ (responseMomentMultiplier_measurable 2)) hs.hasSum hm.hasSum
      (Filter.Eventually.of_forall fun I => response_graph_finset_sum I fun j _ =>
        (response_moment_graph_spectral S 2 _ _).mp (hM j).1)

end QG.Scalar.Fields
