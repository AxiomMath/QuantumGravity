import QG.Scalar.Scattering.Products.OrderedDense
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! Uniform convergence on compact sets of ordered Cartesian packets. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel

open private orderedLabels orderedLabelWave orderedLabelWave_norm
  from QG.Scalar.Scattering.Products.OrderedDense

private theorem ordered_norm_le_difference {c : Constants} {n : ℕ} {u v : Sector n}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v)) :
    normSector (cartesian c u) ≤
      normSector (cartesian c (u - v)) + normSector (cartesian c v) := by
  let x : orderedLabels c n := ⟨u, hu⟩
  let y : orderedLabels c n := ⟨v, hv⟩
  change normSector (cartesian c (x : Sector n)) ≤
    normSector (cartesian c ((x - y : orderedLabels c n) : Sector n)) +
      normSector (cartesian c (y : Sector n))
  rw [← orderedLabelWave_norm x, ← orderedLabelWave_norm (x - y), ← orderedLabelWave_norm y, map_sub]
  calc
    _ = ‖orderedLabelWave c n x - orderedLabelWave c n y + orderedLabelWave c n y‖ := by
      rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _

/-- Compact ordered packets are bounded in the original Cartesian sector norm. -/
theorem ordered_compact_bound {c : Constants} {n : ℕ} {U : Set (Sector n)}
    (hU : PacketCompact c U) : ∃ K : ℝ, 0 < K ∧ ∀ u ∈ U, normSector (cartesian c u) ≤ K := by
  classical
  by_contra hBound
  have hPick (i : ℕ) : ∃ v ∈ U, (i : ℝ) + 1 < normSector (cartesian c v) := by
    by_contra h
    apply hBound
    exact ⟨(i : ℝ) + 1, by positivity, fun v hv => le_of_not_gt fun hgt => h ⟨v, hv, hgt⟩⟩
  choose v hv hLarge using hPick
  obtain ⟨u, hu, k, hk, hConverges⟩ := hU.2 v hv
  obtain ⟨m, hm⟩ := exists_nat_ge (normSector (cartesian c u))
  have hIndices : ∀ᶠ i in atTop, m ≤ k i :=
    hk.tendsto_atTop.eventually (eventually_ge_atTop m)
  have hFalse : ∀ᶠ i : ℕ in atTop, False := by
    filter_upwards [hIndices, hConverges.eventually_lt_const (by norm_num : (0 : ℝ) < 1)]
      with i hi hNear
    have hi' : (m : ℝ) ≤ k i := by exact_mod_cast hi
    have hTriangle := ordered_norm_le_difference (hU.1 _ (hv (k i))) (hU.1 u hu)
    linarith [hLarge (k i)]
  exact hFalse.exists.choose_spec

/-- An individual ordered packet is compact in the Cartesian sector norm. -/
theorem ordered_compact_singleton {c : Constants} {n : ℕ} {u : Sector n}
    (hu : Ordered (cartesian c u)) : PacketCompact c {u} := by
  refine ⟨fun v hv => (Set.mem_singleton_iff.mp hv).symm ▸ hu, ?_⟩
  intro v hv
  refine ⟨u, Set.mem_singleton _, id, strictMono_id, ?_⟩
  have hZero : normSector (cartesian c (0 : Sector n)) = 0 := by
    simpa only [map_zero, norm_zero, Submodule.coe_zero] using
      (orderedLabelWave_norm (0 : orderedLabels c n)).symm
  have hConstant : (fun j : ℕ => normSector (cartesian c (v (id j) - u))) = fun _ => 0 := by
    funext j
    rw [id_eq, Set.mem_singleton_iff.mp (hv j), sub_self, hZero]
  rw [hConstant]
  exact tendsto_const_nhds

/-- Convergence on the invariant annular products extends uniformly to compact
sets of ordered packets under a common eventual operator bound. -/
theorem ordered_uniform {ι κ E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : Constants} {n : ℕ} (l : Filter ι) [l.IsCountablyGenerated] (J : Set κ)
    (F : ι → κ → Sector n → E) (σ : ℂ →+* ℂ)
    (hl : ∀ᶠ t in l, ∀ s ∈ J, ∀ u v, Ordered (cartesian c u) → Ordered (cartesian c v) →
      ∀ a : ℂ, F t s (a • u + v) = σ a • F t s u + F t s v)
    (hb : ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in l, ∀ s ∈ J, ∀ u, Ordered (cartesian c u) →
      ‖F t s u‖ ≤ K * normSector (cartesian c u))
    (hp : ∀ g : Fin n → Amp, (∀ i, Annular (g i)) → ∀ ε > (0 : ℝ),
      ∀ᶠ t in l, ∀ s ∈ J, ‖F t s (invariant c (productLabel g))‖ < ε)
    {U : Set (Sector n)} (hU : PacketCompact c U) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in l, ∀ s ∈ J, ∀ u ∈ U, ‖F t s u‖ < ε := by
  classical
  obtain ⟨K, hK, hBound⟩ := hb
  have hOrderedZero : Ordered (cartesian c (0 : Sector n)) := (orderedLabels c n).zero_mem
  have hZero : ∀ᶠ t in l, ∀ s ∈ J, F t s 0 = 0 := by
    filter_upwards [hl] with t ht s hs
    have he := ht s hs 0 0 hOrderedZero hOrderedZero 1
    simp only [smul_zero, zero_add, map_one, one_smul] at he
    exact add_left_cancel (he.symm.trans (add_zero _).symm)
  let P := Submodule.span ℂ {w : Sector n |
    ∃ g : Fin n → Amp, (∀ i, Annular (g i)) ∧ w = invariant c (productLabel g)}
  have hSpan (u : Sector n) (hu : u ∈ P) :
      Ordered (cartesian c u) ∧ ∀ δ > (0 : ℝ), ∀ᶠ t in l, ∀ s ∈ J, ‖F t s u‖ < δ := by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨g, hg, rfl⟩ := hu
      exact ⟨ordered_productPacket c (fun i => (hg i).1), hp g hg⟩
    | zero =>
      refine ⟨hOrderedZero, fun δ hδ => ?_⟩
      filter_upwards [hZero] with t ht s hs
      simpa only [ht s hs, norm_zero] using hδ
    | add u v _ _ ihu ihv =>
      refine ⟨(orderedLabels c n).add_mem ihu.1 ihv.1, fun δ hδ => ?_⟩
      filter_upwards [hl, ihu.2 (δ / 2) (half_pos hδ), ihv.2 (δ / 2) (half_pos hδ)]
        with t ht hU' hV' s hs
      have he := ht s hs u v ihu.1 ihv.1 1
      simp only [one_smul, map_one] at he
      rw [he]
      exact (norm_add_le _ _).trans_lt (by linarith [hU' s hs, hV' s hs])
    | smul a u _ ih =>
      refine ⟨(orderedLabels c n).smul_mem a ih.1, fun δ hδ => ?_⟩
      let M := ‖σ a‖ + 1
      have hM : 0 < M := by dsimp [M]; positivity
      filter_upwards [hl, hZero, ih.2 (δ / M) (div_pos hδ hM)] with t ht hz hSmall s hs
      have he := ht s hs u 0 ih.1 hOrderedZero a
      simp only [add_zero, hz s hs] at he
      rw [he, norm_smul]
      calc
        _ ≤ M * ‖F t s u‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
        _ < δ := by simpa only [mul_comm M, div_mul_cancel₀ _ hM.ne'] using
          mul_lt_mul_of_pos_left (hSmall s hs) hM
  have hEstimate : ∀ᶠ t in l, ∀ s ∈ J, ∀ u v,
      Ordered (cartesian c u) → Ordered (cartesian c v) →
      ‖F t s u‖ ≤ K * normSector (cartesian c (u - v)) + ‖F t s v‖ := by
    filter_upwards [hl, hBound] with t ht hb' s hs u v hu hv
    have hDiff : Ordered (cartesian c (u - v)) := (orderedLabels c n).sub_mem hu hv
    have he := ht s hs (u - v) v hDiff hv 1
    simp only [one_smul, sub_add_cancel, map_one] at he
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (hb' s hs _ hDiff) le_rfl)
  have hPoint (u : Sector n) (hu : Ordered (cartesian c u)) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ t in l, ∀ s ∈ J, ‖F t s u‖ < δ := by
    obtain ⟨v, hv, hvOrder, hvNear⟩ := ordered_dense c hu (div_pos (half_pos hδ) hK)
    have hNear : K * normSector (cartesian c (u - v)) < δ / 2 := by
      simpa only [mul_comm K] using (lt_div_iff₀ hK).mp hvNear
    filter_upwards [hEstimate, (hSpan v hv).2 (δ / 2) (half_pos hδ)] with t ht hSmall s hs
    linarith [ht s hs u v hu hvOrder, hSmall s hs]
  by_contra hNot
  have hOften : ∃ᶠ t in l, ¬ (∀ s ∈ J, ∀ u ∈ U, ‖F t s u‖ < ε) := not_eventually.mp hNot
  have hBad : ∃ᶠ t in l, ∃ s ∈ J, ∃ u ∈ U, ε ≤ ‖F t s u‖ :=
    hOften.mono fun t ht => by push Not at ht; exact ht
  obtain ⟨t, ht, hCounter⟩ := exists_seq_forall_of_frequently hBad
  choose s hs v hv hLarge using hCounter
  obtain ⟨u, hu, k, hk, hConverges⟩ := hU.2 v hv
  have hSubsequence : Tendsto (t ∘ k) atTop l := ht.comp hk.tendsto_atTop
  have hFalse : ∀ᶠ i : ℕ in atTop, False := by
    filter_upwards [hSubsequence.eventually hEstimate,
      hSubsequence.eventually (hPoint u (hU.1 u hu) (ε / 2) (half_pos hε)),
      hConverges.eventually_lt_const (div_pos (half_pos hε) hK)] with i hAt hLimit hNear
    have hScaledNear : K * normSector (cartesian c (v (k i) - u)) < ε / 2 := by
      simpa only [mul_comm K] using (lt_div_iff₀ hK).mp hNear
    have hNorm := hAt (s (k i)) (hs (k i)) (v (k i)) u (hU.1 _ (hv (k i))) (hU.1 u hu)
    simp only [Function.comp_apply] at hNorm hLimit
    linarith [hNorm, hScaledNear, hLimit (s (k i)) (hs (k i)), hLarge (k i)]
  exact hFalse.exists.choose_spec

end QG.Scalar.Scattering
