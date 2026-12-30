import QG.Scalar.Scattering.Clustering.FieldSplitSector

/-! Oscillatory split integrals with moving shell amplitudes. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private split_phase_integrable from QG.Scalar.Scattering.Clustering.FieldSplitSector

/-- Dilation decay persists for dominated moving amplitudes if each
subsequence has a further subsequence with an almost-everywhere limit. -/
theorem fastSplit_dilation {n : ℕ} (e : ℕ → Shell n → ℝ)
    (he : ∀ j, Measurable (e j))
    (hd : ∀ j (r : ℝ), 0 < r → ∀ k, e j (r • k) = r * e j k)
    (hescape : ∀ᵐ k ∂volume, Tendsto (fun j => e j k) atTop (cocompact ℝ))
    (f : ℕ → Shell n → ℂ) (hf : ∀ j, AEMeasurable (f j) volume)
    {M : Shell n → ℝ} (hM : Integrable M)
    (hbound : ∀ j, ∀ᵐ k ∂volume, ‖f j k‖ ≤ M k)
    (hsub : ∀ s : ℕ → ℕ, StrictMono s → ∃ r : ℕ → ℕ, StrictMono r ∧
      ∃ g : Shell n → ℂ, ∀ᵐ k ∂volume, Tendsto (fun j => f (s (r j)) k) atTop (𝓝 (g k))) :
    Tendsto (fun j => ∫ k, cis (e j k) * f j k) atTop (𝓝 0) := by
  by_contra hno
  obtain ⟨U, hU, hbad⟩ := not_tendsto_iff_exists_frequently_notMem.mp hno
  obtain ⟨s, hs, hsbad⟩ := extraction_of_frequently_atTop hbad
  obtain ⟨r, hr, g, hlim⟩ := hsub s hs
  let m := s ∘ r
  have hm : Tendsto m atTop atTop := (hs.comp hr).tendsto_atTop
  have hfi (j : ℕ) : Integrable (f j) := hM.mono' (hf j).aestronglyMeasurable (hbound j)
  have hg_bound : ∀ᵐ k ∂volume, ‖g k‖ ≤ M k := by
    filter_upwards [hlim, ae_all_iff.mpr fun j => hbound (m j)] with k hk hMk
    exact le_of_tendsto hk.norm (.of_forall hMk)
  have hg : Integrable g := hM.mono'
    (aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hf (m j)).aestronglyMeasurable) hlim)
    hg_bound
  let D (j : ℕ) (k : Shell n) := cis (e (m j) k) * (f (m j) k - g k)
  have hcis (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_I_mul_ofReal x
  have hD (j : ℕ) : Integrable (D j) := split_phase_integrable (he (m j)) ((hfi (m j)).sub hg)
  have hD_bound (j : ℕ) : ∀ᵐ k ∂volume, ‖D j k‖ ≤ 2 * M k := by
    filter_upwards [hbound (m j), hg_bound] with k hfk hgk
    dsimp only [D]
    rw [norm_mul, hcis, one_mul, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hfk hgk)
  have hD_lim : ∀ᵐ k ∂volume, Tendsto (fun j => D j k) atTop (𝓝 0) := by
    filter_upwards [hlim] with k hk
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hdist : Tendsto (fun j => ‖f (m j) k - g k‖) atTop (𝓝 0) := by
      simpa only [dist_eq_norm, m, Function.comp_apply] using (tendsto_iff_dist_tendsto_zero.mp hk)
    simpa only [D, norm_mul, hcis, one_mul] using hdist
  have herror : Tendsto (fun j => ∫ k, D j k) atTop (𝓝 0) := by
    rw [← integral_zero (Shell n) ℂ]
    exact tendsto_integral_of_dominated_convergence (fun k => 2 * M k)
      (fun j => (hD j).aestronglyMeasurable) (hM.const_mul 2) hD_bound hD_lim
  have hfixed := (field_dilation e he hd hescape hg).comp hm
  have hsum : Tendsto (fun j => (∫ k, D j k) + ∫ k, cis (e (m j) k) * g k) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, add_zero] using herror.add hfixed
  have hgood : Tendsto (fun j => ∫ k, cis (e (m j) k) * f (m j) k) atTop (𝓝 0) := by
    refine hsum.congr fun j => ?_
    rw [← integral_add (hD j) (split_phase_integrable (he (m j)) hg)]
    exact integral_congr_ae (.of_forall fun k => by dsimp only [D]; ring)
  obtain ⟨j, hj⟩ := (hgood.eventually_mem hU).exists
  exact hsbad (r j) hj

/-- Every signed partition has nonnegative free-energy deficit. -/
theorem fastSplit_gap_nonneg (c : Constants) {n : ℕ} {p : SignedPhasePartition n}
    (hp : IsSignedPhasePartition p) (k : Shell n) : 0 ≤ splitGap c p k := by
  classical
  have hcover : p.biUnion Prod.fst = Finset.univ := by
    refine Finset.eq_univ_of_forall fun i => ?_
    obtain ⟨b, hb, _⟩ := hp.2.1 i
    exact Finset.mem_biUnion.mpr ⟨b, hb.1, hb.2⟩
  have hdisjoint : Set.PairwiseDisjoint (↑p : Set (Finset (Fin n) × Bool)) Prod.fst := by
    intro b hb d hd hbd
    refine Finset.disjoint_left.mpr fun i hbi hdi => ?_
    obtain ⟨a, _, ha⟩ := hp.2.1 i
    exact hbd ((ha b ⟨hb, hbi⟩).trans (ha d ⟨hd, hdi⟩).symm)
  apply div_nonneg (sub_nonneg.mpr ?_) c.quantum.le
  rw [Boson.freeTotal_time, ← hcover, Finset.sum_biUnion hdisjoint]
  refine Finset.sum_le_sum fun b _ => ?_
  let v := ∑ i ∈ b.1, c.hbar • k i
  have hsign : (if b.2 then (-1 : ℝ) else 1) * ‖v‖ ≤ ‖v‖ := by
    cases b.2 <;> simp [norm_nonneg]
  refine hsign.trans ((norm_sum_le _ _).trans_eq ?_)
  exact Finset.sum_congr rfl fun i _ => by rw [norm_smul, Real.norm_of_nonneg c.quantum.le]

/-- A split at either signed date suffices for decay of the paired phase
against dominated moving amplitudes. -/
theorem fastSplit_dates (c : Constants) {n : ℕ} (p q : SignedPhasePartition n)
    (hp : IsSignedPhasePartition p) (hq : IsSignedPhasePartition q)
    (hsplit : IsSplitPartition p ∨ IsSplitPartition q)
    (t s : ℕ → ℝ) (ht : Tendsto t atTop atBot) (hs : Tendsto s atTop atTop)
    (f : ℕ → Shell n → ℂ) (hf : ∀ j, AEMeasurable (f j) volume)
    {M : Shell n → ℝ} (hM : Integrable M)
    (hbound : ∀ j, ∀ᵐ k ∂volume, ‖f j k‖ ≤ M k)
    (hsub : ∀ s : ℕ → ℕ, StrictMono s → ∃ r : ℕ → ℕ, StrictMono r ∧
      ∃ g : Shell n → ℂ, ∀ᵐ k ∂volume, Tendsto (fun j => f (s (r j)) k) atTop (𝓝 (g k))) :
    Tendsto (fun j => ∫ k, cis (t j * splitGap c p k - s j * splitGap c q k) * f j k)
      atTop (𝓝 0) := by
  let e (j : ℕ) (k : Shell n) := t j * splitGap c p k - s j * splitGap c q k
  have he (j : ℕ) : Measurable (e j) :=
    ((splitGap_continuous c p).measurable.const_mul _).sub
      ((splitGap_continuous c q).measurable.const_mul _)
  refine fastSplit_dilation e he ?_ ?_ f hf hM hbound hsub
  · intro j r hr k
    simp only [e, splitGap_smul c p r hr, splitGap_smul c q r hr]
    ring
  · have hpos : ∀ᵐ k ∂volume, 0 < splitGap c p k ∨ 0 < splitGap c q k :=
      hsplit.elim (fun h => (splitGap_pos c h).mono fun _ hk => Or.inl hk)
        (fun h => (splitGap_pos c h).mono fun _ hk => Or.inr hk)
    filter_upwards [hpos] with k hk
    refine Tendsto.mono_right (tendsto_atBot.2 fun b => ?_) atBot_le_cocompact
    rcases hk with hk | hk
    · filter_upwards [(ht.atBot_mul_const hk).eventually (eventually_le_atBot b),
        hs.eventually (eventually_ge_atTop (0 : ℝ))] with j hj hs_j
      exact (sub_le_self _ (mul_nonneg hs_j (fastSplit_gap_nonneg c hq k))).trans hj
    · filter_upwards [ht.eventually (eventually_le_atBot (0 : ℝ)),
        (hs.atTop_mul_const hk).eventually (eventually_ge_atTop (-b))] with j ht_j hj
      have hnonpos := mul_nonpos_of_nonpos_of_nonneg ht_j (fastSplit_gap_nonneg c hp k)
      dsimp only [e]
      linarith only [hnonpos, hj]

end QG.Scalar.Scattering
