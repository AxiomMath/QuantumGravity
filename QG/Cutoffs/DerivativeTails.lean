import QG.Cutoffs.DerivativeCost

/-! One compact test, including all Schwartz labels, directions,
complex dates and real increments. The threshold can be chosen
before the site, the two strengths and all larger exponents. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel
open QG.Approximation hiding Pattern

variable {c : Constants} {L : Bands} {P : WeightedAxes} {t : Counts → Demand}
    {m : ℕ → ℕ} (b : TestedSeries c P L t m) {n : ℕ}
    (w : Pattern n) (d : List (Fin n)) (k : ℕ) (β : Decay)
    {K : Set (Sample n)} {ε : ℝ}

theorem compactDegrees (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ i in atTop, let δ := coefficientSum (derivatives c.hbar w d) * dyadic i
      δ < ε ∧ ∀ a : Site, (counts a).index ≤ i → InBox a (i+1) →
        ∀ l l', allowedAt (fun _ _ => b.degrees.J i) a l →
          allowedAt (fun _ _ => b.degrees.J i) a l' →
          ∀ z ∈ K, ∀ γ : Decay, β.val ≤ γ.val →
            WordGraphCost b.data.regulator a l l' k γ w d z δ := by
  obtain ⟨N,hN⟩ := sampleBound c.hbar hK
  have hi : Tendsto (fun i : ℕ => i+1) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_succ i) tendsto_id
  have hb : Tendsto (fun i : ℕ => (largeTest (i+1)).α) atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    exact tendsto_atTop_mono (fun _ => le_max_right _ _)
      (tendsto_natCast_atTop_atTop.comp hi)
  have hs := dyadicZero.const_mul (coefficientSum (derivatives c.hbar w d))
  rw [mul_zero] at hs
  filter_upwards [hi.eventually (eventually_ge_atTop N),
    hi.eventually (eventually_ge_atTop k),
    hi.eventually (eventually_ge_atTop (w.length+d.length)),
    hb.eventually (ge_mem_nhds β.property),hs.eventually (gt_mem_nhds he)]
    with i hR hk hw hβ hδ
  exact ⟨hδ,fun a ha hbox _ _ hl hl' z hz _ hγ =>
    degreeWords b ha hbox hl hl' hk (hβ.trans hγ)
      ((hN z hz).trans (Nat.cast_le.mpr hR)) w d hw⟩

theorem countDerivatives (g s : ℕ) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ i in Setting.removal g s b.series.threshold,
      let a := site i
      let δ := coefficientSum (derivatives c.hbar w d) * dyadic (counts a).index
      δ < ε ∧ ∀ l l', allowedAt b.series.threshold a l →
        allowedAt b.series.threshold a l' →
        ∀ z ∈ K, ∀ γ : Decay, β.val ≤ γ.val →
          WordGraphCost b.data.regulator a l l' k γ w d z δ := by
  have hi := countIndexLimit.comp (countsLimit (bg := g) (bs := s) (J := b.series.threshold))
  filter_upwards [assignedEventually,hi.eventually (compactDegrees b w d k β hK he)] with i ha ht
  exact ⟨ht.1,fun _ _ hl hl' => ht.2 (site i) le_rfl ha _ _
    (atOriginal b hl) (atOriginal b hl')⟩

end QG.Cutoffs
