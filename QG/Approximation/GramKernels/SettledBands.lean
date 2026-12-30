import QG.Approximation.GramKernels.PivotColumns

/-! Choose the tolerance before the oscillator dimension, shape family and band. At each pivot every future column stays close to its continuum model. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator

variable {H : Hilbert} {j k : ℕ} {L : LabelLists} {A : Snapshot H}
    {v : Fin k → H.E} {ε : ℝ}

theorem pivot_margin (ht : SmallTable A v L j) (ho : Orthonormal ℂ v)
    (he : 0 < ε) :
    ∃ δ > 0, ∀ {F : Hilbert} {B : Snapshot F} {f : Fin k → F.E},
      (∀ i, B.ReadyAt (f i)) → GramClose δ (table B f L j) (table A v L j) →
      ∀ i, 0 < ‖f i‖ ∧ GramClose ε (table B (pivotAt f i) L j) (table A v L j) := by
  obtain ⟨ρ,M,hρ,hM,hr⟩ := gram_room ht he
  have hq : 0 < 4*M := by positivity
  let δ := min ρ (min (1/2) (ρ/(4*M)))
  have hd : 0 < δ := lt_min hρ (lt_min (by norm_num) (div_pos hρ hq))
  refine ⟨δ,hd,?_⟩
  intro F B f hf hc i
  have hl : δ ≤ 1/2 := (min_le_right ..).trans (min_le_left ..)
  obtain ⟨hb,hg⟩ := hr (hc.mono (min_le_left ..))
  refine ⟨(hc.pivot_norm ho hl i).1,hg _ (fun a => ?_)⟩
  exact (pivot_price hc ho hl hd hM hb hf i a).trans
    ((le_div_iff₀ hq).mp ((min_le_right ..).trans (min_le_right ..)))

theorem settle_bands (ht : SmallTable A v L j) (ho : Orthonormal ℂ v)
    (c : Constants) (P : WeightedAxes) (d : Levels k) (n : ℕ) (hn : n ≤ k)
    (he : 0 < ε) :
    ∃ δ > 0, ∀ {B : Counts} {r f}, BandLines c B j r d f →
      (∀ θ, GramClose δ (table (readAt c P (B.box θ)) (f θ) L j) (table A v L j)) →
      ∃ u, BandLines c B j r d u ∧ (∀ θ, Settled n (u θ)) ∧
        ∀ θ, GramClose ε (table (readAt c P (B.box θ)) (u θ) L j) (table A v L j) := by
  induction n generalizing ε with
  | zero =>
    refine ⟨ε,he,fun {_ _ _} hf hc => ⟨_,hf,fun _ _ hi => ?_,hc⟩⟩
    exact (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    obtain ⟨ρ,hρ,hr⟩ := pivot_margin ht ho he
    obtain ⟨δ,hδ,hd⟩ := ih (Nat.le_of_succ_le hn) hρ
    refine ⟨δ,hδ,?_⟩
    intro B r f hf hc
    obtain ⟨u,hu,hs,hc⟩ := hd hf hc
    let i : Fin k := ⟨n,hn⟩
    have hp (θ) := hr (fun t => (finite_preserved c.quantum (P.basis (B.box θ))
      (coordinates _)).ready (hu.band θ t).rapid) (hc θ) i
    exact ⟨_,hu.pivot i (fun θ => (hp θ).1),
      fun θ => (hs θ).next hn (hp θ).1,fun θ => (hp θ).2⟩

end QG.Approximation
