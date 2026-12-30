import QG.Scalar.Scattering.DatedPackets.DatedColourSeparation
import QG.Scalar.Scattering.DatedPackets.DatedRotationPair

/-! Leg-floor propagation along the chronological colour coefficients. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields Recognition Spectral

variable {N : ℕ} {c : Constants} {w : SplittingWindows N c} {C : WickVertexCubeFamily N}
    {x : Realized c} {S : Sectors x.H} {G : Spectrum x.H}
    {R : WickShellRamp} {ρ : ℝ → ℝ} {U : ℕ → Op x.H} {i : Fin 2}

private theorem eventually_datedEnergyWindow {E : ℝ} (hE : 0 < E) :
    ∀ᶠ M : ℝ in atTop, 1 ≤ M ∧ c.hbar * M ^ (-1+(1/2 : ℝ)) ≤ E := by
  have hDecay : Tendsto (fun M : ℝ => c.hbar * M ^ (-1+(1/2 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, show (-1+(1/2 : ℝ)) = -(1/2 : ℝ) by norm_num] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)).const_mul c.hbar
  exact (eventually_ge_atTop (1 : ℝ)).and (hDecay.eventually_le_const hE)

private theorem datedColour_iterate_floor
    (hs : DatedColourStep x S G) (hU : w.DatedWindow C R ρ S U)
    (hl : w.DatedLimit x S i U G) (m k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ E > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ v, v ∈ orderedLow S m → boundedEnergy x E v →
      datedLegFloor S (L^(-1+ε)) v = v →
      datedLegFloor S (1/L) ((datedColourApply G)^[k] v) = (datedColourApply G)^[k] v := by
  induction k generalizing ε with
  | zero =>
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL v _ _ hIn
    have hRadius : 1/L ≤ L ^ (-1+ε) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hL (le_add_of_nonneg_right hε.le)
    exact datedLegFloor_mono hRadius hIn
  | succ k ih =>
    obtain ⟨η, hη, hpos, hRates⟩ := datedScale_pair hε
    obtain ⟨E₀, hE₀, h₀⟩ := ih hη
    obtain ⟨E₁, hE₁, h₁⟩ := datedColour_separation hU hl (m+k) hη
    obtain ⟨M, hM, hIter⟩ := ((eventually_datedEnergyWindow (c := c) hE₁).and
      (hs.iterate m k (ε := 1/2) (by norm_num))).exists
    refine ⟨min E₀ (c.hbar * (1/M)), lt_min hE₀
      (mul_pos c.quantum (one_div_pos.mpr (zero_lt_one.trans_le hM.1))), ?_⟩
    filter_upwards [(tendsto_rpow_atTop hpos).eventually h₀, h₁,
      eventually_ge_atTop (1 : ℝ)] with L h₀L h₁L hL v hv hE hIn
    obtain ⟨hRadius, _, hPrev⟩ := hRates L hL
    have hFloor := h₀L v hv (boundedEnergy_mono (min_le_left _ _) hE)
      (datedLegFloor_mono hPrev hIn)
    rw [hRadius] at hFloor
    obtain ⟨_, hLow, hEnergy, _, _⟩ := hIter v hv
      (boundedEnergy_mono (min_le_right _ _) hE)
    rw [Function.iterate_succ_apply']
    exact h₁L _ hLow (boundedEnergy_mono hM.2 hEnergy) hFloor

private theorem datedColour_term_floor
    (hs : DatedColourStep x S G) (hU : w.DatedWindow C R ρ S U)
    (hl : w.DatedLimit x S i U G) (m k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ E > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ v, v ∈ orderedLow S m → boundedEnergy x E v →
      datedLegFloor S (L^(-1+ε)) v = v →
      datedLegFloor S (1/L) (datedColourTerm c G k v) = datedColourTerm c G k v := by
  obtain ⟨E, hE, hIter⟩ := datedColour_iterate_floor hs hU hl m k hε
  refine ⟨E, hE, ?_⟩
  filter_upwards [hIter] with L hIterL v hv hEnergy hIn
  rw [datedColourTerm, map_smul, hIterL v hv hEnergy hIn]

/-- Each fixed chronological pair preserves the leg floor from the input
radius with arbitrary positive exponent loss to the output radius `1/L`. -/
theorem DatedRotation.pair_floor
    {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H} {U : Fin 2 → ℕ → Op x.H}
    (h : DatedRotation x S Z Γ) (hU : ∀ i, w.DatedWindow C R ρ S (U i))
    (hl : ∀ i, w.DatedLimit x S i (U i) (Γ i))
    (n d b a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ E > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ v, DatedDegree S n d v → boundedEnergy x E v →
      datedLegFloor S (L^(-1+ε)) v = v →
      datedLegFloor S (1/L) (datedColourPair c Γ b a v) = datedColourPair c Γ b a v := by
  obtain ⟨η, hη, hpos, hRates⟩ := datedScale_pair hε
  obtain ⟨E₀, hE₀, h₀⟩ := datedColour_term_floor (h.step 0) (hU 0) (hl 0) (n+d) b hη
  obtain ⟨E₁, hE₁, h₁⟩ := datedColour_term_floor (h.step 1) (hU 1) (hl 1) (n+(d+b)) a hη
  obtain ⟨M, hM, hTerm⟩ := ((eventually_datedEnergyWindow (c := c) hE₁).and
    ((h.step 0).term n d b (ε := 1/2) (by norm_num))).exists
  refine ⟨min E₀ (c.hbar * (1/M)), lt_min hE₀
    (mul_pos c.quantum (one_div_pos.mpr (zero_lt_one.trans_le hM.1))), ?_⟩
  filter_upwards [(tendsto_rpow_atTop hpos).eventually h₀, h₁,
    eventually_ge_atTop (1 : ℝ)] with L h₀L h₁L hL v hv hE hIn
  obtain ⟨hRadius, _, hPrev⟩ := hRates L hL
  have hFloor := h₀L v hv.low (boundedEnergy_mono (min_le_left _ _) hE)
    (datedLegFloor_mono hPrev hIn)
  rw [hRadius] at hFloor
  obtain ⟨hDegree, hEnergy, _⟩ := hTerm v hv (boundedEnergy_mono (min_le_right _ _) hE)
  exact h₁L _ hDegree.low (boundedEnergy_mono hM.2 hEnergy) hFloor

end QG.Scalar.Scattering
