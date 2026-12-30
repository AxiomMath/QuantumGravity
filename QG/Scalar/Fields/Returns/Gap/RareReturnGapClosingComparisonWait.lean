import QG.Scalar.Fields.Probes.Moments.ResponseWeightedClockComparison
import QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearInstallation

/-! Signed Duhamel estimate for the installed clock in the comoving graph. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private undilate_free from QG.Scalar.Fields.Returns.Closing.RareReturnWord

variable {c : Constants} {x : Realized c}

/-- The physical wait acts by free flight after the assigned identification.
The Duhamel defect on the ideal orbit is therefore exactly the commutator
of the laboratory free-energy generator with that identification. The
remaining signed time acts isometrically in the comoving graph. -/
theorem rareReturn_closing_wait_graph (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) (T p : ℝ) {v v' : x.H.E}
    (hv : Graph x.F.energy.operator v v') {M : ℝ} (hM : 0 ≤ M) :
    let t := L*T
    let U := x.J.trans x.energyMap
    let D := (x.F.scaling L).symm
    (∀ s ∈ Icc (0 : ℝ) 1, ∃ a : x.H.E,
      Graph x.F.energy.operator (U (x.F.free (t*s) v)) a ∧
      x.F.energy.graphBound p (D (a - U (x.F.free (t*s) v'))) M) →
    x.F.energy.graphBound p (D (x.F.free t (U v) - U (x.F.free t v)))
      (|t| / c.hbar * M) := by
  intro t U D hGap
  let τ := -t / c.hbar
  let W (a : ℝ) := unitaryPhase x.F.energy (waveBB a)
    (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])
  have hW : Stone x.F.energy W := stoneOfGroup _ fun _ _ => rfl
  have hFlight (a : ℝ) (u : x.H.E) : W a u = x.F.free (-c.hbar * a) u := by
    change x.F.energy.bounded (wave a) u = x.F.energy.bounded (forward c.hbar (-c.hbar * a)) u
    rw [waveForward c.quantum]
    congr 2
    field_simp [c.quantum.ne']
  have hTime (s : ℝ) : -c.hbar * (τ*s) = t*s := by
    dsimp only [τ]
    field_simp [c.quantum.ne']
  have hEnd : -c.hbar * τ = t := by simpa only [mul_one] using hTime 1
  have hRest (s : ℝ) : -c.hbar * (τ - τ*s) = L*(T-T*s) := by
    rw [mul_sub, hEnd, hTime]
    dsimp only [t]
    ring
  have hCoeff (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ∃ a : x.H.E,
      Graph x.F.energy.operator (U (W (τ*s) v)) a ∧
      x.F.energy.graphBound p (D (W (τ - τ*s) (U (W (τ*s) v') - a))) M := by
    obtain ⟨a, ha, y, hy, hn⟩ := hGap s hs
    simp only [hFlight, hTime, hRest]
    refine ⟨a, ha, ?_⟩
    let r := U (x.F.free (t*s) v') - a
    change x.F.energy.graphBound p (D (x.F.free (L*(T-T*s)) r)) M
    have hMove : D (x.F.free (L*(T-T*s)) r) = x.F.free (T-T*s) (D r) :=
      undilate_free S hF hL (T-T*s) r
    rw [hMove]
    have hy' : Graph (x.F.energy.power p) (D (U (x.F.free (t*s) v') - a)) (-y) := by
      simpa only [← map_neg, neg_sub] using
        (graphMem.mpr ((x.F.energy.power p).graph.neg_mem (graphMem.mp hy)) :
          Graph (x.F.energy.power p) (-D (a - U (x.F.free (t*s) v'))) (-y))
    refine ⟨x.F.free (T-T*s) (-y),
      boundedPreserves (powerMeas p) (forwardBB c.hbar (T-T*s)) hy', ?_⟩
    · rw [← translations_time x.F, LinearIsometryEquiv.norm_map, norm_neg]
      exact hn
  obtain ⟨y, hy, hn⟩ := response_weighted_stone_wait_comparison hW hW U D
    x.F.energy (powerMeas p) hv τ hM hCoeff
  simp only [hFlight, hEnd] at hy
  refine ⟨-y, ?_, ?_⟩
  · simpa only [← map_neg, neg_sub] using
      (graphMem.mpr ((x.F.energy.power p).graph.neg_mem (graphMem.mp hy)) :
        Graph (x.F.energy.power p) (-D (U (x.F.free t v) - x.F.free t (U v))) (-y))
  · simpa only [norm_neg, τ, abs_div, abs_neg, abs_of_pos c.quantum] using hn

end QG.Scalar.Fields
