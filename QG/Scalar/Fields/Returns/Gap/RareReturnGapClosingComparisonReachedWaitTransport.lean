import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonSource

/-! Weighted signed Duhamel after a fixed endpoint transport. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private response_stone_group response_stone_continuous response_moving_clock_deriv
  from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
open private response_uniform_cuts_graph from QG.Scalar.Fields.Probes.Moments.ResponseWeightedClockComparison
open private orbit_graph group_zero from QG.Boson.Propagation

variable {c : Constants} {x : Realized c}

private theorem reached_wait_graph_endpoint (P : Spectrum x.H) (p τ : ℝ)
    {Z : ℝ → x.H.E} {M : ℝ} (hM : 0 ≤ M)
    (hDeriv : ∀ σ ∈ Icc (0 : ℝ) 1, ∃ r,
      HasDerivAt Z (τ • (Complex.I • r)) σ ∧ P.graphBound p r M) :
    P.graphBound p (Z 1 - Z 0) (|τ| * M) := by
  apply response_uniform_cuts_graph P (powerMeas p) _ (mul_nonneg (abs_nonneg _) hM)
  intro n
  let B := P.bounded (cut (powerSymbol p) n)
  have hB (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) : ∃ r,
      HasDerivAt (fun u => B (Z u)) r σ ∧ ‖r‖ ≤ |τ| * M := by
    obtain ⟨r, hd, y, hy, hn⟩ := hDeriv σ hσ
    have hCut : ‖B r‖ ≤ M := by
      dsimp only [B]
      rw [(graphBandIff P (powerMeas p)).mp hy n, ← boundedInd P (bandMeas (powerMeas p) n)]
      have hNorm : ‖P.bounded (ind (band (powerSymbol p) n))‖ ≤ 1 :=
        boundedNorm _ (indBB (bandMeas (powerMeas p) n)) zero_le_one (fun e => by
          by_cases he : e ∈ band (powerSymbol p) n <;> simp [ind, he])
      exact ((P.bounded _).le_of_opNorm_le hNorm y).trans (by simpa only [one_mul] using hn)
    refine ⟨B (τ • (Complex.I • r)), (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt σ hd, ?_⟩
    rw [map_real_smul B B.continuous, map_smul, norm_smul, Real.norm_eq_abs, norm_smul,
      Complex.norm_I, one_mul]
    exact mul_le_mul_of_nonneg_left hCut (abs_nonneg _)
  rw [show P.bounded (cut (powerSymbol p) n) (Z 1 - Z 0) = B (Z 1) - B (Z 0) from map_sub B _ _]
  exact norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f' := deriv (fun u => B (Z u)))
    (fun σ hσ => (hB σ hσ).choose_spec.1.deriv ▸ (hB σ hσ).choose_spec.1.hasDerivWithinAt)
    (fun σ hσ => by
      obtain ⟨r, hd, hn⟩ := hB σ (Ico_subset_Icc_self hσ)
      rwa [hd.deriv])

/-- Subtract the primitive and apply a fixed endpoint map before testing the
energy graph. The endpoint map need only be bounded in Hilbert norm. The
weighted input is the residual with that same map, at the original signed
remaining flight date. The maximal output graph follows from spectral cuts. -/
theorem rareReturn_closing_wait_transport_source (L t p : ℝ) {v v' : x.H.E}
    (hv : Graph x.F.energy.operator v v') (Q : Op x.H) {M : ℝ} (hM : 0 ≤ M)
    (source primitive : ℝ → x.H.E) :
    let U := x.J.trans x.energyMap
    let D := (x.F.scaling L).symm
    (∀ σ ∈ Icc (0 : ℝ) 1, HasDerivAt primitive ((-t / c.hbar) • (Complex.I • source σ)) σ) →
    (∀ σ ∈ Icc (0 : ℝ) 1, ∃ a : x.H.E,
      Graph x.F.energy.operator (U (x.F.free (t*σ) v)) a ∧
      x.F.energy.graphBound p
        (Q (D (x.F.free (t-t*σ) (a - U (x.F.free (t*σ) v'))) - source σ)) M) →
    x.F.energy.graphBound p
      (Q (D (x.F.free t (U v) - U (x.F.free t v)) - (primitive 1 - primitive 0)))
      (|t| / c.hbar * M) := by
  intro U D hPrim hGap
  let τ := -t / c.hbar
  let W (a : ℝ) := unitaryPhase x.F.energy (waveBB a)
    (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])
  have hW : Stone x.F.energy W := stoneOfGroup _ fun _ _ => rfl
  have hFlight (a : ℝ) (u : x.H.E) : W a u = x.F.free (-c.hbar * a) u := by
    change x.F.energy.bounded (wave a) u = x.F.energy.bounded (forward c.hbar (-c.hbar * a)) u
    rw [waveForward c.quantum]
    congr 2
    field_simp [c.quantum.ne']
  have hTime (σ : ℝ) : -c.hbar * (τ*σ) = t*σ := by dsimp only [τ]; field_simp [c.quantum.ne']
  have hEnd : -c.hbar * τ = t := by simpa only [mul_one] using hTime 1
  have hRest (σ : ℝ) : -c.hbar * (τ - τ*σ) = t-t*σ := by rw [mul_sub, hEnd, hTime]
  let F (σ : ℝ) := W (τ-τ*σ) (U (W (τ*σ) v))
  let Z (σ : ℝ) := Q (-D (F σ) - primitive σ)
  have hDeriv (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) : ∃ r,
      HasDerivAt Z (τ • (Complex.I • r)) σ ∧ x.F.energy.graphBound p r M := by
    obtain ⟨a, ha, hNorm⟩ := hGap σ hσ
    have ha' : Graph x.F.energy.operator (U (W (τ*σ) v)) a := by rwa [hFlight, hTime]
    have hLin : HasDerivAt (fun q : ℝ => τ*q) τ σ := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id σ).const_mul τ
    have hInner := (orbit_graph hW (response_stone_group hW) hv (τ*σ)).1.scomp σ hLin
    have hOuter := (orbit_graph hW (response_stone_group hW) ha' (τ-τ*σ)).1.scomp σ (hLin.const_sub τ)
    have hCont (u : x.H.E) : ContinuousAt (fun q => W (τ-τ*q) u) σ :=
      ((response_stone_continuous hW u).comp (by fun_prop)).continuousAt
    have h := response_moving_clock_deriv (fun q => W (τ-τ*q)) hCont
      (Cutoffs.fixedDerivative (unitaryOp U) hInner) hOuter
    let e := W (τ-τ*σ) (a - U (W (τ*σ) v'))
    have hF : HasDerivAt F ((-τ) • (Complex.I • e)) σ := by
      change HasDerivAt F ((-τ) • (Complex.I • W (τ-τ*σ) a) +
        W (τ-τ*σ) (U (τ • (Complex.I • W (τ*σ) v')))) σ at h
      convert h using 1
      dsimp only [e]
      simp only [map_real_smul U U.continuous, map_real_smul (W _) (W _).continuous,
        map_smul, map_sub, smul_sub, neg_smul, sub_neg_eq_add]
    have hFixed := (Cutoffs.fixedDerivative (unitaryOp D) hF).neg.sub (hPrim σ hσ)
    have hZ := (Q.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt σ hFixed
    refine ⟨Q (D e - source σ), ?_, ?_⟩
    · change HasDerivAt Z (Q (-(D ((-τ) • (Complex.I • e))) -
        τ • (Complex.I • source σ))) σ at hZ
      convert hZ using 1
      simp only [neg_smul, map_neg, neg_neg, smul_sub, map_sub, map_smul,
        map_real_smul D D.continuous, map_real_smul Q Q.continuous]
    · simpa only [e, hFlight, hTime, hRest] using hNorm
  have hEndpoint : Z 1 - Z 0 =
      Q (D (x.F.free t (U v) - U (x.F.free t v)) - (primitive 1 - primitive 0)) := by
    simp only [Z, F, mul_one, mul_zero, sub_self, sub_zero,
      group_zero (response_stone_group hW), hFlight τ, hEnd, map_sub, map_neg]
    abel
  have hAbs : |τ| = |t| / c.hbar := by simp only [τ, abs_div, abs_neg, abs_of_pos c.quantum]
  rw [← hEndpoint, ← hAbs]
  exact reached_wait_graph_endpoint x.F.energy p τ hM hDeriv

end QG.Scalar.Fields
