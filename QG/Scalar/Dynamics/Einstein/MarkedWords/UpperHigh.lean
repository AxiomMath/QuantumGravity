import QG.Scalar.Fields.Probes.Moments.ResponsePhysicalCoverage
import QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
import QG.Scalar.Dynamics.Einstein.MarkedWords.UpperMixed

/-! The exact upper signed wait from its low part and both high spectral contributions. -/

noncomputable section

namespace QG.Scalar.Fields

open Set ScalarModel Boson Recognition QG.Spectral QG.Canonical QG.Scalar.Scattering
open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds
open private ResponseCutMixedBound.add from QG.Scalar.Fields.Probes.Moments.ResponseRegisteredSlopeWord
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private reached_wait_capped_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
open private closing_apply_graphControl from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
open private graph_sub from QG.Scalar.Scattering.Radial.RadialTranslateComposition

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- The retained and uncovered high vectors, together with the norm of the
entrance, price the exact upper signed wait at a fixed ordinary cutoff. -/
theorem response_upper_high (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {p : Packets x} {collision : CollisionData} {f : Factors x} (h : Assigned x f)
    (R : RadialProduct.Data p collision f) (hEnd : R.EndGraphBounds false) {A : ℝ} (hA : 0 ≤ A) :
    ∃ D ≥ (0 : ℝ), ∀ (C R₀ : ℝ) (patch : SpinShellObservable (ResponseRetainedRow → Prop))
      (order : ResponseRetainedRow ≃ ℕ) (t : ℝ) (u : x.H.E) {M : ℝ},
      let T := x.J.trans x.energyMap
      let W := T.symm.trans (response_wait_without_lower R t)
      let v := x.energyMap u
      let retained := responseRetainedVector S C R₀ patch A order v
      let high := responseUncoveredVector S C R₀ patch A v
      ‖u‖ ≤ M → ResponseCutMixedBound x S (x.J (W high)) M →
      ResponseCutMixedBound x S (x.J (∑' i, W (retained i))) M →
      ResponseCutMixedBound x S (x.J (response_wait_without_lower R t (x.J.symm u))) (D*M) := by
  let E := x.F.energy
  let B := 1 + Real.sqrt ((max 1 ((2 : ℝ) ^ (8 / 15 : ℝ) / c.hbar)) ^ (2 : ℕ))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨q, K, hq, hK, hInverse⟩ := h.2.2.2.2 1 zero_le_one
  have hComparison : ∃ J > (0 : ℝ), ∀ (t : ℝ) (w : x.H.E), E.graphBound 1
      (x.J.symm (x.wait t (x.J w)) - response_wait_without_lower R t w) (J * ‖w‖) := by
    have hFree (t : ℝ) (w : x.H.E) : lowerClock_freeUnitary x t w = x.F.free t w := rfl
    simpa only [E, response_wait_without_lower, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_trans, hFree] using
        response_assigned_wait_lower_difference_of_end_graphs h R hEnd (a := 1) zero_le_one
  obtain ⟨J, hJ, hLower⟩ := hComparison
  let F := K * (1+A)^q
  have hF₀ : 0 ≤ F := mul_nonneg hK.le (Real.rpow_nonneg (by positivity) _)
  refine ⟨B * (F+J) + 2, by positivity, ?_⟩
  intro C R₀ patch order t u M T W v retained high hu hHigh hRetained
  let low := E.P (Iic A) v
  have hLowCap : E.P (Iic A) low = low := by
    have hId := E.inter (Iic A) (Iic A) measurableSet_Iic measurableSet_Iic
    rw [inter_self] at hId
    exact DFunLike.congr_fun hId.symm v
  have hLowNorm : ‖low‖ ≤ M := by
    have hNorm := response_projection_contract E (measurableSet_Iic (a := A)) v
    exact (hNorm.trans_eq (x.energyMap.norm_map u)).trans hu
  obtain ⟨a, ha, haN⟩ := reached_wait_capped_power E
    (freeOrbit x.F c.quantum).positive hA hq hLowCap
  obtain ⟨hFree, hFreeN⟩ := response_free_energyGraph q t ha
  obtain ⟨d, hd, hdN⟩ := closing_apply_graphControl hInverse hFree
  rw [hFreeN] at hdN
  have hFullLow : x.J.symm (x.wait t (x.J (T.symm low))) = T.symm (x.F.free t low) := by
    rw [response_cut_wait_spectral, ← show T = x.J.trans x.energyMap from rfl, T.apply_symm_apply]
  obtain ⟨e, he, heN⟩ := hLower t (T.symm low)
  rw [hFullLow] at he
  rw [T.symm.norm_map] at heN
  have hd' : Graph (E.power 1) (T.symm (x.F.free t low)) d := hd
  have he' : Graph (E.power 1) (T.symm (x.F.free t low) - W low) e := he
  have hFirst : Graph ((S.fock c.hbar).energy.power 1) (W low) (d - e) := by
    rw [← hF]
    simpa only [sub_sub_cancel] using graph_sub (x := x) hd' he'
  have hFirstNorm : ‖d - e‖ ≤ (F+J) * M := by
    calc
      _ ≤ ‖d‖ + ‖e‖ := norm_sub_le _ _
      _ ≤ F * ‖low‖ + J * ‖low‖ :=
        add_le_add ((hdN.trans (mul_le_mul_of_nonneg_left haN hK.le)).trans_eq
          (mul_assoc _ _ _).symm) heN
      _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_left hLowNorm (add_nonneg hF₀ hJ.le)
  obtain ⟨z, hz, hzN⟩ := powerMono (S.energyScale c.quantum).nonnegative
    (show (1/2 : ℝ) ≤ 1 by norm_num) hFirst
  obtain ⟨y, hy, hyN⟩ := response_momentGraph_of_energy S c.quantum 2
    (v := W low) (y := d - e) (by norm_num; exact hFirst)
  have hLow : ResponseCutMixedBound x S (x.J (W low)) (B * (F+J) * M) := by
    refine ⟨z, y, by simpa only [x.J.symm_apply_apply] using hz,
      by simpa only [x.J.symm_apply_apply] using hy, ?_⟩
    have hBoth : ‖z‖ + ‖y‖ ≤ B * ‖d - e‖ := by
      simpa only [B, add_mul, one_mul] using add_le_add hzN hyN
    exact (hBoth.trans (mul_le_mul_of_nonneg_left hFirstNorm hB)).trans_eq (mul_assoc _ _ _).symm
  have hRows : HasSum (fun i => W (retained i)) (W (E.P (Ioi A) v - high)) :=
    (responseRetained_high_split S C R₀ patch A order hF v).map W W.continuous
  have hPartition : low + E.P (Ioi A) v = v := by
    simpa only [compl_Iic] using response_projection_complement (x := x) (Iic A) measurableSet_Iic v
  have hEntry : T.symm v = x.J.symm u := by
    simp only [T, v, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply]
  have hExact : response_wait_without_lower R t (x.J.symm u) =
      W low + W high + ∑' i, W (retained i) := by
    calc
      _ = W v := by rw [← hEntry]; rfl
      _ = W low + W (E.P (Ioi A) v) := by rw [← map_add, hPartition]
      _ = _ := by rw [hRows.tsum_eq, map_sub]; abel
  rw [hExact, map_add, map_add]
  convert ResponseCutMixedBound.add (ResponseCutMixedBound.add hLow hHigh) hRetained using 1
  ring

end QG.Scalar.Fields
