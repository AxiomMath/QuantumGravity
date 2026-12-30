import QG.Scalar.Fields.Returns.Closing.RareReturnRegisteredGeneratorCore
import QG.Scalar.Fields.Returns.Gap.RareReturnGapColumn
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitLocalRate

/-! The exact opening jet in the fixed laboratory band of the registered wait. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Scattering
open private undilate_free from QG.Scalar.Fields.Returns.Closing.RareReturnWord
open private incident_cap_of_wave from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitLocalRate
open private shell_mul_energyCut_zero from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellCompression
open private radial_shear_ceiling_subpower from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialOpening

variable {c : Constants} {x : Realized c} {A₀ : ℕ → Op x.H} {a ζ : ℝ}

/-- The actual derivative of the first kick is confined to the
closed physical energy cap once both of its occupations fit there. -/
theorem rareReturn_closing_opening_energy_cap {factors : Factors x}
    (hAssigned : Assigned x factors) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B)
    {δ M L d : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hL : 0 < L)
    {g : Amp} (hg : Amplitude g)
    (hBand : ∀ k, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → g k = 0)
    {opening : x.H.E}
    (hOpening : HasDerivAt (fun b : ℝ => A.W S B ((b : ℂ) • g) S.vac) opening 0)
    (hEdge : 2 * (c.hbar * (2*(1+M)*rareReturn_annularLog δ L/L)) ≤ d) :
    x.F.energy.P (Iic d) opening = opening := by
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  apply incident_cap_of_wave
  intro n
  rw [hF]
  by_cases hn : n ≤ 2
  · let R := 2*(1+M)*rareReturn_annularLog δ L/L
    have hLog : 0 < rareReturn_annularLog δ L := zero_lt_one.trans_le (le_max_left _ _)
    have hR : 0 ≤ R := by dsimp only [R]; positivity
    filter_upwards [(rareReturn_closing_incident_annulus A S B hδ hM hL hg hBand hOpening 0).1 n]
      with k hk hTotal
    apply hk
    by_contra! hEach
    have hSum : (freeTotal c.hbar k).1 ≤ (n : ℝ) * (c.hbar * R) := by
      rw [freeTotal_time]
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
          mul_le_mul_of_nonneg_left (hEach j).2 c.quantum.le)
    exact (not_le_of_gt hTotal) (hSum.trans
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (mul_nonneg c.quantum.le hR)).trans hEdge))
  · exact (rareReturn_closing_incident_opening_occupations hAssigned w A S B hx hg hOpening n
      (by omega) (by omega)).mono (fun _ hk _ => hk)

private theorem opening_band_edge_eventually {δ M d : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (hd : 0 < d) :
    ∀ᶠ L : ℝ in atTop, 2 * (c.hbar * (2*(1+M)*rareReturn_annularLog δ L/L)) ≤ d := by
  let K := 2*c.hbar*(2*(1+M))
  have hK : 0 ≤ K := by dsimp only [K]; positivity [c.quantum.le]
  have hlog₁ (L : ℝ) : 1 ≤ rareReturn_annularLog δ L := le_max_left _ _
  have hLog : subpower atTop id (rareReturn_annularLog δ) 0 := by
    simpa only [one_mul, max_eq_right (hlog₁ _)] using
      (radial_shear_ceiling_subpower (B := 1) (by norm_num) hδ)
  have hGrow : Tendsto (fun L : ℝ => L^(1/2 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hLog (1/2) (by norm_num),
    hGrow.eventually_ge_atTop (K/d)] with L hL hLog hSize
  have hLog₀ : 0 ≤ rareReturn_annularLog δ L := zero_le_one.trans (hlog₁ _)
  simp only [id_eq, zero_add, abs_of_nonneg hLog₀] at hLog
  have h₂ : K ≤ d * L^(1/2 : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hd).mp hSize
  have hSq : L^(1/2 : ℝ)*L^(1/2 : ℝ) = L := by rw [← Real.rpow_add hL]; norm_num
  rw [show 2*(c.hbar*(2*(1+M)*rareReturn_annularLog δ L/L)) =
    K*rareReturn_annularLog δ L/L by dsimp only [K]; ring]
  apply (div_le_iff₀ hL).mpr
  calc
    _ ≤ K*L^(1/2 : ℝ) := mul_le_mul_of_nonneg_left hLog hK
    _ ≤ d*(L^(1/2 : ℝ)*L^(1/2 : ℝ)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hL.le _)
    _ = d*L := by rw [hSq]

private theorem opening_fitted_graph_low
    (D : TrialShellBounds x.F.energy A₀ a ζ)
    (hRead₁ : ∀ v : x.H.E,
      let P := x.F.energy.P (Iic (1 : ℝ))
      Graph x.D.energy.operator (x.J (P v))
        (x.J ((coarseFreeEnergy x 2 + D.compression 64) (P v))))
    {d : ℝ} (hd₁ : d ≤ 1) (hd : d < a/2) {u y : x.H.E}
    (hu : x.F.energy.P (Iic d) u = u) (hy : Graph x.F.energy.operator u y) :
    Graph x.D.energy.operator (x.J u) (x.J y) := by
  let E := x.F.energy
  change E.P (Iic d) u = u at hu
  have hAbsorb {I : Set ℝ} (hI : MeasurableSet I) (hSub : Iic d ⊆ I) : E.P I u = u := by
    have hEq : E.P I * E.P (Iic d) = E.P (Iic d) := by
      rw [← E.inter _ _ hI measurableSet_Iic, inter_eq_right.mpr hSub]
    simpa only [mul_apply_eq_comp, hu] using DFunLike.congr_fun hEq u
  have hOne : E.P (Iic (1 : ℝ)) u = u := hAbsorb measurableSet_Iic (Iic_subset_Iic.mpr hd₁)
  have hFour : E.P (Iio (2*(2 : ℝ))) u = u := hAbsorb measurableSet_Iio
    (fun e he => (show e ≤ d from he).trans_lt (hd₁.trans_lt (by norm_num)))
  obtain ⟨hFree, hC⟩ := shellSecondTrialColumns x D (by norm_num : (0 : ℝ) < 2) u hFour
  have hZero (j : ℕ) : A₀ j u = 0 := by
    have hPow : (1 : ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    have hed : d < a*(2 : ℝ)^j/2 := hd.trans_le (by
      have hm := mul_le_mul_of_nonneg_left hPow D.scale_pos.le
      linarith only [hm])
    have h := DFunLike.congr_fun (shell_mul_energyCut_zero D hed) u
    change A₀ j (E.P (Iic d) u) = 0 at h
    rwa [hu] at h
  have hCompression : D.compression 64 u = 0 := by
    rw [show (64 : ℝ) = 32*2 by norm_num, hC]
    change (∑' j, A₀ j u) = 0
    simp only [hZero, tsum_zero]
  have hRead := hRead₁ u
  dsimp only at hRead
  rwa [hOne, add_apply, hCompression, add_zero, graphUnique hFree hy] at hRead

private theorem opening_cut_free_commutes (d t : ℝ) (v : x.H.E) :
    x.F.energy.P (Iic d) (x.F.free t v) = x.F.free t (x.F.energy.P (Iic d) v) := by
  let E := x.F.energy
  change E.P (Iic d) (E.bounded (forward c.hbar t) v) =
    E.bounded (forward c.hbar t) (E.P (Iic d) v)
  rw [← boundedInd E measurableSet_Iic, boundedMul E (indBB measurableSet_Iic) (forwardBB c.hbar t),
    mul_comm (ind (Iic d)), boundedMul E (forwardBB c.hbar t) (indBB measurableSet_Iic)]

private theorem opening_fitted_free_low
    (D : TrialShellBounds x.F.energy A₀ a ζ)
    (hRead₁ : ∀ v : x.H.E,
      let P := x.F.energy.P (Iic (1 : ℝ))
      Graph x.D.energy.operator (x.J (P v))
        (x.J ((coarseFreeEnergy x 2 + D.compression 64) (P v))))
    {d : ℝ} (hd₁ : d ≤ 1) (hd : d < a/2) {u : x.H.E}
    (hu : x.F.energy.P (Iic d) u = u) (t : ℝ) :
    let U := x.J.trans x.energyMap
    x.F.free t (U u) = U (x.F.free t u) := by
  intro U
  let E := x.F.energy
  let P := E.P (Iic d)
  let Q := unitaryOp U * P
  have hProj (v : x.H.E) : P (P v) = P v := by
    have he : P*P = P := by
      dsimp only [P]
      rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
    exact DFunLike.congr_fun he v
  have hG (v w : x.H.E) (hv : Graph E.operator v w) :
      Graph E.operator (Q v) ((1 : ℝ) • Q w) := by
    rw [one_smul]
    change Graph E.operator (U (P v)) (U (P w))
    exact (rareReturn_registered_cut_graph_iff _ _).mp
      (opening_fitted_graph_low D hRead₁ hd₁ hd (hProj v)
        (projectionGraph measurableSet_Iic freqMeas hv))
  have h := stone_group_intertwines (movingOrderedFreeGroup_stone E) (movingOrderedFreeGroup_stone E)
    Q 1 hG (-t/c.hbar) u
  have hTime (v : x.H.E) : (movingOrderedFreeGroup E).U (-t/c.hbar) v = x.F.free t v := by
    rw [show E = x.F.energy from rfl, movingOrderedFreeGroup_physical c.quantum,
      show -(-t/c.hbar)*c.hbar = t by field_simp [c.quantum.ne']]
  simp only [one_mul, hTime] at h
  change U (P (x.F.free t u)) = x.F.free t (U (P u)) at h
  change U (x.F.energy.P (Iic d) (x.F.free t u)) =
    x.F.free t (U (x.F.energy.P (Iic d) u)) at h
  rwa [opening_cut_free_commutes, hu, eq_comm] at h

/-- The opening-jet correction of the actual registered closing word has
zero price in every comoving energy graph. One bounded-cut generator
readback is sufficient, and the onset is uniform in both signed wait dates,
the rescaled annular label, and the exact opening derivative. -/
theorem rareReturn_closing_opening_registered_wait_zero {factors : Factors x}
    (hAssigned : Assigned x factors) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (D : TrialShellBounds x.F.energy A₀ a ζ)
    (hRead₁ : ∀ v : x.H.E,
      let P := x.F.energy.P (Iic (1 : ℝ))
      Graph x.D.energy.operator (x.J (P v))
        (x.J ((coarseFreeEnergy x 2 + D.compression 64) (P v))))
    {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∀ᶠ L : ℝ in atTop, ∀ (B : WhiteBasis) (_hx : x.θ.boundary = A.boundary S B)
      {g : Amp}, Amplitude g →
      (∀ k, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → g k = 0) →
      ∀ {opening : x.H.E},
        HasDerivAt (fun b : ℝ => A.W S B ((b : ℂ) • g) S.vac) opening 0 →
        ∀ t : ℝ,
          let U := x.J.trans x.energyMap
          let Δ := (x.F.scaling L).symm (x.F.free t (U opening) - U (x.F.free t opening))
          let u := x.F.free t opening
          Graph x.D.energy.operator (x.J u) (x.J (coarseFreeEnergy x 2 u)) ∧
            Δ = 0 ∧ ∀ p : ℝ, x.F.energy.graphBound p Δ 0 := by
  let d := min 1 (a/4)
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hd₀ : 0 < d := lt_min zero_lt_one (by positivity [D.scale_pos])
  have hd : d < a/2 := (min_le_right _ _).trans_lt (by linarith [D.scale_pos])
  filter_upwards [opening_band_edge_eventually (c := c) hδ hM hd₀, eventually_gt_atTop (0 : ℝ)]
    with L hEdge hL B hx g hg hBand opening hOpening t U Δ u
  have hCap := rareReturn_closing_opening_energy_cap hAssigned w A S B hx
    hδ hM hL hg hBand hOpening hEdge
  have hFree := opening_fitted_free_low D hRead₁ hd₁ hd hCap t
  have hΔ : Δ = 0 := by dsimp only [Δ]; rw [hFree, sub_self, map_zero]
  refine ⟨?_, hΔ, fun p => ?_⟩
  · have hCap' : x.F.energy.P (Iic d) u = u := by
      dsimp only [u]
      rw [opening_cut_free_commutes, hCap]
    have h64 : x.F.energy.P (Iic (64 : ℝ)) u = u := by
      have hsub : Iic d ⊆ Iic (64 : ℝ) := Iic_subset_Iic.mpr (hd₁.trans (by norm_num))
      have hEq : x.F.energy.P (Iic (64 : ℝ)) * x.F.energy.P (Iic d) = x.F.energy.P (Iic d) := by
        rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_eq_right.mpr hsub]
      simpa only [mul_apply_eq_comp, hCap'] using DFunLike.congr_fun hEq u
    have hG := coarseFreeEnergy_graph x (by norm_num : (0 : ℝ) < 2) u
    norm_num only at hG
    rw [h64] at hG
    exact opening_fitted_graph_low D hRead₁ hd₁ hd hCap' hG
  · rw [hΔ]
    exact ⟨0, graphMem.mpr (x.F.energy.power p).graph.zero_mem, by simp⟩

/-- If the single is below the first fitted shell, exact readback on
the unit laboratory cut forces the two signed installed single defects
of the original closing pulse to cancel on the full Fock space. -/
theorem rareReturn_closing_gap_single_defects_zero_on_fitted_cut
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (D : TrialShellBounds x.F.energy A₀ a ζ)
    (hRead₁ : ∀ v : x.H.E,
      let P := x.F.energy.P (Iic (1 : ℝ))
      Graph x.D.energy.operator (x.J (P v))
        (x.J ((coarseFreeEnergy x 2 + D.compression 64) (P v))))
    {L δ M d : ℝ} (hL : 0 < L) (hd₁ : d ≤ 1) (hd : d < a/2) (T : ℝ)
    {g : Amp} (hg : Amplitude g)
    (hBand : ∀ k, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → g k = 0)
    (hEdge : c.hbar * (M/L) ≤ d) {a₁ a₂ : x.H.E}
    (h₁ : S.wave 1 a₁ =ᵐ[volume] rareSingleSector g)
    (h₂ : S.wave 1 a₂ =ᵐ[volume] rareSingleSector (-freeFlight (L*T) g))
    (h₁₀ : ∀ n, n ≠ 1 → S.wave n a₁ =ᵐ[volume] 0)
    (h₂₀ : ∀ n, n ≠ 1 → S.wave n a₂ =ᵐ[volume] 0) :
    rareReturn_twoKickMapDefect x L T a₁ a₂ = 0 := by
  have hCap : x.F.energy.P (Iic d) a₁ = a₁ := by
    apply incident_cap_of_wave
    intro n
    rw [hF]
    by_cases hn : n = 1
    · subst n
      filter_upwards [h₁] with k hk hTotal
      change S.wave 1 a₁ k = 0
      rw [hk]
      rw [freeTotal_time, Fin.sum_univ_one] at hTotal
      have hM : M/L < ‖k 0‖ := by
        by_contra! he
        exact hTotal.not_ge ((mul_le_mul_of_nonneg_left he c.quantum.le).trans hEdge)
      funext i
      exact congrFun (hBand (k 0) (fun h => hM.not_ge h.2)) (i 0)
    · exact (h₁₀ n hn).mono (fun _ hk _ => hk)
  have hCancel : x.F.free (L*T) a₁ + a₂ = 0 := by
    rw [hF]
    exact rareReturn_single_cancel S c.quantum (L*T) hg h₁ h₂ h₁₀ h₂₀
  have hSign : a₂ = -x.F.free (L*T) a₁ := eq_neg_of_add_eq_zero_right hCancel
  let U := x.J.trans x.energyMap
  let Θ := (x.F.scaling L).symm
  let F := x.F.free (L*T)
  have hFree : F (U a₁) = U (F a₁) := opening_fitted_free_low D hRead₁ hd₁ hd hCap (L*T)
  rw [rareReturn_twoKickMapDefect, rareReturn_mapDefect, ← undilate_free S hF hL]
  change Θ (F (U a₁-a₁)) + Θ (U a₂-a₂) = 0
  rw [← map_add, hSign, map_sub, map_neg, hFree]
  rw [show U (F a₁) - F a₁ + (-U (F a₁) - -F a₁) = 0 by abel, map_zero]

/-- At Hilbert graph order the prescribed splitting column can coexist
with the free-cut cancellation only if its norm is within the whole
single-column error allowance. -/
theorem rareReturn_gap_single_price_forces_small_gap_of_zero {L T M : ℝ}
    (S : Sectors x.H) (d : History) (cut : RareGapCut) {a₁ a₂ : x.H.E}
    (hZero : rareReturn_twoKickMapDefect x L T a₁ a₂ = 0)
    (hGap : RareReturnGapColumnEstimate x S d cut L T 0 M a₁ a₂) :
    ∃ vG : x.H.E,
      (S.wave 2 vG =ᵐ[volume] filteredRarePairSector c d 0
        (rareGapFilter x.θ.boundary.cut.cut cut L)) ∧
      (∀ n, n ≠ 2 → S.wave n vG =ᵐ[volume] 0) ∧ ‖vG‖ ≤ M/L := by
  obtain ⟨vG, hG, hG₀, y, hy, hyN⟩ := hGap
  rw [powerZero, hZero, zero_sub] at hy
  refine ⟨vG, hG, hG₀, ?_⟩
  rwa [← hy, norm_neg] at hyN

end QG.Scalar.Fields
