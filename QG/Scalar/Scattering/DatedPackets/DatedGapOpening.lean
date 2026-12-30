import QG.Scalar.Scattering.DatedPackets.DatedGapSingle
import QG.Scalar.Scattering.Products.SingleRange
import QG.Scalar.Fields.Returns.Gap.RareReturnBareIdentification
import QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrefix
import QG.Scalar.Fields.Returns.Gap.RareReturnGapSector

/-! The sum of the scheduled colour columns on an annular scalar single. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields
open private cutDyad from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private colourPrefix from QG.Scalar.Fields.Returns.Gap.RareReturnGapColourSum
open private gapFirstColumn_lab_annular from QG.Scalar.Fields.Returns.Gap.RareReturnGapFirstColumn
open private isScalarSingleWave from QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleBose
open private scalarOnly_lab from QG.Scalar.Fields.Returns.Gap.RareReturnBareIdentification
open private orderedRaise_apply from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedColumns
open private single_wave_others from QG.Scalar.Scattering.Products.SingleRange

private theorem datedGap_colourBlockPrefix (c : Constants) (W : Canonical.RadialDelay.Windows)
    (j₀ d : ℕ) (i : Fin 2) (M : ℕ) :
    wickVertexDyadic_colourBlockPrefix d i M =
      colourPrefix (datedGapCut c W j₀ d) i.val (M^2 - d) := by
  ext n
  rw [wickVertexDyadic_mem_colourBlockPrefix, colourPrefix, Finset.mem_filter,
    Finset.mem_range, Nat.sqrt_lt', rareReturn_gapColour]
  change (d + n < M^2 ∧ Nat.sqrt (d + n) % 2 = i.val) ↔
    (n < M^2 - d ∧ Nat.sqrt (n + d) % 2 = i.val)
  rw [Nat.add_comm n d]
  exact and_congr (by omega) Iff.rfl

/-- On a dilated annular scalar single, the sum of the two dated colour
columns, with their rotation phase, is a pure pair. After inverse dilation
its wave is the canonical opening for the registered gap filter. The lower
bound on the dilation is uniform over amplitudes on the fixed annulus. -/
theorem datedGap_opening {N : ℕ} {c : Constants} {w : SplittingWindows N c}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {C : WickVertexCubeFamily N}
    (h : QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w) (hd : 25 ≤ w.d)
    {x : Realized c} {S : Sectors x.H} (hF : x.F = S.fock c.hbar) (p : Packets x)
    {U : Fin 2 → ℕ → Op x.H} {Γ : Fin 2 → Spectrum x.H}
    (hU : ∀ i, w.DatedWindow C (QG.Scalar.Integration.RegisteredSplitting.ramp c) (QG.Scalar.Integration.RegisteredSplitting.profile c) S (U i))
    (hLimit : ∀ i, w.DatedLimit x S i (U i) (Γ i))
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∀ᶠ L : ℝ in atTop, ∀ g, Amplitude g → ScalarOnly g → inBand r R g →
      let v := p.single (L • dilate L g)
      let y := (-Complex.I / (c.hbar : ℂ)) •
        (datedColourApply (Γ 0) v + datedColourApply (Γ 1) v)
      orderedCount S 2 y = y ∧ S.wave 2 ((S.scaling L).symm y) =ᵐ[volume]
        rareReturn_openingPairSector c 0
          (rareGapFilter (lateShear c).cut (datedGapCut c W j₀ w.d) L) g := by
  have hDiv : Tendsto (fun L : ℝ => L / R) atTop atTop := tendsto_id.atTop_div_const hR
  have hColours := hDiv.eventually (eventually_all.mpr
    (fun i => datedGap_prefix h hd hF (hU i) (hLimit i)))
  filter_upwards [hColours, eventually_gt_atTop (0 : ℝ)] with L hPrefix hL g hg hs hb
  intro v y
  let f := L • dilate L g
  have hf : Amplitude f := line_valid (dilate_valid hL hg) L
  have hAnn : ∀ᵐ k ∂volume, g k sc ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R := by
    filter_upwards [hb] with k hk hs₀
    exact Classical.not_not.mp (fun hn => hs₀ (congrFun (hk hn) sc))
  have hLabAnn := gapFirstColumn_lab_annular hL hAnn
  have hWave : S.wave 1 v =ᵐ[volume] rareSingleSector f := by
    change (S.fock c.hbar).wave 1 (p.single f) =ᵐ[volume] oneBody f
    rw [← hF]
    exact single_wave p hf
  have hPure (n : ℕ) (hn : n ≠ 1) : S.wave n v =ᵐ[volume] 0 := by
    change (S.fock c.hbar).wave n (p.single f) =ᵐ[volume] 0
    rw [← hF]
    exact single_wave_others p hf n hn
  have hCount : orderedCount S 1 v = v := rareReturn_ordered_physical_pure S 1 hPure
  have hEval : MeasurePreserving (fun k : Shell 1 => k 0) volume volume :=
    volume_preserving_funUnique (Fin 1) Space3
  have hLabScalar := hEval.quasiMeasurePreserving.ae (scalarOnly_lab hs hL)
  have hScalar : isScalarSingleWave (S.wave 1 v) := by
    filter_upwards [hWave, hLabScalar] with k hk hs' s hne
    rw [hk]
    change f (k 0) (s 0) = 0
    rcases he : s 0 with ⟨i, j⟩ | ⟨⟩
    · exact hs' i j
    · exact (hne he).elim
  have hEnergy : boundedEnergy x (c.hbar * (1 / (L / R))) v := by
    rw [one_div_div]
    refine (boundedEnergy_iff _ v).mpr fun n => ?_
    by_cases hn : n = 1
    · subst n
      filter_upwards [single_wave p hf, hLabScalar,
        hEval.quasiMeasurePreserving.ae hLabAnn] with k hk hs' hAnn' hHigh
      rw [freeTotal_time, Fin.sum_univ_one] at hHigh
      have hUpper : R / L < ‖k 0‖ := (mul_lt_mul_iff_right₀ c.quantum).mp hHigh
      rw [hk]
      funext s
      change f (k 0) (s 0) = 0
      rcases s 0 with ⟨i, j⟩ | ⟨⟩
      · exact hs' i j
      · exact Classical.not_not.mp (fun hnz => (not_lt_of_ge (hAnn' hnz).2) hUpper)
    · exact (single_wave_others p hf n hn).mono fun _ hk _ => hk
  let cut := (lateShear c).cut
  let D := datedGapCut c W j₀ w.d
  let P (i : Fin 2) (M : ℕ) := rareReturn_ordered_physicalOpening S c cut D
    (wickVertexDyadic_colourBlockPrefix w.d i M) v
  have hTColour (i : Fin 2) : Tendsto (P i) atTop
      (𝓝 ((-Complex.I / (c.hbar : ℂ)) • datedColourApply (Γ i) v)) := by
    change Tendsto (fun M => rareReturn_ordered_physicalOpening S c (lateShear c).cut
      (datedGapCut c W j₀ w.d) (wickVertexDyadic_colourBlockPrefix w.d i M) v) atTop _
    simp only [rareReturn_ordered_physicalOpening, sum_apply]
    exact hPrefix i v hCount hScalar hEnergy
  have hT : Tendsto (fun M => P 0 M + P 1 M) atTop (𝓝 y) := by
    dsimp only [y]
    rw [smul_add]
    exact (hTColour 0).add (hTColour 1)
  have hDyad : Tendsto (fun M : ℕ => (2 : ℝ) ^ (M^2)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
  have hBoundary : ∀ᶠ M : ℕ in atTop, L / r ≤ cutDyad D.first (M^2 - w.d) := by
    filter_upwards [hDyad.eventually (eventually_ge_atTop (L / r)), eventually_ge_atTop w.d]
      with M hM hdM
    have hMd : w.d ≤ M^2 := hdM.trans (by simpa only [pow_two] using Nat.le_mul_self M)
    change L / r ≤ (2 : ℝ) ^ (M^2 - w.d + w.d)
    rwa [Nat.sub_add_cancel hMd]
  obtain ⟨q, hQ, hQ₀⟩ := rareReturn_exists_gap_opening S c cut D hL hr hR hg hAnn
  have hRaise (i : Fin 2) (M : ℕ) :
      rareReturn_orderedRaise S 1
        (rareReturn_ordered_physicalOpening S c cut D (colourPrefix D i.val (M^2 - w.d))) v =
      P i M := by
    rw [orderedRaise_apply, rareReturn_ordered_physical_pure S 1 hPure]
    change _ = rareReturn_ordered_physicalOpening S c cut D
      (wickVertexDyadic_colourBlockPrefix w.d i M) v
    rw [datedGap_colourBlockPrefix c W j₀ w.d i M]
    exact rareReturn_ordered_physical_pure S 2 fun _ hn =>
      rareReturn_ordered_physicalOpening_pure S c cut D _ v hn
  have hStable : (fun M => P 0 M + P 1 M) =ᶠ[atTop] fun _ => S.scaling L q := by
    filter_upwards [hBoundary] with M hM
    have hPhysical := rareReturn_gapNonlinear_prefix_eq S c cut D hL hr hR hAnn (M^2 - w.d)
      hM hWave hPure hQ hQ₀
    dsimp only at hPhysical
    rw [← hRaise 0 M, ← hRaise 1 M]
    exact (S.scaling L).symm_apply_eq.mp hPhysical
  have hy : y = S.scaling L q := tendsto_nhds_unique_of_eventuallyEq hT tendsto_const_nhds hStable
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hM⟩ := hStable.exists
    change P 0 M + P 1 M = S.scaling L q at hM
    have hPair (i : Fin 2) : orderedCount S 2 (P i M) = P i M :=
      rareReturn_ordered_physical_pure S 2 fun _ hn =>
        rareReturn_ordered_physicalOpening_pure S c cut D _ v hn
    rw [hy, ← hM, map_add, hPair 0, hPair 1]
  · rw [hy, LinearIsometryEquiv.symm_apply_apply]
    exact hQ

end QG.Scalar.Scattering
