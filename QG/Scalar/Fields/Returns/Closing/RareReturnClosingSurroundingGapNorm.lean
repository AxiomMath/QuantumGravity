import QG.Scalar.Fields.Returns.Closing.RareReturnClosingSurroundingCore

/-! The literal gap column and its Hilbert norm on the scheduled prefix. -/

noncomputable section
open Set Filter MeasureTheory

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition
open private physicalMixedOrdered physicalPairInsert from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalOpening
open private physicalOpening_laboratory_prefix from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrefix
open private gapFirstColumn_lab_annular from QG.Scalar.Fields.Returns.Gap.RareReturnGapFirstColumn
open private colourBlock_opening_sum from QG.Scalar.Fields.Returns.Closing.RareReturnClosingColourSource
open private orderedRaise_apply from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedColumns
open private incidentMeasure from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private spectator unitIncident_fst_preserving from QG.Scalar.Fields.Returns.Gap.RareReturnGapScalarDescendant
open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private gapWidth_pos from QG.Scalar.Fields.Returns.Gap.RareReturnGapShell
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private scheduledClosing_sqrt from QG.Scalar.Fields.Returns.Gap.RareReturnScheduledClosingRowPrices

variable {H : Hilbert}

/-- The retained gap vector is the sum of the two actual ordered raising
columns, evaluated on the amplified single. -/
def rareReturn_closingSurrounding_gap (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (d M : ℕ) (a : H.E) : H.E :=
  let P (i : Fin 2) := rareReturn_orderedRaise S 1
    (rareReturn_ordered_physicalOpening S c cut D (wickVertexDyadic_colourBlockPrefix d i M))
  P 0 a + P 1 a

private theorem closing_gap_eq_prefix (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) {d M : ℕ} (hM : d ≤ M^2)
    {a : H.E} (ha₀ : ∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0) :
    rareReturn_closingSurrounding_gap S c cut D d M a =
      rareReturn_ordered_physicalOpening S c cut D (Finset.range (M^2-d)) a := by
  unfold rareReturn_closingSurrounding_gap
  have ha := rareReturn_ordered_physical_pure S 1 ha₀
  have hP (P : Finset ℕ) : rareReturn_orderedRaise S 1
      (rareReturn_ordered_physicalOpening S c cut D P) a =
      rareReturn_ordered_physicalOpening S c cut D P a := by
    rw [orderedRaise_apply, ha]
    exact rareReturn_ordered_physical_pure S 2 fun _ hn =>
      rareReturn_ordered_physicalOpening_pure S c cut D P a hn
  simp only [hP]
  simpa only [Fin.sum_univ_two, add_apply] using
    congrArg (fun O : Op H => O a) (colourBlock_opening_sum S c cut D hM)

/-- The finite two-colour opening equals the laboratory gap kernel at
scale one on the original amplified input. -/
theorem rareReturn_closingSurrounding_gap_wave (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) {d M : ℕ} (hM : d ≤ M^2)
    {L r R : ℝ} (hL : 0 < L) (hr : 0 < r) (hR : 0 < R)
    (hCut : L/r ≤ cutDyad D.first (M^2-d))
    {f : Amp} (hAnn : ∀ᵐ k ∂volume, f k sc ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R)
    {a : H.E} (ha : S.wave 1 a =ᵐ[volume] rareSingleSector (L • dilate L f))
    (ha₀ : ∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0) :
    let g := rareReturn_closingSurrounding_gap S c cut D d M a
    (S.wave 2 g =ᵐ[volume] rareReturn_openingPairSector c 0 (rareGapFilter cut D 1) (L • dilate L f)) ∧
      ∀ n, n ≠ 2 → S.wave n g =ᵐ[volume] 0 := by
  dsimp only
  rw [closing_gap_eq_prefix S c cut D hM ha₀]
  exact ⟨physicalOpening_laboratory_prefix S c cut D hL hr hR
    (gapFirstColumn_lab_annular hL hAnn) _ hCut ha,
    fun _ hn => rareReturn_ordered_physicalOpening_pure S c cut D _ a hn⟩

private theorem closing_gap_shell_norm (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) {R : ℝ}, 0 ≤ R → ∀ u : H.E,
      (∀ᵐ x ∂incidentMeasure spectator, rareReturn_ordered_physicalSingleCoord S u x ≠ 0 →
        ‖x.1‖ ≤ R) →
      let w := gapStageWidth D (cutDyad D.first n)
      ‖rareReturn_ordered_physicalOpeningShell S c cut D n u‖ ≤
        ‖(Real.sqrt 2 : ℂ)‖ * (Fintype.card (Spins 2) : ℝ) *
          (Real.sqrt (C*w^5) * (4*w*R) * ‖rareReturn_ordered_physicalSingleCoord S u‖) := by
  classical
  obtain ⟨C, hC, hBound⟩ := rareReturn_ordered_mixed_on_radius spectator cut D c
  refine ⟨C, hC, ?_⟩
  intro n R hR u hu w
  let B := Real.sqrt (C*w^5) * (4*w*R) * ‖rareReturn_ordered_physicalSingleCoord S u‖
  have hB : 0 ≤ B := by unfold B; positivity [gapWidth_pos D (cutDyad D.first n)]
  have hRow (s : Spins 2) : ‖physicalMixedOrdered S c cut D n s u‖ ≤ B := by
    rcases h₀ : s 0 with ⟨i,j⟩ | a <;> rcases h₁ : s 1 with ⟨p,l⟩ | b
    · simpa only [physicalMixedOrdered, h₀, h₁, zero_apply, norm_zero] using hB
    · simpa only [physicalMixedOrdered, h₀, h₁, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map] using
        ((hBound n i j hR).1 (rareReturn_ordered_physicalSingleCoord S u) hu).1
    · simpa only [physicalMixedOrdered, h₀, h₁, zero_apply, norm_zero] using hB
    · simpa only [physicalMixedOrdered, h₀, h₁, zero_apply, norm_zero] using hB
  simp only [rareReturn_ordered_physicalOpeningShell, smul_apply, norm_smul,
    rareReturn_ordered_physicalLift, sum_apply, ContinuousLinearMap.comp_apply]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ s : Spins 2, B := by
      apply Finset.sum_le_sum
      intro s _
      apply le_trans ((spinCoord S 2 s).adjoint.le_opNorm _)
      have hAdj : ‖(spinCoord S 2 s).adjoint‖ ≤ 1 := by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact LinearMap.mkContinuous_norm_le _ zero_le_one _
      exact (mul_le_mul_of_nonneg_right hAdj (norm_nonneg _)).trans (by simpa only [one_mul] using hRow s)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, B]

set_option maxRecDepth 1000 in
/-- The scheduled prefix opening has subpower Hilbert norm. The
laboratory radius costs one inverse scale, which pays the amplification
of the single. The bound is uniform over the original scalar annulus. -/
theorem rareReturn_closingSurrounding_gap_norm (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (d : ℕ) (hD : D.first = d)
    (J : ℕ → ℝ) (h₃ : 2 ≤ J 3) (hGrow : ∀ j ≥ 3, J j ^ 4 ≤ J (j+1))
    (hStage : ∀ t, 3 < D.stage t → J (D.stage t) ≤ t)
    {r R N : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hN : 0 ≤ N) :
    ∃ P : ℝ → ℝ, subpower atTop id P 0 ∧
      ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f → ScalarOnly f → normAmp f ≤ N →
        (∀ᵐ k ∂volume, f k sc ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R) →
        ∀ {a : H.E}, S.wave 1 a =ᵐ[volume] rareSingleSector (L • dilate L f) →
        (∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0) →
        ‖rareReturn_closingSurrounding_gap S c cut D d (rareReturn_scheduledClosingBoundary d L) a‖ ≤ P L := by
  obtain ⟨C, hC, hShell⟩ := closing_gap_shell_norm S c cut D
  let W := rareReturn_scheduledClosingWidth d
  let K := ‖(Real.sqrt 2 : ℂ)‖ * (Fintype.card (Spins 2) : ℝ)
  let P L := (rareReturn_scheduledClosingBoundary d L : ℝ)^2 *
    (K * (Real.sqrt (C*(W L)^5) * (4*R*N) * W L))
  obtain ⟨hM, hW⟩ := rareReturn_scheduledClosing_width_subpower d
  have hW₀ (L : ℝ) : 0 ≤ W L := by unfold W rareReturn_scheduledClosingWidth; positivity
  have hRoot : subpower atTop id (fun L => Real.sqrt (C*(W L)^5)) 0 := by
    apply scheduledClosing_sqrt _ (fun L => by positivity [hW₀ L])
    have hW₅ : subpower atTop id (fun L => (W L)^5) 0 := by
      simpa only [pow_succ, pow_zero, one_mul] using
        radialSubpower_mul (radialSubpower_mul (radialSubpower_mul (radialSubpower_mul hW hW) hW) hW) hW
    exact radialSubpower_mul (radialSubpower_const C) hW₅
  refine ⟨P, radialSubpower_mul hM (radialSubpower_mul (radialSubpower_const K)
    (radialSubpower_mul (radialSubpower_mul hRoot (radialSubpower_const (4*R*N))) hW)), ?_⟩
  filter_upwards [rareReturn_scheduledClosing_boundary D d hD J h₃ hGrow hStage hr] with
    L hB
  intro f hf hs hfN hAnn a ha ha₀
  obtain ⟨hLarge, _, hd, _, _, _, hWidths⟩ := hB
  have hL := zero_lt_one.trans_le hLarge
  let u := (L : ℂ)⁻¹ • a
  let F := ((dilate_valid hL hf).1 sc).toLp (dilate L f · sc)
  obtain ⟨hAmp, _, _, _, _, hFsup, hFwave⟩ :=
    rareReturn_matchedClosing_singleInput S c hL hR hf hs hAnn ha ha₀
  let U := rareReturn_ordered_physicalSingleCoord S u
  have hU := rareReturn_ordered_physicalSingleCoord_of_wave S u F hFwave
  have hUN : ‖U‖ ≤ N := by
    change ‖rareReturn_ordered_physicalSingleCoord S u‖ ≤ N
    rw [hU, LinearIsometry.norm_map]
    exact (rareReturn_scheduledClosing_scalar_norm hf hL).trans hfN
  have hUS : ∀ᵐ x ∂incidentMeasure spectator, U x ≠ 0 → ‖x.1‖ ≤ R/L := by
    have hU' : U =ᵐ[incidentMeasure spectator] (fun x => F x.1) := by
      change rareReturn_ordered_physicalSingleCoord S u =ᵐ[incidentMeasure spectator] _
      rw [hU]
      exact Lp.coeFn_compMeasurePreserving F unitIncident_fst_preserving
    filter_upwards [hU', unitIncident_fst_preserving.quasiMeasurePreserving.ae hFsup]
      with x hu hx hn
    exact hx (hu ▸ hn)
  let M := rareReturn_scheduledClosingBoundary d L
  let I := Finset.range (M^2-d)
  rw [closing_gap_eq_prefix S c cut D hd ha₀, rareReturn_ordered_physicalOpening, sum_apply]
  refine (norm_sum_le _ _).trans ?_
  have hWidth (n : ℕ) (hn : n ∈ I) : gapStageWidth D (cutDyad D.first n) ≤ W L := by
    have hn' := Finset.mem_range.mp hn
    have hnd : d+n < M^2 := by omega
    let i : Fin 2 := ⟨Nat.sqrt (d+n) % 2, Nat.mod_lt _ (by decide)⟩
    exact hWidths i n (wickVertexDyadic_mem_colourBlockPrefix.mpr
      ⟨Nat.sqrt_lt'.mpr hnd, rfl⟩)
  let m := K * (Real.sqrt (C*(W L)^5) * (4*R*N) * W L)
  have hm : 0 ≤ m := by unfold m K; positivity [hW₀ L]
  calc
    _ ≤ ∑ _ ∈ I, m := by
      apply Finset.sum_le_sum
      intro n hn
      let w := gapStageWidth D (cutDyad D.first n)
      have hw : 0 ≤ w := (gapWidth_pos D _).le
      have hRad := hShell n (div_nonneg hR hL.le) u hUS
      have hScale : ‖rareReturn_ordered_physicalOpeningShell S c cut D n a‖ =
          L * ‖rareReturn_ordered_physicalOpeningShell S c cut D n u‖ := by
        calc
          _ = ‖rareReturn_ordered_physicalOpeningShell S c cut D n ((L : ℂ) • u)‖ :=
            congrArg (fun v : H.E => ‖rareReturn_ordered_physicalOpeningShell S c cut D n v‖) hAmp.symm
          _ = _ := by rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hL.le]
      rw [hScale]
      calc
        _ ≤ L * (K * (Real.sqrt (C*w^5) * (4*w*(R/L)) * ‖U‖)) :=
          mul_le_mul_of_nonneg_left hRad hL.le
        _ = K * (Real.sqrt (C*w^5) * (4*R*‖U‖) * w) := by rw [show 4*w*(R/L) = (4*w*R)/L by ring]; field_simp
        _ ≤ m := by
          have hWidth' : w ≤ W L := hWidth n hn
          have hRoot' : Real.sqrt (C*w^5) ≤ Real.sqrt (C*(W L)^5) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw hWidth' _) hC)
          have hProd := mul_le_mul hRoot'
            (mul_le_mul_of_nonneg_left hUN (by positivity : 0 ≤ 4*R))
            (by positivity : 0 ≤ 4*R*‖U‖) (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hProd hWidth' hw (by positivity)) (by unfold K; positivity)
    _ = (I.card : ℝ) * m := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ P L := by
      have hc : (I.card : ℝ) ≤ (M : ℝ)^2 := by
        rw [show I.card = M^2-d from Finset.card_range _]
        exact_mod_cast Nat.sub_le (M^2) d
      exact mul_le_mul_of_nonneg_right hc hm

end QG.Scalar.Fields
