import QG.Scalar.Fields.Returns.Closing.RareReturnClosingSurroundingRadial
import QG.Canonical.ExtraRotation

/-! The four surrounding-factor errors on the two original kick dates. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition Scattering Canonical QG.Spectral
open private gapFirstColumn_lab_annular from QG.Scalar.Fields.Returns.Gap.RareReturnGapFirstColumn
open private radial_shear_ceiling_subpower radial_gap_ceiling_subpower
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialOpening
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private freePrice_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices
open private installed_price_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledProduct

variable {c : Constants} {x : Realized c} {factors : Factors x}
variable {p : Packets x} {A₀ : CollisionData}

/-- The surrounding errors on the two original kick dates, evaluated in
the inverse-dilated half-order energy graph. -/
def RareReturnClosingSurroundingBounds (factors : Factors x) (S : Sectors x.H)
    (A : Shear c) (B : WhiteBasis) (V : Fin 2 → ℝ → Unitary x.H x.H)
    (f : Amp) (T : ℝ) (C₁ C₂ : ℝ → ℝ) : Prop :=
  ∀ᶠ L : ℝ in atTop,
    let gi (i : Fin 2) := if i = 0 then f else -freeFlight T f
    let g i := L • dilate L (gi i)
    let X (v : x.H.E) := V 1 1 (V 0 1 v)
    let install (v : x.H.E) := (x.F.scaling L).symm
      (factors.radial (factors.regular (factors.placement v)) - X v)
    (∀ (i : Fin 2) (a : x.H.E), S.wave 1 a =ᵐ[volume] rareSingleSector (g i) →
      (∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0) →
      x.F.energy.graphBound (1/2) (install a) (C₁ L/L)) ∧
    (∀ (i : Fin 2) (z : x.H.E),
      Graph (((A.form (shift (g i))).quadraticPart).stoneSpectrum S B).operator S.vac z →
      let b := (((-1/c.hbar : ℝ) : ℂ) * Complex.I) • z
      x.F.energy.graphBound (1/2) (install b) (C₂ L/L))

set_option maxHeartbeats 1200000 in
/-- On the actual registered radial map and the two literal regular
colours, choose a fixed higher graph order before the scale. The colour
bounds at that order pay the four surrounding errors in the original
half-order graph, uniformly on both original kick dates. -/
theorem rareReturn_closingSurrounding_install
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (A : Shear c) (B : WhiteBasis) (D : RareGapCut) (d : ℕ) (hD : D.first = d)
    (J : ℕ → ℝ) (h₃ : 2 ≤ J 3) (hGrow : ∀ j ≥ 3, J j ^ 4 ≤ J (j+1))
    (hStage : ∀ t, 3 < D.stage t → J (D.stage t) ≤ t)
    (V : Fin 2 → ℝ → Unitary x.H x.H) (Q : Unitary x.H x.H)
    (hRegular : factors.regular = ((V 0 1).trans (V 1 1)).trans Q)
    (hPlace : ExtraRotation.Principal factors)
    (hEnds : RadialGroup.RadialEnds factors)
    (hCollision : FullCollisionCoreBounds p A₀) (gK : GeneratorLaw p A₀ true)
    (Rdata : RadialProduct.Data p A₀ factors)
    (G : LowerClockGatedOperator p A₀ Rdata.ϑ Rdata.bands (c.mass * Rdata.M.B))
    (hrows : LowerOrdinaryRows p A₀) (hrsv : OrdinaryBandReserve p A₀)
    (hB : 0 < c.mass * Rdata.M.B) (hhalf : c.mass * Rdata.M.B ≤ c.mass / 2)
    (hShift : Rdata.low.shifts = hardShiftData c hB hhalf)
    {δ : ℝ} (hδ : 0 < δ)
    (hOuter : ∀ v, boundedEnergy x δ v → Q v = v)
    (hControl : GraphControl x.F.energy (Q.trans factors.radial))
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) {f : Amp} (hf : Amplitude f) (hs : ScalarOnly f)
    (hSupp : ∀ k, ‖k‖ ∉ Icc r R → f k = 0) (T : ℝ) :
    ∃ q ≥ (1/2 : ℝ), ∀ {K₁ K₂ : ℝ → ℝ},
      subpower atTop id K₁ 0 → subpower atTop id K₂ 0 →
      RareReturnScheduledClosingColourBounds S c A B D d V r R (normAmp f) q K₁ K₂ →
      ∃ C₁ C₂ : ℝ → ℝ, subpower atTop id C₁ 0 ∧ subpower atTop id C₂ 0 ∧
        RareReturnClosingSurroundingBounds factors S A B V f T C₁ C₂ := by
  let δ' := min δ (c.mass * Rdata.M.B / 2)
  have hδ' : 0 < δ' := lt_min hδ (by positivity)
  have hδ'B : δ' < c.mass * Rdata.M.B :=
    (min_le_right _ _).trans_lt (by linarith)
  have hQ (v : x.H.E) (hv : boundedEnergy x δ' v) : Q v = v :=
    hOuter v (boundedEnergy_mono (min_le_left _ _) hv)
  obtain ⟨⟨η, hη, C, hC, hFixed⟩, K, hK, hLow⟩ :=
    rareReturn_closingSurrounding_installed_radial hCollision gK Rdata G hrows hrsv hB hhalf hShift
  obtain ⟨q, M, hq, hM, hCarry⟩ := rareReturn_reached_outer_radial_carry S hF Q hδ'
    (by norm_num : 0 ≤ (1/2 : ℝ)) hK hQ
    (fun hu hw => hLow (rareReturn_closingSurrounding_lower_projection hδ'B hu) hw) hControl
  refine ⟨q, hq, ?_⟩
  intro K₁ K₂ hK₁ hK₂ hRates
  have hN : 0 ≤ normAmp f := Real.sqrt_nonneg _
  obtain ⟨PGap, hPGap, hGapNorm⟩ :=
    rareReturn_closingSurrounding_gap_norm S c A.cut D d hD J h₃ hGrow hStage hr hR.le hN
  obtain ⟨PShear, hPShear, hShearNorm⟩ :=
    rareReturn_scheduledClosing_shear_norm A S B hr hR.le hN
  let DG L := max 1 (8*c.hbar*R*(5 + Real.log (L/r)/Real.log 2))
  let DS L := max 1 (4*c.hbar*(1+R)*rareReturn_annularLog r L)
  have hDG : subpower atTop id DG 0 :=
    radial_gap_ceiling_subpower (by positivity [c.quantum]) hr
  have hDS : subpower atTop id DS 0 :=
    radial_shear_ceiling_subpower (by positivity [c.quantum]) hr
  obtain ⟨MG, hMG, hRadG⟩ := rareReturn_closingSurrounding_radial_uniform S hF Rdata
    (by norm_num) hη.1 hC hη.2 hFixed DG PGap (Eventually.of_forall fun _ => le_max_left _ _)
    hDG hPGap
  obtain ⟨MS, hMS, hRadS⟩ := rareReturn_closingSurrounding_radial_uniform S hF Rdata
    (by norm_num) hη.1 hC hη.2 hFixed DS PShear (Eventually.of_forall fun _ => le_max_left _ _)
    hDS hPShear
  have hDates := rareReturn_scheduledClosing_dates S A B D d V hf hs hSupp T hRates
  let C₁ L := MG L + (M+1)*K₁ L
  let C₂ L := MS L + (M+1)*K₂ L
  refine ⟨C₁, C₂, freePrice_add hMG (radialSubpower_mul (radialSubpower_const (M+1)) hK₁),
    freePrice_add hMS (radialSubpower_mul (radialSubpower_const (M+1)) hK₂), ?_⟩
  unfold RareReturnClosingSurroundingBounds
  filter_upwards [hDates, hGapNorm, hRadG, hRadS,
    rareReturn_closingSurrounding_eventual_floor hδ' hDG,
    rareReturn_closingSurrounding_eventual_floor hδ' hDS,
    rareReturn_closingSurrounding_eventual_floor hδ' (radialSubpower_const (c.hbar*R))]
    with L hDates' hGapNorm' hRadG' hRadS' hFloorG hFloorS hFloor₁
  obtain ⟨hLarge, hd, hCut, hSingle, hShear⟩ := hDates'
  have hL := zero_lt_one.trans_le hLarge
  let Z := (V 0 1).trans (V 1 1)
  let gi (i : Fin 2) := if i = 0 then f else -freeFlight T f
  have hAnn : ∀ᵐ k ∂volume, f k sc ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R :=
    ae_of_all _ fun k hk => not_not.mp (fun hh => hk (congrFun (hSupp k hh) sc))
  obtain ⟨hf', hs', hAnn'⟩ := rareReturn_matchedClosing_signedInput hf hs hAnn T
  have hSupp' (k : Space3) (hk : ‖k‖ ∉ Icc r R) : (-freeFlight T f) k = 0 := by
    funext j
    simp [freeFlight, hSupp k hk]
  have hInputs (i : Fin 2) : Amplitude (gi i) ∧ ScalarOnly (gi i) ∧ normAmp (gi i) ≤ normAmp f ∧
      (∀ k, ‖k‖ ∉ Icc r R → gi i k = 0) ∧
      (∀ᵐ k ∂volume, gi i k sc ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R) := by
    fin_cases i
    · exact ⟨hf, hs, le_rfl, hSupp, hAnn⟩
    · exact ⟨hf', hs', (rareReturn_scheduledClosing_signed_norm hf T).le, hSupp', hAnn'⟩
  constructor
  · intro i a ha ha₀
    obtain ⟨hgi, hsi, hNi, _, hAi⟩ := hInputs i
    let gap := rareReturn_closingSurrounding_gap S c A.cut D d
      (rareReturn_scheduledClosingBoundary d L) a
    obtain ⟨hg, hg₀⟩ := rareReturn_closingSurrounding_gap_wave S c A.cut D hd hL hr hR hCut hAi ha ha₀
    obtain ⟨hgCap, hgCount⟩ := rareReturn_radial_gap_pair_ceiling S hF A.cut D J h₃ hGrow hStage
      hL hr hR (gapFirstColumn_lab_annular hL hAi) hg hg₀
    have hgE : boundedEnergy x (DG L/L) gap :=
      boundedEnergy_mono (div_le_div_of_nonneg_right (le_max_right _ _) hL.le) hgCap
    have hgN : ‖gap‖ ≤ PGap L := hGapNorm' hgi hsi hNi hAi ha ha₀
    have haCap := rareReturn_closingSurrounding_single_cap S hF hL hR.le hgi hsi hAi ha ha₀
    obtain ⟨haPlace, haRad⟩ := rareReturn_closingSurrounding_single_fixed gK hEnds
      hPlace.placementLow S hF ha₀
    have hSplit := rareReturn_closingSurrounding_single_split Z Q hRegular L haPlace haRad
      (hQ a (boundedEnergy_mono hFloor₁ haCap)) (hQ gap (boundedEnergy_mono hFloorG hgE))
    change x.F.energy.graphBound (1/2)
      ((x.F.scaling L).symm (factors.radial (factors.regular (factors.placement a)) - Z a)) _
    rw [hSplit, show C₁ L/L = MG L/L + (M+1)*(K₁ L/L) by unfold C₁; ring]
    exact installed_price_add (hRadG' gap hgE hgCount hgN false)
      (rareReturn_closingSurrounding_carry_difference S hF Q hL hq hM
        (hSingle i a ha ha₀) (fun _ hw => hCarry hLarge hw))
  · intro i z hz b
    obtain ⟨hgi, hsi, hNi, hPi, hAi⟩ := hInputs i
    obtain ⟨hAnnLab, hb, hb₀⟩ := rareReturn_matchedClosing_shearInput A S B hL hgi hsi hAi hz
    obtain ⟨hbCap, hbCount⟩ := rareReturn_radial_shear_pair_ceiling S hF A.cut hL hr hR.le
      hAnnLab hb hb₀
    have hbE : boundedEnergy x (DS L/L) b :=
      boundedEnergy_mono (div_le_div_of_nonneg_right (le_max_right _ _) hL.le) hbCap
    have hbN : ‖b‖ ≤ PShear L := hShearNorm hL hgi hNi hPi hz
    have hbPlace := rareReturn_closingSurrounding_pair_place hPlace.placementLow hbCount
    have hSplit := rareReturn_closingSurrounding_shear_split Z Q hRegular L hbPlace
      (hQ b (boundedEnergy_mono hFloorS hbE))
    change x.F.energy.graphBound (1/2)
      ((x.F.scaling L).symm (factors.radial (factors.regular (factors.placement b)) - Z b)) _
    rw [hSplit, show C₂ L/L = MS L/L + (M+1)*(K₂ L/L) by unfold C₂; ring]
    exact installed_price_add (hRadS' b hbE hbCount hbN false)
      (rareReturn_closingSurrounding_carry_difference S hF Q hL hq hM
        (hShear i z hz) (fun _ hw => hCarry hLarge hw))

/-- Higher-order scheduled colour bounds also pay the half-order
colour errors. Together with the surrounding bounds this gives the
original closing derivative estimate along any diverging scale. -/
theorem rareReturn_closingSurrounding_halfOrder
    (hAssigned : Assigned x factors) (hLow : NewSupports factors)
    (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (z : Label) (hz : Annular (amplitude c.hbar z))
    (hs : ScalarOnly (amplitude c.hbar z)) (T : ℝ) (D : RareGapCut) (d : ℕ)
    (V : Fin 2 → ℝ → Unitary x.H x.H) {r R q : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hq : (1/2 : ℝ) ≤ q)
    (hSupp : ∀ k, ‖k‖ ∉ Icc r R → amplitude c.hbar z k = 0)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) {K₁ K₂ C₁ C₂ : ℝ → ℝ}
    (hK₁ : subpower atTop id K₁ 0) (hK₂ : subpower atTop id K₂ 0)
    (hC₁ : subpower atTop id C₁ 0) (hC₂ : subpower atTop id C₂ 0)
    (hRates : RareReturnScheduledClosingColourBounds S c A B D d V r R
      (normAmp (amplitude c.hbar z)) q K₁ K₂)
    (hInstall : RareReturnClosingSurroundingBounds factors S A B V (amplitude c.hbar z) T C₁ C₂) :
    let hist := closingPulse c T z hz
    let hd := closingPulse_closing c T z hz
    ∃ E : ℕ → ℝ, subpower atTop L E 0 ∧ ∀ᶠ n in atTop,
      x.F.energy.graphBound (1/2)
        (rareReturn_exitDerivative w hist (L n) - rareReturn_filteredPairColumn S hist hd D (L n))
        (E n/L n) := by
  have hHalf : RareReturnScheduledClosingColourBounds S c A B D d V r R
      (normAmp (amplitude c.hbar z)) (1/2) K₁ K₂ := by
    unfold RareReturnScheduledClosingColourBounds at hRates ⊢
    filter_upwards [hRates] with l hl
    obtain ⟨hLarge, hM, hCut, hColour⟩ := hl
    refine ⟨hLarge, hM, hCut, ?_⟩
    intro f hf hsf hN hSuppf a b ha ha₀ hb t ht
    obtain ⟨h₁, h₂⟩ := hColour hf hsf hN hSuppf ha ha₀ hb ht
    have hMono {v : x.H.E} {K : ℝ}
        (h : (S.fock c.hbar).energy.graphBound q v K) :
        (S.fock c.hbar).energy.graphBound (1/2) v K := by
      obtain ⟨u, hu, huN⟩ := h
      obtain ⟨u', hu', hu'N⟩ := powerMono (S.energyScale c.quantum).nonnegative hq hu
      exact ⟨u', hu', hu'N.trans huN⟩
    exact ⟨hMono h₁, hMono h₂⟩
  exact rareReturn_scheduledClosing_halfOrder_of_installation hAssigned hLow w A S B hx z hz hs
    T D d V hr hR hSupp L hL hK₁ hK₂ hHalf (fun _ n => C₁ (L n)) (fun _ n => C₂ (L n))
    (fun _ ε hε => hL.eventually (hC₁ ε hε)) (fun _ ε hε => hL.eventually (hC₂ ε hε))
    (hL.eventually hInstall)

end QG.Scalar.Fields
