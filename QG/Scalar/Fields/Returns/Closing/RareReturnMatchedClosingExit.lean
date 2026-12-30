import QG.Scalar.Fields.Returns.Closing.RareReturnMatchedClosingInputs
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRare

/-! Substitute the matched colour remainders in the signed closing derivative. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral
open private colourBlock_opening_sum from QG.Scalar.Fields.Returns.Closing.RareReturnClosingColourSource
open private colourPrefix from QG.Scalar.Fields.Returns.Gap.RareReturnGapColourSum
open private cutDyad from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private orderedRaise_apply from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedColumns
open private gapOpening_add_prices from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearInstallation
open private subpower_zero_add from QG.Scalar.Fields.Returns.Closing.RareReturnFilteredColumn

variable {c : Constants} {x : Realized c}

/-- Choose one even boundary above both single stabilization stages. It
covers the gap opening and fixes the actual filtered shear inputs. -/
theorem rareReturn_matchedClosing_boundary (D : RareGapCut) (d M₀ : ℕ)
    {L r : ℝ} (hL : 0 < L) (hr : 0 < r) :
    ∃ M : ℕ, M₀ ≤ M ∧ M % 2 = 0 ∧ d ≤ M^2 ∧
      L/r ≤ cutDyad D.first (M^2-d) ∧
      6/(2 : ℝ)^M < r/(2*L*rareReturn_annularLog r L) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (L/r) (show (1 : ℝ) < 2 by norm_num)
  have hLog : 0 < rareReturn_annularLog r L := zero_lt_one.trans_le (le_max_left _ _)
  have hLower : 0 < r/(2*L*rareReturn_annularLog r L) := div_pos hr (by positivity)
  obtain ⟨M,hM,hEven,hTail⟩ := rareReturn_shearPair_evenBoundary hLower (max M₀ (d+k+1))
  have hMk : d+k+1 ≤ M := (le_max_right _ _).trans hM
  have hSq : d+k ≤ M^2 := calc
    _ ≤ M := (Nat.le_succ _).trans hMk
    _ ≤ M^2 := by nlinarith
  have hPow : k ≤ M^2-d + D.first := by omega
  exact ⟨M, (le_max_left _ _).trans hM, hEven, by omega,
    hk.le.trans (pow_le_pow_right₀ (by norm_num) hPow), hTail⟩

/-- Both finite prefix presentations give the same sum on the original
single. The leading vector uses the installed square-block prefixes. -/
theorem rareReturn_matchedClosing_prefix_eq {H : Hilbert} (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) {d M : ℕ} (hM : d ≤ M^2)
    {a : H.E} (ha₀ : ∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0) :
    let Q (P : Finset ℕ) := rareReturn_orderedRaise S 1
      (rareReturn_ordered_physicalOpening S c cut D P) a
    Q (wickVertexDyadic_colourBlockPrefix d 0 M) + Q (wickVertexDyadic_colourBlockPrefix d 1 M) =
      Q (colourPrefix D 0 (M^2-d)) + Q (colourPrefix D 1 (M^2-d)) := by
  intro Q
  have ha := rareReturn_ordered_physical_pure S 1 ha₀
  have hQ (P : Finset ℕ) : Q P = rareReturn_ordered_physicalOpening S c cut D P a := by
    dsimp only [Q]
    rw [orderedRaise_apply, ha]
    exact rareReturn_ordered_physical_pure S 2
      (fun _ hn => rareReturn_ordered_physicalOpening_pure S c cut D P a hn)
  let N := M^2-d
  have hColour : colourPrefix D 1 N =
      (Finset.range N).filter (fun n => ¬ rareReturn_gapColour D n = 0) := by
    ext n
    simp only [colourPrefix, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    have hn : rareReturn_gapColour D n < 2 := Nat.mod_lt _ (by decide)
    omega
  have hRight : rareReturn_ordered_physicalOpening S c cut D (colourPrefix D 0 N) a +
      rareReturn_ordered_physicalOpening S c cut D (colourPrefix D 1 N) a =
      rareReturn_ordered_physicalOpening S c cut D (Finset.range N) a := by
    rw [hColour]
    simp only [rareReturn_ordered_physicalOpening, sum_apply]
    exact Finset.sum_filter_add_sum_filter_not (Finset.range N)
      (fun n => rareReturn_gapColour D n = 0)
      (fun n => rareReturn_ordered_physicalOpeningShell S c cut D n a)
  have hLeft := congrArg (fun O : Op H => O a) (colourBlock_opening_sum S c cut D hM)
  simp only [Fin.sum_univ_two, add_apply] at hLeft
  simp only [hQ]
  exact hLeft.trans hRight.symm

/-- Substitute the actual square-block sum for the gap vector at one kick,
and add the assigned surrounding-factor remainder. -/
theorem rareReturn_matchedClosing_install_single (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (factors : Factors x) (hAssigned : Assigned x factors)
    (hLow : Canonical.NewSupports factors) (cut : ShearCut) (D : RareGapCut)
    {L r R : ℝ} (hL : 0 < L) (hr : 0 < r) (hR : 0 < R)
    {g : Amp} (hg : ∀ᵐ k ∂volume, g k sc ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R)
    {d M : ℕ} (hM : d ≤ M^2) (hN : L/r ≤ cutDyad D.first (M^2-d))
    {a v : x.H.E} (ha : S.wave 1 a =ᵐ[volume] rareSingleSector (L • dilate L g))
    (ha₀ : ∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0)
    (hv : S.wave 2 v =ᵐ[volume] rareReturn_openingPairSector c 0 (rareGapFilter cut D L) g)
    (hv₀ : ∀ n, n ≠ 2 → S.wave n v =ᵐ[volume] 0)
    (V : Fin 2 → ℝ → Unitary x.H x.H) {p K C : ℝ} :
    let P i := rareReturn_orderedRaise S 1
      (rareReturn_ordered_physicalOpening S c cut D (wickVertexDyadic_colourBlockPrefix d i M)) a
    let X := V 1 1 (V 0 1 a)
    let J := (x.F.scaling L).symm
    x.F.energy.graphBound p (J (X - a - (P 0 + P 1))) (K/L) →
    x.F.energy.graphBound p (J (factors.radial (factors.regular (factors.placement a)) - X)) (C/L) →
    x.F.energy.graphBound p (rareReturn_mapDefect x L a - v) ((C+K)/L) := by
  intro P X J hColour hInstall
  have hPrefix := rareReturn_matchedClosing_prefix_eq S c cut D hM ha₀
  exact rareReturn_gapNonlinear_install_opening S hF factors hAssigned hLow cut D hL hr hR hg
    (M^2-d) hN ha ha₀ hv hv₀ V (by simpa only [P, X, J, hPrefix] using hColour) hInstall

/-- On the original normalized quadratic Stone column, the full low
map adds only its surrounding-factor remainder to the first colour error. -/
theorem rareReturn_matchedClosing_install_shear (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (factors : Factors x) (hAssigned : Assigned x factors)
    (hLow : Canonical.NewSupports factors) {L p C K : ℝ} {b : x.H.E}
    (hb₀ : ∀ n, n ≠ 2 → S.wave n b =ᵐ[volume] 0)
    (V : Fin 2 → ℝ → Unitary x.H x.H) :
    let X := V 1 1 (V 0 1 b)
    let J := (x.F.scaling L).symm
    x.F.energy.graphBound p (J (X-b)) (K/L) →
    x.F.energy.graphBound p (J (factors.radial (factors.regular (factors.placement b)) - X)) (C/L) →
    x.F.energy.graphBound p (rareReturn_mapDefect x L b) ((C+K)/L) := by
  intro X J hColour hInstall
  rw [rareReturn_low_map_defect S hF hAssigned hLow L
    (fun n hn => hb₀ n (by omega))]
  have he : J (factors.radial (factors.regular (factors.placement b)) - b) =
      J (factors.radial (factors.regular (factors.placement b)) - X) + J (X-b) := by
    rw [← map_add]
    congr 1
    abel
  rw [he]
  exact gapOpening_add_prices hInstall hColour

/-- The exact signed two-kick derivative with all four finite colour
prices and all four assigned surrounding-factor prices displayed. -/
theorem rareReturn_matchedClosing_derivative {factors : Factors x}
    (hAssigned : Assigned x factors) (hLow : Canonical.NewSupports factors) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (hs : ScalarOnly (amplitude c.hbar z))
    (T : ℝ) (D : RareGapCut) {L : ℝ} (hL : 0 < L) (p : ℝ)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hAnn : ∀ᵐ k ∂volume, amplitude c.hbar z k sc ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R)
    {d M : ℕ} (hM : d ≤ M^2) (hN : L/r ≤ cutDyad D.first (M^2-d))
    (V : Fin 2 → ℝ → Unitary x.H x.H) (K₁ K₂ C₁ C₂ : Fin 2 → ℝ) :
    let f (i : Fin 2) := if i = 0 then amplitude c.hbar z
      else -freeFlight T (amplitude c.hbar z)
    let g i := L • dilate L (f i)
    let τ := ((-1 / c.hbar : ℝ) : ℂ) * Complex.I
    let X (v : x.H.E) := V 1 1 (V 0 1 v)
    let J := (x.F.scaling L).symm
    let P (j : Fin 2) := rareReturn_orderedRaise S 1
      (rareReturn_ordered_physicalOpening S c A.cut D (wickVertexDyadic_colourBlockPrefix d j M))
    let install (v : x.H.E) := J (factors.radial (factors.regular (factors.placement v)) - X v)
    (∀ (i : Fin 2) (a : x.H.E), S.wave 1 a =ᵐ[volume] rareSingleSector (g i) →
      (∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0) →
      x.F.energy.graphBound p (J (X a - a - (P 0 a + P 1 a))) (K₁ i/L) ∧
      x.F.energy.graphBound p (install a) (C₁ i/L)) →
    (∀ (i : Fin 2) (q : x.H.E),
      Graph (((A.form (shift (g i))).quadraticPart).stoneSpectrum S B).operator S.vac q →
      x.F.energy.graphBound p (J (X (τ • q) - τ • q)) (K₂ i/L) ∧
      x.F.energy.graphBound p (install (τ • q)) (C₂ i/L)) →
    let hist := closingPulse c T z hz
    x.F.energy.graphBound p
      (rareReturn_exitDerivative w hist L -
        rareReturn_filteredPairColumn S hist (closingPulse_closing c T z hz) D L)
      ((((C₁ 0+K₁ 0)+(C₁ 1+K₁ 1))+((C₂ 0+K₂ 0)+(C₂ 1+K₂ 1)))/L) := by
  intro f g τ X J P install hSingle hShear hist
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hCut : x.θ.boundary.cut.cut = A.cut := by
    rw [hx]
    rfl
  obtain ⟨hf₂,hs₂,hAnn₂⟩ := rareReturn_matchedClosing_signedInput hz.1 hs hAnn T
  have hInputs (i : Fin 2) : Amplitude (f i) ∧ ScalarOnly (f i) ∧
      ∀ᵐ k ∂volume, f i k sc ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R := by
    fin_cases i
    · exact ⟨hz.1, hs, hAnn⟩
    · exact ⟨hf₂, hs₂, hAnn₂⟩
  choose v hv hv₀ using fun i : Fin 2 =>
    rareReturn_exists_gap_opening S c A.cut D hL hr hR (hInputs i).1 (hInputs i).2.2
  apply rareReturn_gapNonlinear_filtered_derivative hAssigned w A S B hx z hz hs T D hL p
    ((C₁ 0+K₁ 0)+(C₁ 1+K₁ 1)) ((C₂ 0+K₂ 0)+(C₂ 1+K₂ 1))
  · intro a₁ a₂ ha₁ ha₁₀ ha₂ ha₂₀
    have hS (i : Fin 2) (a : x.H.E) (ha : S.wave 1 a =ᵐ[volume] rareSingleSector (g i))
        (ha₀ : ∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0) :
        x.F.energy.graphBound p (rareReturn_mapDefect x L a - v i) ((C₁ i+K₁ i)/L) :=
      rareReturn_matchedClosing_install_single S hF factors hAssigned hLow A.cut D hL hr hR
        (hInputs i).2.2 hM hN ha ha₀ (hv i) (hv₀ i) V (hSingle i a ha ha₀).1 (hSingle i a ha ha₀).2
    obtain ⟨hWave,hOther⟩ := rareReturn_openingPairSector_close S c T z hz 0
      (rareGapFilter A.cut D L) (hv 0) (hv 1) (hv₀ 0) (hv₀ 1)
    refine ⟨x.F.free T (v 0) + v 1, ?_, ?_, ?_⟩
    · simpa only [hF, hCut] using hWave
    · simpa only [hF] using hOther
    ·
      have hFirst : x.F.energy.graphBound p
          (x.F.free T (rareReturn_mapDefect x L a₁ - v 0)) ((C₁ 0+K₁ 0)/L) := by
        obtain ⟨y, hy, hn⟩ := hS 0 a₁ ha₁ ha₁₀
        refine ⟨x.F.free T y, boundedPreserves (powerMeas p) (forwardBB c.hbar T) hy, ?_⟩
        rw [← translations_time x.F T, LinearIsometryEquiv.norm_map]
        exact hn
      have hEq : rareReturn_twoKickMapDefect x L T a₁ a₂ - (x.F.free T (v 0) + v 1) =
          x.F.free T (rareReturn_mapDefect x L a₁ - v 0) +
            (rareReturn_mapDefect x L a₂ - v 1) := by
        simp only [rareReturn_twoKickMapDefect, map_sub]
        abel
      rw [hEq]
      exact gapOpening_add_prices hFirst (hS 1 a₂ ha₂ ha₂₀)
  · intro q₁ q₂ hq₁ hq₂
    have hQ (i : Fin 2) (q : x.H.E)
        (hq : Graph (((A.form (shift (g i))).quadraticPart).stoneSpectrum S B).operator S.vac q) :
        x.F.energy.graphBound p (rareReturn_mapDefect x L (τ • q)) ((C₂ i+K₂ i)/L) := by
      obtain ⟨_,_,hOther⟩ := rareReturn_matchedClosing_shearInput A S B hL
        (hInputs i).1 (hInputs i).2.1 (hInputs i).2.2 hq
      exact rareReturn_matchedClosing_install_shear S hF factors hAssigned hLow hOther V
        (hShear i q hq).1 (hShear i q hq).2
    exact rareReturn_gapNonlinear_shear_defects T (hQ 0 q₁ hq₁) (hQ 1 q₂ hq₂)

private theorem closingPrice_add {L F I : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hF : subpower atTop L F 0) (hI : subpower atTop L I 0) :
    subpower atTop L (fun n => F n + I n) 0 := by
  intro δ hδ
  filter_upwards [subpower_zero_add hL hF hI δ hδ] with n hn
  simp only [abs_of_nonneg (add_nonneg (abs_nonneg (F n)) (abs_nonneg (I n)))] at hn
  exact (abs_add_le _ _).trans hn

/-- If the four colour and four surrounding-factor prices are subpower on
the selected schedule, their finite derivative estimates supply the opening
premise of the original half-order Rare consumer. -/
theorem rareReturn_matchedClosing_halfOrder_opening
    (w : Field x) (S : Sectors x.H) (z : Label) (hz : Annular (amplitude c.hbar z))
    (T : ℝ) (D : RareGapCut) (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (K₁ K₂ C₁ C₂ : Fin 2 → ℕ → ℝ)
    (hK₁ : ∀ i, subpower atTop L (K₁ i) 0) (hK₂ : ∀ i, subpower atTop L (K₂ i) 0)
    (hC₁ : ∀ i, subpower atTop L (C₁ i) 0) (hC₂ : ∀ i, subpower atTop L (C₂ i) 0) :
    let hist := closingPulse c T z hz
    let hd := closingPulse_closing c T z hz
    let price n := ((C₁ 0 n+K₁ 0 n)+(C₁ 1 n+K₁ 1 n))+
      ((C₂ 0 n+K₂ 0 n)+(C₂ 1 n+K₂ 1 n))
    (∀ᶠ n in atTop, x.F.energy.graphBound (1/2)
      (rareReturn_exitDerivative w hist (L n) - rareReturn_filteredPairColumn S hist hd D (L n))
      (price n / L n)) →
    ∃ E : ℕ → ℝ, subpower atTop L E 0 ∧ ∀ᶠ n in atTop,
      x.F.energy.graphBound (1/2)
        (rareReturn_exitDerivative w hist (L n) - rareReturn_filteredPairColumn S hist hd D (L n))
        (E n / L n) := by
  intro hist hd price hFinite
  exact ⟨price, closingPrice_add hL
    (closingPrice_add hL (closingPrice_add hL (hC₁ 0) (hK₁ 0))
      (closingPrice_add hL (hC₁ 1) (hK₁ 1)))
    (closingPrice_add hL (closingPrice_add hL (hC₂ 0) (hK₂ 0))
      (closingPrice_add hL (hC₂ 1) (hK₂ 1))), hFinite⟩

end QG.Scalar.Fields
