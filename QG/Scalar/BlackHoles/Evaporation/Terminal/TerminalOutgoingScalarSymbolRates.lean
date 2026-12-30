import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOutgoingDistanceJets

/-! Quantitative symbol budgets for the literal outgoing scalar leg.
The inverse white half-weight cancels the half-power of a dyadic raw
symbol on the same active window. The mode's retained density pays one
inverse retained radius. Taper jets enter as their own Leibniz factor. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Classical ComplexConjugate ContDiff Topology
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition

namespace QG.Scalar.Evaporation.TerminalOutgoingScalarSymbolRates

open TerminalActualShearCutJets TerminalActualShearIntegratedJets
open TerminalActualShearJets TerminalActualShearSymbol TerminalCauchySymbolBounds
open TerminalContractedPhase TerminalContractedPotentials TerminalContractedShell
open TerminalCottonInverse TerminalModePotentials TerminalOuterSymbolBudget TerminalTaperDerivatives
open TerminalRadialWindow (Taper)

open private scale radius weightTerm from QG.Boson.Dyadic
open private translatedTriple_apply translatedTriple_smooth from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedPhase
open private directionalJet_mul_le weightTerm_contDiff weightTerm_eventuallyEq_zero
  eventually_cutWeight_eq_partialSum cut_window_card_le_two termWindow_leg_bounds norm_leg_le_radius
  scale_pos from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearCutJets
open private log_two_add_scale_ge_one from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearRatioJets
open private directionalJet_congr from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOuterSymbolBudget
open private slotWeight_contDiffAt from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCottonInverse
open private outgoingCutWindow outgoingCutWindow_floor_pos outgoingCutWindow_bounds
  retainedAngularDensity retainedAngularDensity_smoothAt retainedAngularDensity_homogeneous
  jet_add_const jet_neg_add_const jet_sum jet_conj jet_bound_of_unit
  scalarOutgoingSpectrum_smooth scalarJet_zero_off_window mixedSpectatorJetSq_le from
  QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearIntegratedJets
open private distanceSpectrum_contDiff from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalModePotentials
open private positive_jet_of_const from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearCutJets

set_option maxHeartbeats 1200000

/-- The derivative scale from the lower retained radius and the literal
logarithmic aperture of the dyadic shear cut. -/
def scalarSymbolScale (t : ℝ) : ℝ :=
  (2 / t) * Real.sqrt (Real.log (2 + 2 / t))

/-- The angular symbol allowance before applying any taper or distance
spectrum. Only the order-dependent sequence C depends on the cut and
angular data. -/
def scalarAngularBudget (C : ℕ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  C n * t⁻¹ * Real.log (2 + 2 / t) * scalarSymbolScale t ^ n

/-- The taper's actual Cartesian jets, including its radial Fourier
normalization. The bound is needed only on the retained positive band. -/
def ScalarTaperJetBudget (T : Taper) (t : ℝ) (P : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ P n) ∧ ∀ (x u : Space3) (n : ℕ),
    ‖x‖ ∈ Icc t 2 → ‖u‖ = 1 → ‖directionalJet u n (cartesianTaper T) x‖ ≤ P n

private theorem scalarWhite_smoothAt (c : Constants) {k : Space3} (hk : k ≠ 0) :
    ContDiffAt ℝ ∞ (inverseWhiteFactor c.hbar sc) k :=
  slotWeight_contDiffAt c.quantum true hk

private theorem scalarWhite_jet_le (c : Constants) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧ ∀ (k u : Space3) (n : ℕ),
      k ≠ 0 → ‖u‖ = 1 →
      ‖directionalJet u n (inverseWhiteFactor c.hbar sc) k‖ ≤
        B n * ‖k‖ ^ (1 / 2 : ℝ) * ‖k‖⁻¹ ^ n := by
  choose B hB h using fun n => slotWeight_jet_le c.quantum true n
  refine ⟨B, hB, fun k u n hk hu => ?_⟩
  have hb := h n u k hu hk
  rw [show slotDegree true - (n : ℝ) = 1 / 2 + -(n : ℝ) by norm_num [slotDegree, sub_eq_add_neg],
    Real.rpow_add (norm_pos_iff.mpr hk), Real.rpow_neg (norm_nonneg _),
    Real.rpow_natCast, ← inv_pow, ← mul_assoc] at hb
  exact hb

private def whiteRawTerm (c : Constants) (cut : ShearCut) (i : ℕ)
    (p : Space3) (b : Spins 3) (l : Space3) : ℂ :=
  inverseWhiteFactor c.hbar sc l *
    ((weightTerm cut (translatedTriple (l+p,p)) i : ℂ) *
      uncutWhiteSymbol c (translatedTriple (l+p,p)) b)

private theorem whiteRawTerm_jet_le (c : Constants) (cut : ShearCut) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧
      ∀ (i n : ℕ) (k p u : Space3) (b : Spins 3),
        translatedTriple (k+p,p) ∈ weightTermWindow cut i → ‖u‖ = 1 →
        ‖directionalJet u n (whiteRawTerm c cut i p b) k‖ ≤
          B n * Real.sqrt (Real.log (2 + scale cut i)) ^ 2 *
            (scale cut i * Real.sqrt (Real.log (2 + scale cut i))) ^ n := by
  obtain ⟨W, hW, hWhite⟩ := scalarWhite_jet_le c
  obtain ⟨R, hR, hRaw⟩ := translated_weightTerm_uncutWhiteSymbol_jet_le c cut
  refine ⟨fun n => Real.sqrt 2 * leibnizConstant W R n, fun n =>
    mul_nonneg (Real.sqrt_nonneg _) (leibnizConstant_nonneg hW hR n), ?_⟩
  intro i n k p u b hk hu
  let S := scale cut i
  let L := Real.sqrt (Real.log (2 + S))
  have hS : 0 < S := scale_pos cut i
  have hL : 0 < L :=
    Real.sqrt_pos.mpr (zero_lt_one.trans_le (log_two_add_scale_ge_one (one_le_pow₀ (by norm_num))))
  have hSL : 0 ≤ S * L := mul_nonneg hS.le hL.le
  have hLeg (j : Fin 3) := termWindow_leg_bounds hk j
  have hLeg₀ (j : Fin 3) : translatedTriple (k+p,p) j ≠ 0 :=
    norm_pos_iff.mp ((mul_pos (inv_pos.mpr hL) (inv_pos.mpr hS)).trans_le (hLeg j).1)
  have hSurvive : translatedTriple (k+p,p) 1 = k := by
    simp only [translatedTriple_apply, Matrix.cons_val_one, Matrix.cons_val_zero, add_sub_cancel_right]
  have hk₀ : k ≠ 0 := hSurvive ▸ hLeg₀ 1
  have hlo : L⁻¹ * S⁻¹ ≤ ‖k‖ := hSurvive ▸ (hLeg 1).1
  have hhi : ‖k‖ ≤ 2 / S := by simpa only [hSurvive, div_eq_mul_inv] using (hLeg 1).2
  have hInv : ‖k‖⁻¹ ≤ S * L := by
    have h := inv_anti₀ (mul_pos (inv_pos.mpr hL) (inv_pos.mpr hS)) hlo
    simpa only [mul_inv_rev, inv_inv] using h
  let Raw := fun l : Space3 => (weightTerm cut (translatedTriple (l,p)) i : ℂ) *
      uncutWhiteSymbol c (translatedTriple (l,p)) b
  have hChart : ContDiff ℝ ∞ (fun l : Space3 => translatedTriple (l,p)) :=
    translatedTriple_smooth.comp (contDiff_id.prodMk contDiff_const)
  have hU : ContDiffAt ℝ ∞ (fun l : Space3 => uncutWhiteSymbol c (translatedTriple (l,p)) b) (k+p) :=
    ContDiffAt.comp (g := fun q => uncutWhiteSymbol c q b) (k+p)
      (uncutWhiteSymbol_contDiffAt c b hLeg₀) hChart.contDiffAt
  have hRawAt : ContDiffAt ℝ ∞ Raw (k+p) :=
    ((weightTerm_contDiff cut i).comp hChart).contDiffAt.mul hU
  let A := (2 / S) ^ (1 / 2 : ℝ)
  let D := S ^ (1 / 2 : ℝ) * L ^ 2
  have hA : 0 ≤ A := Real.rpow_nonneg (div_nonneg (by norm_num) hS.le) _
  have hD : 0 ≤ D := mul_nonneg (Real.rpow_nonneg hS.le _) (sq_nonneg _)
  have hWhite' (j : ℕ) : ‖directionalJet u j (inverseWhiteFactor c.hbar sc) k‖ ≤
      (W j * A) * (S * L) ^ j := by
    refine (hWhite k u j hk₀ hu).trans (mul_le_mul ?_ ?_ (by positivity) (mul_nonneg (hW j) hA))
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hhi (by norm_num)) (hW j)
    · exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hInv _
  have hRaw' (j : ℕ) : ‖directionalJet u j (fun l : Space3 => Raw (l+p)) k‖ ≤
      (R j * D) * (S * L) ^ j := by
    rw [jet_add_const u k p j hRawAt]
    have hb := hRaw j i (k+p) p u b
    simp only [hu, one_pow, mul_one] at hb
    refine hb.trans_eq ?_
    change R j * S ^ (1 / 2 + (j : ℝ)) * L ^ (j+2) = _
    simp only [Real.rpow_add hS, Real.rpow_natCast, pow_add, mul_pow, D]
    ring
  have hProd := directionalJet_mul_le u k n (scalarWhite_smoothAt c hk₀)
    (hRawAt.comp k (contDiffAt_id.add contDiffAt_const)) hSL
    (fun j => mul_nonneg (hW j) hA) hWhite' hRaw'
  refine hProd.trans_eq ?_
  have hFactor : leibnizConstant (fun j => W j * A) (fun j => R j * D) n =
      leibnizConstant W R n * (A * D) := by
    simp only [leibnizConstant, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hCancel : A * D = Real.sqrt 2 * L ^ 2 := by
    dsimp only [A, D]
    rw [← mul_assoc, ← Real.mul_rpow (div_nonneg (by norm_num) hS.le) hS.le,
      div_mul_cancel₀ _ hS.ne', Real.sqrt_eq_rpow]
  rw [hFactor, hCancel]
  change leibnizConstant W R n * (Real.sqrt 2 * L ^ 2) * (S * L) ^ n = _
  ring

private theorem whiteRaw_jet_le (c : Constants) (cut : ShearCut) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧ ∀ {t : ℝ}, 0 < t →
      ∀ (k p u : Space3) (n : ℕ) (b : Spins 3), t ≤ ‖k+p‖ →
        (∀ j, translatedTriple (k+p,p) j ≠ 0) → ‖u‖ = 1 →
        ‖directionalJet u n (fun l => inverseWhiteFactor c.hbar sc l *
          actualSymbol c cut (translatedTriple (l+p,p)) b) k‖ ≤
            B n * Real.log (2 + 2 / t) * scalarSymbolScale t ^ n := by
  obtain ⟨B, hB, hTerm⟩ := whiteRawTerm_jet_le c cut
  refine ⟨fun n => 2 * B n, fun n => mul_nonneg (by norm_num) (hB n), ?_⟩
  intro t ht k p u n b hRet hLeg hu
  let Q := fun l : Space3 => translatedTriple (l+p,p)
  have hQ : ContDiff ℝ ∞ Q :=
    translatedTriple_smooth.comp ((contDiff_id.add contDiff_const).prodMk contDiff_const)
  have hRt : t ≤ radius (Q k) := hRet.trans (by
    simpa only [Q, translatedTriple_apply, Matrix.cons_val_zero, norm_neg] using norm_leg_le_radius (Q k) 0)
  have hR₀ : 0 < radius (Q k) := ht.trans_le hRt
  obtain ⟨N, hNear, _⟩ := eventually_cutWeight_eq_partialSum cut hR₀
  let J := (Finset.range N).filter fun i => Q k ∈ weightTermWindow cut i
  have hJ (i : ℕ) (hi : i ∈ J) : Q k ∈ weightTermWindow cut i := (Finset.mem_filter.mp hi).2
  have hCard := cut_window_card_le_two cut (Q k) hR₀ J hJ
  have hOff : ∀ᶠ l in 𝓝 k, ∀ i ∈ Finset.range N, i ∉ J → weightTerm cut (Q l) i = 0 := by
    apply (eventually_all_finset (Finset.range N)).mpr
    intro i hi
    by_cases hj : i ∈ J
    · exact Eventually.of_forall fun _ hn => (hn hj).elim
    · have hN : Q k ∉ weightTermWindow cut i := fun h => hj (Finset.mem_filter.mpr ⟨hi,h⟩)
      have hZ := (weightTerm_eventuallyEq_zero hN).comp_tendsto hQ.continuous.continuousAt.tendsto
      exact hZ.mono fun l hz _ => Complex.ofReal_eq_zero.mp hz
  have hExpand : (fun l => inverseWhiteFactor c.hbar sc l * actualSymbol c cut (Q l) b) =ᶠ[𝓝 k]
      fun l => ∑ i ∈ J, whiteRawTerm c cut i p b l := by
    filter_upwards [hNear.comp_tendsto hQ.continuous.continuousAt.tendsto, hOff] with l hl ho
    change (cut.weight (Q l) : ℂ) = ∑ i ∈ Finset.range N, (weightTerm cut (Q l) i : ℂ) at hl
    rw [actualSymbol_eq_cut_smul, Complex.real_smul, hl, Finset.sum_mul, Finset.mul_sum]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hj
    change inverseWhiteFactor c.hbar sc l * ((weightTerm cut (Q l) i : ℂ) *
      uncutWhiteSymbol c (Q l) b) = 0
    rw [ho i hi hj, Complex.ofReal_zero, zero_mul, mul_zero]
  have hk₀ : k ≠ 0 := by
    simpa only [translatedTriple_apply, Matrix.cons_val_one, Matrix.cons_val_zero, add_sub_cancel_right] using hLeg 1
  have hU : ContDiffAt ℝ ∞ (fun l => uncutWhiteSymbol c (Q l) b) k :=
    ContDiffAt.comp (g := fun q => uncutWhiteSymbol c q b) k
      (uncutWhiteSymbol_contDiffAt c b hLeg) hQ.contDiffAt
  have hTermAt (i : ℕ) : ContDiffAt ℝ ∞ (whiteRawTerm c cut i p b) k :=
    (scalarWhite_smoothAt c hk₀).mul (((weightTerm_contDiff cut i).comp hQ).contDiffAt.mul hU)
  have hS₀ : 0 < 2 / t := div_pos (by norm_num) ht
  have hLog₀ : 0 ≤ Real.log (2 + 2 / t) := Real.log_nonneg (by linarith)
  have hScale₀ : 0 ≤ scalarSymbolScale t := mul_nonneg hS₀.le (Real.sqrt_nonneg _)
  change ‖directionalJet u n (fun l => inverseWhiteFactor c.hbar sc l * actualSymbol c cut (Q l) b) k‖ ≤ _
  rw [directionalJet_congr u n hExpand, jet_sum J u k n (fun i _ => hTermAt i)]
  calc
    _ ≤ ∑ _ ∈ J, B n * Real.log (2 + 2 / t) * scalarSymbolScale t ^ n := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      have hSi : scale cut i ≤ 2 / t := by
        apply (le_div_iff₀ ht).mpr
        have hUpper := (cut.support (hJ i hi).1).2
        exact ((mul_le_mul_of_nonneg_left hRt (scale_pos cut i).le).trans hUpper.le).trans_eq (by ring)
      have hLog : Real.log (2 + scale cut i) ≤ Real.log (2 + 2 / t) :=
        Real.log_le_log (by linarith [scale_pos cut i]) (by linarith)
      have hSqrt := Real.sqrt_le_sqrt hLog
      have hSc : scale cut i * Real.sqrt (Real.log (2 + scale cut i)) ≤ scalarSymbolScale t :=
        mul_le_mul hSi hSqrt (Real.sqrt_nonneg _) hS₀.le
      refine (hTerm i n k p u b (hJ i hi) hu).trans ?_
      rw [Real.sq_sqrt (Real.log_nonneg (by linarith [scale_pos cut i]))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hLog (hB n))
        (pow_le_pow_left₀ (mul_nonneg (scale_pos cut i).le (Real.sqrt_nonneg _)) hSc _)
        (pow_nonneg (mul_nonneg (scale_pos cut i).le (Real.sqrt_nonneg _)) _)
        (mul_nonneg (hB n) hLog₀)
    _ = (J.card : ℝ) * (B n * Real.log (2 + 2 / t) * scalarSymbolScale t ^ n) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_assoc (2 : ℝ), mul_assoc (2 : ℝ)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard)
        (mul_nonneg (mul_nonneg (hB n) hLog₀) (pow_nonneg hScale₀ _))

private def outgoingAngularDensity (H : Harmonics) (m : ModeIndex) (b : Component) (x : Space3) : ℂ :=
  (Real.sqrt (2 * Real.pi) : ℂ) * retainedAngularDensity H m b x

private theorem outgoingAngularDensity_smoothAt (H : Harmonics) (m : ModeIndex) (b : Component)
    {x : Space3} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (outgoingAngularDensity H m b) x :=
  contDiffAt_const.mul (retainedAngularDensity_smoothAt H m b hx)

private theorem outgoingAngularDensity_homogeneous (H : Harmonics) (m : ModeIndex) (b : Component) :
    Homogeneous (-1) (outgoingAngularDensity H m b) := by
  intro r hr x hx
  unfold outgoingAngularDensity
  rw [retainedAngularDensity_homogeneous H m b r hr x hx, Complex.real_smul, Complex.real_smul]
  ring

/-- The scalar inverse white factor and the retained angular density
of the actual outgoing mode. The normalized Cartesian taper and the
two signed distance spectra are factored out. -/
def scalarOutgoingAngularSymbol {c : Constants} (A : Shear c) (H : Harmonics) (m : ModeIndex)
    (j : Component) (q : Plane) : ℂ :=
  conj (∑ b : Spins 3, if (b 1,b 2) = (sc,j) then
    (inverseWhiteFactor c.hbar sc q.1 * A.K (translatedTriple (q.1 + q.2, q.2)) b) *
      outgoingAngularDensity H m (b 0) (-(q.1+q.2)) else 0)

/-- This factorization leaves both distance phases on the literal
radius used by the outgoing representative. -/
theorem scalarOutgoingSpectrum_factor {c : Constants} (A : Shear c) (T : Taper)
    (s : Set ℝ) (H : Harmonics) (m : ModeIndex) (a : ℝ → ℂ) (imaginary : Bool)
    (j : Component) (q : Plane) :
    scalarOutgoingSpectrum A T s H m a imaginary j q =
      (scalarOutgoingAngularSymbol A H m j q * cartesianTaper T (q.1+q.2)) *
        (distanceSpectrum s m imaginary false a ‖q.1+q.2‖ +
          distanceSpectrum s m imaginary true a ‖q.1+q.2‖) := by
  let U := inverseWhiteFactor c.hbar sc q.1
  let Y := q.1 + q.2
  let P := cartesianTaper T Y
  have hU : conj U = U := by
    change conj (slotWeight c.hbar true q.1 : ℂ) = _
    exact Complex.conj_ofReal _
  have hP : conj P = P := by simp [P, cartesianTaper]
  have hNorm : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hFactor (b : Component) : retainedFactor T H m (-Y) b =
      outgoingAngularDensity H m b (-Y) * P := by
    simp only [P, outgoingAngularDensity, retainedAngularDensity, retainedFactor,
      cartesianTaper, norm_neg]
    field_simp [hNorm]
  unfold scalarOutgoingSpectrum outgoingModeRepresentative
  rw [← mul_assoc]
  congr 1
  change U * conj (∑ b : Spins 3, if (b 1,b 2) = (sc,j) then
    A.K (translatedTriple (Y,q.2)) b * retainedFactor T H m (-Y) (b 0) else 0) =
      scalarOutgoingAngularSymbol A H m j q * P
  unfold scalarOutgoingAngularSymbol
  rw [← hU, ← hP, ← map_mul, ← map_mul]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : (b 1,b 2) = (sc,j)
  · simp only [hb, ite_true, hFactor]
    ring
  · simp [hb]

private theorem scalarAngularTerm_data {c : Constants} {A : Shear c}
    (hK : A.K = actualSymbol c A.cut) (H : Harmonics) (m : ModeIndex)
    {t : ℝ} (ht : 0 < t) {k p : Space3} (hk : (k,p) ∈ outgoingCutWindow t) :
    (∀ b : Spins 3, ContDiffAt ℝ ∞
      (fun l => inverseWhiteFactor c.hbar sc l * A.K (translatedTriple (l+p,p)) b) k) ∧
    (∀ b : Spins 3, ContDiffAt ℝ ∞ (fun l => outgoingAngularDensity H m (b 0) (-(l+p))) k) := by
  have h1 := (outgoingCutWindow_bounds hk).1.1
  have hk₀ := norm_pos_iff.mp ((outgoingCutWindow_floor_pos ht).trans_le h1)
  have hRet := norm_pos_iff.mp (ht.trans_le hk.1)
  have hLeg (i : Fin 3) : translatedTriple (k+p,p) i ≠ 0 :=
    norm_pos_iff.mp ((outgoingCutWindow_floor_pos ht).trans_le (hk.2 i).1)
  refine ⟨fun b => ?_, fun b => ?_⟩
  · simp only [hK]
    have hQ : ContDiffAt ℝ ∞ (fun l : Space3 => translatedTriple (l+p,p)) k :=
      translatedTriple_smooth.contDiffAt.comp k
        ((contDiffAt_id.add contDiffAt_const).prodMk contDiffAt_const)
    exact (scalarWhite_smoothAt c hk₀).mul (ContDiffAt.comp (g := fun q => actualSymbol c A.cut q b) k
      (actualSymbol_contDiffAt c A.cut b hLeg) hQ)
  · exact ContDiffAt.comp (g := outgoingAngularDensity H m (b 0)) k
      (outgoingAngularDensity_smoothAt H m (b 0) (neg_ne_zero.mpr hRet))
      (contDiffAt_id.add contDiffAt_const).neg

private theorem scalarOutgoingAngularSymbol_smoothAt {c : Constants} {A : Shear c}
    (hK : A.K = actualSymbol c A.cut) (H : Harmonics) (m : ModeIndex)
    {t : ℝ} (ht : 0 < t) {k p : Space3} (hk : (k,p) ∈ outgoingCutWindow t) (j : Component) :
    ContDiffAt ℝ ∞ (fun l : Space3 => scalarOutgoingAngularSymbol A H m j (l,p)) k := by
  obtain ⟨hRaw, hAng⟩ := scalarAngularTerm_data hK H m ht hk
  let f := fun (b : Spins 3) (l : Space3) => if (b 1,b 2) = (sc,j) then
    (inverseWhiteFactor c.hbar sc l * A.K (translatedTriple (l+p,p)) b) *
      outgoingAngularDensity H m (b 0) (-(l+p)) else 0
  have hf (b : Spins 3) : ContDiffAt ℝ ∞ (f b) k := by
    by_cases hb : (b 1,b 2) = (sc,j)
    · simpa only [f, hb, ite_true] using (hRaw b).mul (hAng b)
    · simpa only [f, hb, ite_false] using
        (contDiffAt_const (c := (0 : ℂ)) (𝕜 := ℝ) (n := ∞) (x := k))
  change ContDiffAt ℝ ∞ (fun l : Space3 => conj (∑ b, f b l)) k
  exact RCLike.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp k
    (ContDiffAt.sum fun b _ => hf b)

private theorem scalarAngularBudget_nonneg {C : ℕ → ℝ} (hC : ∀ n, 0 ≤ C n)
    {t : ℝ} (ht : 0 < t) (n : ℕ) : 0 ≤ scalarAngularBudget C t n := by
  unfold scalarAngularBudget scalarSymbolScale
  have hS : 0 < 2 / t := div_pos (by norm_num) ht
  have hLog : 0 ≤ Real.log (2 + 2 / t) := Real.log_nonneg (by linarith)
  exact mul_nonneg (mul_nonneg (mul_nonneg (hC n) (inv_nonneg.mpr ht.le)) hLog)
    (pow_nonneg (mul_nonneg hS.le (Real.sqrt_nonneg _)) _)

private theorem scalarOutgoingAngularSymbol_jet_le {c : Constants} {A : Shear c}
    (hK : A.K = actualSymbol c A.cut) (H : Harmonics) (m : ModeIndex) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ {t : ℝ}, 0 < t →
      ∀ (k p u : Space3) (j : Component) (n : ℕ), (k,p) ∈ outgoingCutWindow t → ‖u‖ = 1 →
      ‖directionalJet u n (fun l => scalarOutgoingAngularSymbol A H m j (l,p)) k‖ ≤
        scalarAngularBudget C t n := by
  obtain ⟨B, hB, hRaw⟩ := whiteRaw_jet_le c A.cut
  choose D hD hDensity using fun (b : Component) (n : ℕ) =>
    homogeneous_jet_le (-1) (fun _ h => outgoingAngularDensity_smoothAt H m b h)
      (outgoingAngularDensity_homogeneous H m b) n
  let G := fun n => ∑ b, D b n
  have hG (n : ℕ) : 0 ≤ G n := Finset.sum_nonneg fun b _ => hD b n
  let C := fun n => ∑ _ : Spins 3, leibnizConstant B G n
  refine ⟨C, fun n => Finset.sum_nonneg fun _ _ => leibnizConstant_nonneg hB hG n, ?_⟩
  intro t ht k p u j n hk hu
  have hRad := (outgoingCutWindow_bounds hk).2.2
  have hRet₀ : -(k+p) ≠ 0 := neg_ne_zero.mpr (norm_pos_iff.mp (ht.trans_le hRad.1))
  have hS₀ : 0 < 2 / t := div_pos (by norm_num) ht
  have hS : 1 ≤ 2 / t := (le_div_iff₀ ht).mpr (by linarith [hRad.1, hRad.2])
  have hL : 1 ≤ Real.sqrt (Real.log (2 + 2 / t)) := by
    have hLog := log_two_add_scale_ge_one hS
    exact (Real.le_sqrt zero_le_one (zero_le_one.trans hLog)).mpr (by simpa using hLog)
  let Z := scalarSymbolScale t
  have hInv : t⁻¹ ≤ Z :=
    (by rw [div_eq_mul_inv]; linarith [inv_nonneg.mpr ht.le] : t⁻¹ ≤ 2 / t).trans
      (le_mul_of_one_le_right hS₀.le hL)
  have hZ : 0 ≤ Z := (inv_nonneg.mpr ht.le).trans hInv
  let Q := Real.log (2 + 2 / t)
  have hQ : 0 ≤ Q := zero_le_one.trans (log_two_add_scale_ge_one hS)
  let Raw := fun (b : Spins 3) (l : Space3) =>
    inverseWhiteFactor c.hbar sc l * A.K (translatedTriple (l+p,p)) b
  let Ang := fun (b : Spins 3) (l : Space3) => outgoingAngularDensity H m (b 0) (-(l+p))
  obtain ⟨hRawAt, hAngAt⟩ := scalarAngularTerm_data hK H m ht hk
  have hLeg (i : Fin 3) : translatedTriple (k+p,p) i ≠ 0 :=
    norm_pos_iff.mp ((outgoingCutWindow_floor_pos ht).trans_le (hk.2 i).1)
  have hR (b : Spins 3) (n : ℕ) : ‖directionalJet u n (Raw b) k‖ ≤ (B n * Q) * Z ^ n := by
    simpa only [Raw, hK] using hRaw ht k p u n b hRad.1 hLeg hu
  have hA (b : Spins 3) (n : ℕ) : ‖directionalJet u n (Ang b) k‖ ≤ (G n * t⁻¹) * Z ^ n := by
    have hAt := outgoingAngularDensity_smoothAt H m (b 0) hRet₀
    change ‖directionalJet u n (fun l => outgoingAngularDensity H m (b 0) (-(l+p))) k‖ ≤ _
    rw [jet_neg_add_const u k p n hAt]
    have hb := hDensity (b 0) n (-u) (-(k+p)) (by simpa only [norm_neg] using hu) hRet₀
    rw [show -1 - (n : ℝ) = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, ← inv_pow, norm_neg, pow_succ, ← mul_assoc] at hb
    have hh := inv_anti₀ ht hRad.1
    refine hb.trans ?_
    have hh₀ := inv_nonneg.mpr (norm_nonneg (k + p))
    calc
      _ = (D (b 0) n * ‖k+p‖⁻¹) * ‖k+p‖⁻¹ ^ n := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul (Finset.single_le_sum (fun b _ => hD b n) (Finset.mem_univ (b 0))) hh hh₀ (hG n))
        (pow_le_pow_left₀ hh₀ (hh.trans hInv) _) (pow_nonneg hh₀ _) (mul_nonneg (hG n) (inv_nonneg.mpr ht.le))
  let f := fun (b : Spins 3) (l : Space3) => if (b 1,b 2) = (sc,j) then Raw b l * Ang b l else 0
  have hf (b : Spins 3) : ContDiffAt ℝ ∞ (f b) k := by
    by_cases hb : (b 1,b 2) = (sc,j)
    · simpa only [f, hb, ite_true] using (hRawAt b).mul (hAngAt b)
    · simpa only [f, hb, ite_false] using (contDiffAt_const (c := (0 : ℂ)) (𝕜 := ℝ) (n := ∞) (x := k))
  have hj (b : Spins 3) : ‖directionalJet u n (f b) k‖ ≤
      leibnizConstant B G n * t⁻¹ * Q * Z ^ n := by
    by_cases hb : (b 1,b 2) = (sc,j)
    · simp only [f, hb, ite_true]
      refine (directionalJet_mul_le u k n (hRawAt b) (hAngAt b) hZ
        (fun l => mul_nonneg (hB l) hQ) (hR b) (hA b)).trans_eq ?_
      congr 1
      simp only [leibnizConstant, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · have hz : directionalJet u n (fun _ : Space3 => (0 : ℂ)) k = 0 := by
        cases n with
        | zero => rfl
        | succ n => exact positive_jet_of_const u k n.succ_ne_zero 0
      simp only [f, hb, ite_false, hz, norm_zero]
      exact scalarAngularBudget_nonneg (leibnizConstant_nonneg hB hG) ht n
  change ‖directionalJet u n (fun l => conj (∑ b, f b l)) k‖ ≤ _
  rw [jet_conj u k n (ContDiffAt.sum fun b _ => hf b),
    Complex.norm_conj, jet_sum Finset.univ u k n (fun b _ => hf b)]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => hj b)).trans_eq ?_
  simp only [scalarAngularBudget, C, Finset.sum_mul, Q, Z]

/-- The scalar mixed spectator budget with the symbol coefficient made
explicit. C is uniform in the taper, radius floor, spectator spin,
distance data and direction. P is the normalized Cartesian taper
budget and E is the separate distance budget. -/
theorem scalarOutgoingSpectrum_mixedSpectatorJetSq_rates
    {c : Constants} {A : Shear c} (hK : A.K = actualSymbol c A.cut) (H : Harmonics) (m : ModeIndex) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ (T : Taper), ContDiff ℝ ∞ T.χ → ∀ {t : ℝ}, 0 < t → tsupport T.χ ⊆ Ici t →
      ∀ (P : ℕ → ℝ), ScalarTaperJetBudget T t P →
      ∀ {s : Set ℝ}, MeasurableSet s → ∀ {D : ℝ}, s ⊆ closedBall (0 : ℝ) D →
      ∀ {a : ℝ → ℂ}, IntegrableOn a s → ∀ (imaginary : Bool) (E : ℕ → ℝ),
      OutgoingDistanceJetBudget s m a imaginary t E → ∀ (j : Component) (u : Space3) (n : ℕ),
      let F := scalarOutgoingSpectrum A T s H m a imaginary j
      let B := leibnizConstant (scalarAngularBudget C t) P
      (∀ p : Space3, Integrable (fun k => ‖directionalJet u n (fun l => F (l,p)) k‖)) ∧
      Integrable (fun p : Space3 => (∫ k : Space3, ‖directionalJet u n (fun l => F (l,p)) k‖) ^ 2) ∧
      mixedSpectatorJetSq F u n ≤
        (leibnizConstant B E n * ‖u‖ ^ n) ^ 2 * volume.real (closedBall (0 : Space3) 2) ^ 3 := by
  obtain ⟨C, hC, hAngular⟩ := scalarOutgoingAngularSymbol_jet_le hK H m
  refine ⟨C, hC, ?_⟩
  intro T hT t ht hBand P hP s hs D hsD a ha imaginary E hE j u n
  let F := scalarOutgoingSpectrum A T s H m a imaginary j
  let B := leibnizConstant (scalarAngularBudget C t) P
  have hC₀ := scalarAngularBudget_nonneg hC ht
  have hB := leibnizConstant_nonneg hC₀ hP.1
  have hF : ContDiff ℝ ∞ F :=
    scalarOutgoingSpectrum_smooth hK T hT ht hBand hs hsD H m ha imaginary j
  have hZero (k p : Space3) (hk : (k,p) ∉ outgoingCutWindow t) :
      directionalJet u n (fun l => F (l,p)) k = 0 :=
    scalarJet_zero_off_window hK T ht hBand s H m a imaginary j u k p n hk
  apply mixedSpectatorJetSq_le hF u n
  · intro k p hk
    apply hZero k p
    intro hwin
    obtain ⟨h1, h2, _⟩ := outgoingCutWindow_bounds hwin
    exact hk.elim (not_lt_of_ge h1.2) (not_lt_of_ge h2)
  · intro k p
    by_cases hk : (k,p) ∈ outgoingCutWindow t
    · have hSlice : ContDiff ℝ ∞ (fun l : Space3 => F (l,p)) :=
        hF.comp (contDiff_id.prodMk contDiff_const)
      apply jet_bound_of_unit hSlice.contDiffAt
      intro v hv
      have hRad := (outgoingCutWindow_bounds hk).2.2
      have hRet₀ := norm_pos_iff.mp (ht.trans_le hRad.1)
      let G := fun l : Space3 => scalarOutgoingAngularSymbol A H m j (l,p)
      let J := fun l : Space3 => cartesianTaper T (l+p)
      let V := fun x : Space3 => distanceSpectrum s m imaginary false a ‖x‖ +
        distanceSpectrum s m imaginary true a ‖x‖
      have hG : ContDiffAt ℝ ∞ G k := scalarOutgoingAngularSymbol_smoothAt hK H m ht hk j
      have hAdd : ContDiffAt ℝ ∞ (fun l : Space3 => l+p) k := contDiffAt_id.add contDiffAt_const
      have hJ₀ : ContDiffAt ℝ ∞ (cartesianTaper T) (k+p) :=
        ((Complex.ofRealCLM.contDiff.comp hT).contDiffAt.comp (k+p) (contDiffAt_norm ℝ hRet₀)).div_const _
      have hJ : ContDiffAt ℝ ∞ J k :=
        ContDiffAt.comp (g := cartesianTaper T) k hJ₀ hAdd
      have hV : ContDiffAt ℝ ∞ V (k+p) :=
        ((distanceSpectrum_contDiff hs hsD m imaginary false ha).contDiffAt.comp (k+p)
          (contDiffAt_norm ℝ hRet₀)).add
          ((distanceSpectrum_contDiff hs hsD m imaginary true ha).contDiffAt.comp (k+p)
            (contDiffAt_norm ℝ hRet₀))
      have hGJ (i : ℕ) : ‖directionalJet v i (fun l => G l * J l) k‖ ≤ B i := by
        simpa only [B, one_pow, mul_one] using directionalJet_mul_le v k i hG hJ
          zero_le_one hC₀ (fun l => by simpa only [one_pow, mul_one] using hAngular ht k p v j l hk hv)
          (fun l => by
            rw [one_pow, mul_one, show directionalJet v l J k =
              directionalJet v l (cartesianTaper T) (k+p) from jet_add_const v k p l hJ₀]
            exact hP.2 (k+p) v l hRad hv)
      have he : (fun l : Space3 => F (l,p)) = fun l => (G l * J l) * V (l+p) :=
        funext fun l => scalarOutgoingSpectrum_factor A T s H m a imaginary j (l,p)
      have hVAdd : ContDiffAt ℝ ∞ (fun l : Space3 => V (l+p)) k :=
        hV.comp k hAdd
      rw [he]
      simpa only [one_pow, mul_one] using directionalJet_mul_le v k n
        (hG.mul hJ) hVAdd zero_le_one hB
        (fun l => by simpa only [one_pow, mul_one] using hGJ l)
        (fun l => by
          rw [one_pow, mul_one, jet_add_const v k p l hV]
          exact hE.2 l (k+p) v hRad hv)
    · rw [hZero k p hk, norm_zero]
      exact mul_nonneg (leibnizConstant_nonneg hB hE.1 _)
        (pow_nonneg (norm_nonneg _) _)

/-- The literal terminal aperture supplies the taper jet budget at
its own positive band floor, with a constant independent of R and W. -/
theorem terminalAperture_scalarTaperJetBudget :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ (R W : ℝ) (hR : 0 < R) (hW : 1 ≤ W),
      ScalarTaperJetBudget (terminalAperture R W hR hW) ((2 * R * W ^ 12)⁻¹)
        (fun n => C n * (2 * R * W ^ 12) ^ n) := by
  choose Cr hCr C hC hAllow using terminalAperture_allowances
  refine ⟨C, hC, ?_⟩
  intro R W hR hW
  let T := terminalAperture R W hR hW
  have hW₀ := zero_lt_one.trans_le hW
  have hS : 0 ≤ 2 * R * W ^ 12 := by positivity
  refine ⟨fun n => mul_nonneg (hC n) (pow_nonneg hS _), fun x u n hx hu => ?_⟩
  by_cases hHi : ‖x‖ ≤ 2 * (W ^ 12 / R)
  · exact (hAllow n R W hR hW).2 u x hu ⟨hx.1,hHi⟩
  · have hSupp : tsupport (cartesianTaper T) ⊆ {x | ‖x‖ ≤ 2 * (W ^ 12 / R)} := by
      apply closure_minimal _ (isClosed_le continuous_norm continuous_const)
      intro y hy
      have hχ : T.χ ‖y‖ ≠ 0 := fun h => Function.mem_support.mp hy (by simp [cartesianTaper, h])
      exact ((terminalAperture_plateau R W hR hW).2.1
        (subset_tsupport _ (Function.mem_support.mpr hχ))).2
    have hZ : directionalJet u n (cartesianTaper T) x = 0 :=
      Function.notMem_support.mp
        (fun h => hHi (hSupp (directionalJet_support u n _ (subset_tsupport _ h))))
    rw [hZ, norm_zero]
    exact mul_nonneg (hC n) (pow_nonneg hS _)

end QG.Scalar.Evaporation.TerminalOutgoingScalarSymbolRates
