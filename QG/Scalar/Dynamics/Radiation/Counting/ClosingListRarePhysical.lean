import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareOriented
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingNonlinearCarried
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingVacuumInstalled
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockCompensated
import QG.Scalar.Fields.Returns.Closing.RareReturnComplementGraph

/-! The marked two-kick comparison with the literal compensated clock as
its remaining graph estimate. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private graphBound_add_rare graphBound_radius_rare from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion
open private subpower_zero_add from QG.Scalar.Fields.Returns.Closing.RareReturnFilteredColumn
open private assigned_spectral_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnComplementGraph

variable {c : Constants} {x : Realized c}

/-- The scaled carry in the physical spectral coordinates at one fixed
incident graph order. -/
def ClosingListRareScaledCarry (x : Realized c) : Prop :=
  ∃ p M : ℝ, 0 ≤ M ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {v y : x.H.E},
    let D := (x.F.scaling L).symm
    Graph (x.F.energy.power p) (D v) y →
      x.F.energy.graphBound (1/2) (D (x.energyMap (x.J v))) (M*‖y‖)

/-- The inverse-dilated ordinary drift from the two dated kicks. -/
def closingList_driftAmplitude (A : Shear c) (z : Label) (T L : ℝ) : Amp :=
  let t := L*T
  let g := L • dilate L (amplitude c.hbar z)
  let q := freeFlight t g
  let τ := -1 / c.hbar
  let X := configuration ((A.form (shift q)).drift (-τ)) +
    freeFlight t (configuration ((A.form (shift g)).drift τ))
  L⁻¹ • dilate L⁻¹ X

private theorem closingList_driftAmplitude_valid (A : Shear c) (z : Label) (T : ℝ)
    {L : ℝ} (hL : 0 < L) : Amplitude (closingList_driftAmplitude A z T L) :=
  line_valid (dilate_valid (inv_pos.mpr hL)
    (amplitude_add (config_valid _) (freeFlight_valid _ (config_valid _)))) _

open Classical in
/-- The required clock centre supplies precisely the part of the canonical
single missing from the carried free drift. -/
def closingList_clockCentre (A : Shear c) (S : Sectors x.H) (z : Label)
    (T L b : ℝ) (single : x.H.E) : x.H.E :=
  let F := closingList_driftAmplitude A z T L
  let v := if h : Amplitude F then closingList_pulseSingle S h else 0
  let D := (x.F.scaling L).symm
  let V := (x.J.trans x.energyMap).trans D
  ((L*b^2 : ℝ) : ℂ) • (single - V (D.symm v))

/-- The compensated physical clock before estimating its signed sources. -/
def closingList_clockResidual (w : Field x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (z : Label) (hz : Annular (amplitude c.hbar z))
    (T L b : ℝ) (centre : x.H.E) : x.H.E :=
  let t := L*T
  let g := L • dilate L (amplitude c.hbar z)
  let q := freeFlight t g
  let D := (x.F.scaling L).symm
  let V := (x.J.trans x.energyMap).trans D
  let d := closingPulse c T z hz
  let Y := A.W S B (-((b : ℂ) • q)) (x.F.free t (A.W S B ((b : ℂ) • g) S.vac))
  let phase := rareReturn_centeredFreePhase A S B z T L b
  let pair := D.symm (rareReturn_centeredFreeColumn A S B z T L)
  let exit := D (x.energyMap (exitRun w d L b x.o))
  phase⁻¹ • exit - V (phase⁻¹ • Y) -
    (b : ℂ) • (rareReturn_exitDerivative w d L - V pair) - centre

private theorem closingList_vacuum_of_clockCentre {f : Factors x} (hAssigned : Assigned x f)
    (A : Shear c) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (T : ℝ)
    (hCarry : ClosingListRareScaledCarry x) :
    ∃ K ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {b : ℝ}, L*b^2 ≤ 1 → ∀ single : x.H.E,
      let P := rareReturn_closing_restoreDisplacement A S z T L b
      let D := (x.F.scaling L).symm
      let V := (x.J.trans x.energyMap).trans D
      let s := L*b^2
      x.F.energy.graphBound (1/2)
        (V (P S.vac) + closingList_clockCentre A S z T L b single - x.F.o - (s : ℂ) • single)
        (K*s^2) := by
  obtain ⟨K, hK, hVac⟩ := rareReturn_closing_vacuum_price_of_scaled_carry A S hF hAssigned z hz T hCarry
  refine ⟨K, hK, fun {L} hL {b} hs single => ?_⟩
  obtain ⟨v, hv, hv₀, hGraph⟩ := hVac hL hs
  have hValid := closingList_driftAmplitude_valid A z T (zero_lt_one.trans_le hL)
  obtain ⟨hv', hv'₀⟩ := closingList_pulseSingle_spec S hValid
  have hEq : closingList_pulseSingle S hValid = v := by
    apply S.ext
    intro m
    by_cases hm : m = 1
    · subst m
      exact hv'.trans hv.symm
    · exact (hv'₀ m hm).trans (hv₀ m hm).symm
  dsimp only [closingList_clockCentre, rareReturn_closing_restoreDisplacement]
  rw [dite_eq_left hValid, hEq, smul_sub]
  convert hGraph using 1
  abel

/-- The compensated clock estimate at the exact carried drift centre
implies the oriented pulse. The free, map, displaced pair and vacuum
estimates use only the registered scaled carry. -/
theorem closingList_rareOriented_of_clock {f : Factors x} (hAssigned : Assigned x f)
    (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (hx : x.θ.boundary = A.boundary S B)
    (e : Canonical.Background x) (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z))
    (hscalar : ScalarOnly (amplitude c.hbar z)) (G : RareGapCut)
    {r : Amp} (hr : Canonical.ReturnWave e (closingPulse c T z hz) r)
    {L b : ℕ → ℝ} (hsmall : SmallSignal L b) (hs : Tendsto (countScale L b) atTop (𝓝 0))
    (hCarry : ClosingListRareScaledCarry x)
    (hOpening : ∃ E : ℕ → ℝ, subpower atTop L E 0 ∧ ∀ᶠ n in atTop,
      x.F.energy.graphBound (1/2) (rareReturn_exitDerivative w (closingPulse c T z hz) (L n) -
        rareReturn_filteredPairColumn S (closingPulse c T z hz) (closingPulse_closing c T z hz) G (L n))
        (E n / L n))
    (hClock : ∃ (C : ℝ) (I ε : ℕ → ℝ), subpower atTop L I 0 ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        let s := countScale L b n
        let centre := closingList_clockCentre A S z T (L n) (b n) (closingList_pulseSingle S hr.1)
        x.F.energy.graphBound (1/2) (closingList_clockResidual w A S B z hz T (L n) (b n) centre)
          (C*s^2 + |I n| * (|b n|/L n + |b n| * s) + |ε n| * (|b n| + |s|))) :
    ClosingListPulseOriented w S (closingPulse c T z hz) r L b := by
  let d := closingPulse c T z hz
  refine closingList_rareOriented_of_halfOrder w S hF d (closingPulse_closing c T z hz) G hr.1
    hsmall hs hOpening ?_
  obtain ⟨C, I, ε, hI, hε, hClock⟩ := hClock
  obtain ⟨K, _, hVac⟩ := closingList_vacuum_of_clockCentre hAssigned A S hF z hz T hCarry
  obtain ⟨p, M, hM, hCarry⟩ := hCarry
  have hL : ∀ᶠ n in atTop, 1 ≤ L n := hsmall.1.eventually (eventually_ge_atTop _)
  obtain ⟨Em, hEm, hMap⟩ := rareReturn_closing_map_price_of_scaled_carry A S B hF hx z hz hscalar T L b
    hsmall hs ⟨p, M, hM, hL.mono fun _ hl _ hy => hCarry hl hy⟩
  obtain ⟨Ep, hEp, hPair⟩ := rareReturn_closing_pair_price_of_scaled_carry A S B hF hx z hz hscalar T L b
    hsmall hs ⟨p, M, hM, hL.mono fun _ hl _ hy => hCarry hl hy⟩
  obtain ⟨Ef, hEf, hFree⟩ := rareReturn_closing_nonlinear_positive_ideal A S B hx z hz hscalar T L b hsmall hs
  let F n := (|I n| + |Ep n|) + (|Em n| + |Ef n|)
  have hFprice : subpower atTop L F 0 := by
    have h₁ (n : ℕ) : abs (|I n| + |Ep n|) = |I n| + |Ep n| := abs_of_nonneg (by positivity)
    have h₂ (n : ℕ) : abs (|Em n| + |Ef n|) = |Em n| + |Ef n| := abs_of_nonneg (by positivity)
    simpa only [F, h₁, h₂] using subpower_zero_add hsmall.1
      (subpower_zero_add hsmall.1 hI hEp) (subpower_zero_add hsmall.1 hEm hEf)
  refine ⟨C+K, F, ε, hFprice, hε, ?_⟩
  filter_upwards [hL, hClock, hMap, hPair, hFree, hs.eventually (ge_mem_nhds zero_lt_one)]
    with n hLn hClock hMap hPair hFree hsn
  let s := countScale L b n
  let base := |b n|/L n + b n^2 + |b n| *s
  let phase := rareReturn_centeredFreePhase A S B z T (L n) (b n)
  let P := rareReturn_closing_restoreDisplacement A S z T (L n) (b n)
  let R := rareReturn_closing_compensatedRemainder A S B z T (L n) (b n)
  let D := (x.F.scaling (L n)).symm
  let V := (x.J.trans x.energyMap).trans D
  let single := closingList_pulseSingle S hr.1
  let centre := closingList_clockCentre A S z T (L n) (b n) single
  let pair := D.symm (rareReturn_centeredFreeColumn A S B z T (L n))
  have hl := zero_lt_one.trans_le hLn
  have hs₀ : 0 ≤ s := mul_nonneg hl.le (sq_nonneg _)
  obtain ⟨a, _, _, hDeriv, hFree⟩ := hFree
  have ha : rareReturn_centeredFreeColumn A S B z T (L n) = a := hDeriv.deriv
  obtain ⟨_, y, hy, hyN⟩ := hFree (b n) le_rfl
  have hDR : x.F.energy.graphBound (1/2) (D R) (Ef n * (b n^2 + |b n| *s)) := by
    refine ⟨y, ?_, hyN⟩
    dsimp only [D, R, rareReturn_closing_compensatedRemainder]
    have hVV : ((S.fock c.hbar).scaling (L n)).symm S.vac = S.vac :=
      (S.scaling (L n)).symm_apply_eq.mpr (S.scaling_vac hl).symm
    rw [hF, ha]
    simp only [map_sub, map_add, map_smul, hVV, LinearIsometryEquiv.symm_apply_apply]
    change Graph ((S.fock c.hbar).energy.power (1/2))
      (phase⁻¹ • rareReturn_centeredFreeWord A S B z T (L n) (b n) - (S.vac + (b n : ℂ) • a)) y
    rw [rareReturn_centeredFreePhase_apply A S B z T (L n) (b n)]
    exact hy
  have hRest := rareReturn_closing_restore_graph w A S B z hz (L n) T (b n) (1/2)
    phase pair single centre hClock (hVac hLn hsn single) hPair
  have hAll := graphBound_add_rare (graphBound_add_rare hRest hMap) hDR
  have hA : ∀ u : x.H.E, (u - V (P R)) + (V (P R) - D R) + D R = u := fun u => by abel
  change x.F.energy.graphBound (1/2)
    ((phase⁻¹ • D (x.energyMap (exitRun w d (L n) (b n) x.o)) - x.F.o -
      ((s : ℂ) • single + (b n : ℂ) • rareReturn_exitDerivative w d (L n)) - V (P R)) +
        (V (P R) - D R) + D R) _ at hAll
  rw [hA] at hAll
  refine ⟨phase⁻¹, by simp only [phase, norm_inv, rareReturn_centeredFreePhase_norm, inv_one], ?_⟩
  rw [closingSpectralRun_vacuum w d (assigned_spectral_vacuum hAssigned) hl]
  apply graphBound_radius_rare hAll
  have hBase₀ : 0 ≤ |b n|/L n := div_nonneg (abs_nonneg _) hl.le
  have hBase₁ : 0 ≤ b n^2 + |b n| *s := by positivity
  have hA₁ : |b n|/L n + |b n| *s ≤ base := by dsimp [base]; linarith [sq_nonneg (b n)]
  have hA₂ : |b n| *s ≤ base := by dsimp [base]; linarith [sq_nonneg (b n)]
  have hA₃ : b n^2 + |b n| *s ≤ base := by dsimp [base]; linarith
  rw [abs_of_nonneg (show 0 ≤ F n by positivity)]
  calc
    _ = (C+K)*s^2 + |ε n| * (|b n| + |s|) +
        (|I n| *(|b n|/L n + |b n| *s) + Ep n*(|b n| *s)) +
        (Em n*(b n^2 + |b n| *s) + Ef n*(b n^2 + |b n| *s)) := by
      dsimp only [s, countScale]
      ring
    _ ≤ (C+K)*s^2 + |ε n| * (|b n| + |s|) + (|I n| *base + |Ep n| *base) +
        (|Em n| *base + |Ef n| *base) := by
      refine add_le_add (add_le_add le_rfl (add_le_add
        (mul_le_mul_of_nonneg_left hA₁ (abs_nonneg _))
        (mul_le_mul (le_abs_self _) hA₂ (by positivity) (abs_nonneg _)))) ?_
      exact add_le_add (mul_le_mul (le_abs_self _) hA₃ hBase₁ (abs_nonneg _))
        (mul_le_mul (le_abs_self _) hA₃ hBase₁ (abs_nonneg _))
    _ = _ := by dsimp only [F, base, s]; ring

end QG.Scalar.Dynamics.Radiation
