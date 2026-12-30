import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageCount
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramDyads

/-! Preservation of the frozen small-leg count through the ordered word
and the exterior guard. -/

noncomputable section
open MeasureTheory Set QG.Recognition
open scoped Classical Polynomial

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame QG.Scalar.Fields
open private realizedSectors from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection
open private trialOrderedRead_borel from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedReads
open private trialSoftSymbol from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier
open private trialOrderedLengthBound_nonneg from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedSoft
open private trialOrderedOneGram trialOrderedReserveGram from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramWord
open private trialOrderedHeight trialOrderedBiasCorrection trialOrderedDamping trialOrderedGuard
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private trialOrderedExterior from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramShell

variable {c : Constants} (x : Realized c) {U : Set Space3} (hU : MeasurableSet U) (I : Set ℕ)

local notation "Q" => shellLegCountProjection x hU I

private theorem shellLegCount_commutes_diagonal (T : Op x.H) (f : ∀ n, Shell n → ℂ)
    (hT : ∀ n v, x.F.wave n (T v) =ᵐ[volume] fun k => f n k • x.F.wave n v k) :
    Commute T Q := by
  ext v : 1
  apply wave_extensionality x.F
  intro n
  filter_upwards [hT n (Q v), hT n v, shellLegCountProjection_wave x hU I n v,
    shellLegCountProjection_wave x hU I n (T v)] with k h₁ h₂ h₃ h₄
  change x.F.wave n (T (Q v)) k = x.F.wave n (Q (T v)) k
  rw [h₁, h₄, h₂, h₃]
  split_ifs <;> simp

private theorem trialOrderedRead_legCount (F : Profiles) (j : ℕ) (q r h : ℝ)
    {f : ℝ × ℝ × ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B) :
    Commute (trialOrderedRead x F j q r h f B) Q := by
  apply shellLegCount_commutes_diagonal x hU I
  intro n v
  exact (trialOrderedMeasurement (c := c) F j q r h).spectral_bounded (realizedSectors x)
    (trialOrderedRead_borel hf hB) n v

private theorem trialPolynomial_commutes {H : Hilbert} {T R : Op H}
    (h : Commute T R) (p : ℝ[X]) : Commute (Polynomial.aeval T p) R := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_left hq
  | monomial n b =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (h.pow_left n).smul_left b

private theorem trialOrderedPhysicalCopy_legCount (F : Profiles) (j : ℕ) (q r h : ℝ)
    {a : ℝ} (ha : 0 < a) (p : ℝ[X]) (bias gamma beta : ℝ)
    {M E₀ Eν : Op x.H} (hM : Commute M Q) (hE₀ : Commute E₀ Q) (hEν : Commute Eν Q) :
    Commute (trialOrderedPhysicalCopy x F j q r h a p bias gamma beta M E₀ Eν) Q := by
  let hJ := trialOrderedRead_legCount x hU I F j q r h (trialOrderedSineSymbol_measurable a) zero_le_one
  let hK := trialOrderedRead_legCount x hU I F j q r h (trialOrderedCosineSymbol_measurable a) zero_le_one
  let hU₀ := trialOrderedRead_legCount x hU I F j q r h (trialOrderedDefectSymbol_measurable a h) zero_le_one
  let hA := trialOrderedRead_legCount x hU I F j q r h (trialOrderedSubtractionSymbol_measurable a) zero_le_one
  let hC := trialOrderedRead_legCount x hU I F j q r h (trialOrderedLengthSymbol_measurable a h)
    (trialOrderedLengthBound_nonneg h a ha)
  have hp := trialPolynomial_commutes (hM.add_left hC) p
  have hw : Commute (trialOrderedPhysicalGate x F j q r h a p M) Q :=
    (hJ.pow_left 2).add_left ((((hK.mul_left hU₀).mul_left hp).mul_left hU₀).mul_left hK)
  have hw' := (Commute.one_left Q).sub_left hw
  have hMed := (((hM.smul_left bias).sub_left (hE₀.smul_left beta)).sub_left
    ((hA.mul_left hEν).mul_left hA))
  exact (hM.sub_left (((hw'.mul_left hM).mul_left hw').smul_left gamma)).add_left
    ((hw.mul_left hMed).mul_left hw)

variable (F : Profiles) (j : ℕ) (hj : 3 ≤ j)
variable {a : ℝ} (ha : 0 < a) {r : ℝ} (hr : 1 ≤ r) {b : ℝ}
variable (hb : 0 < b) (hb' : b ≤ (j : ℝ)^18) (p H : ℝ[X]) (L : ℝ) (hL : 0 < L)
variable (ps : List TrialRealTaylorTerm) {e : ℝ}
variable (he : r * e ^ (-4 : ℤ) ≤ Real.exp (-(j : ℝ)^4))

local notation "Qe" => shellLegCountProjection x (trialSmallLegRegion_measurable c e) I

include he in
private theorem trialOrderedGramCopy_legCount {q : ℝ} (hq : 1 ≤ q) :
    Commute (trialOrderedGramCopy x F j hj ha hr hb hb' p H L hL ps hq) Qe := by
  unfold trialOrderedGramCopy trialOrderedEnergyCopy
  apply Commute.smul_left
  apply trialOrderedPhysicalCopy_legCount x (trialSmallLegRegion_measurable c e) I F j q r _ ha <;>
    apply Commute.smul_left
  · unfold trialOrderedPhysicalMass
    exact (trialPolynomial_commutes
      (trialStagePhysicalTaylorWick_legCount x F j hj ha hq hr he I L hL _ ps) p).smul_left _
  · unfold trialOrderedOneGram
    exact trialStagePhysicalWeightedGram_legCount x F j hj ha hq hr he I L hL measurable_const _
  · unfold trialOrderedReserveGram
    exact trialStagePhysicalWeightedGram_legCount x F j hj ha hq hr he I L hL _ _

include he in
theorem trialOrderedGramSoft_legCount :
    Commute (trialOrderedGramSoft x F j hj ha hr hb hb' p H L hL ps) Qe := by
  let hJ := trialOrderedRead_legCount x (trialSmallLegRegion_measurable c e) I F
    j 1 r (trialOrderedHeight b) (trialOrderedSineSymbol_measurable a) zero_le_one
  have h₁ := trialOrderedGramCopy_legCount x I F j hj ha hr hb hb' p H L hL ps he (q := 1) le_rfl
  have h₂ := trialOrderedGramCopy_legCount x I F j hj ha hr hb hb' p H L hL ps he
    (q := 2) (by norm_num)
  exact h₁.add_left (((hJ.mul_left (h₁.sub_left h₂)).mul_left hJ).smul_left (1/7 : ℝ))

section Shell

variable {M : UpperMesh} (d : Design c M) {a' : ℝ} {m : ℕ} (A : Data x d.windows a' m)
  (i : ℕ) {ζ : ℝ → ℝ} (hζ : Measurable ζ)

theorem trialOrderedGramShell_legCount {T : Op x.H} (hT : Commute T Q) :
    Commute (trialOrderedGramShell x hζ d A i T) Q := by
  have hM := shellLegCount_commutes_diagonal x hU I _ _
    (trialSoftMultiplier_wave x d A.profiles A.a_pos A.carrierStart i)
  have hG := shellLegCount_commutes_diagonal x hU I _ _
    (trialOrderedStrongGuard_wave x a' (scale i) hζ)
  have h := hM.mul_left hG
  exact ((h.mul_left hT).mul_left h).smul_left (scale i)

end Shell

end QG.Scalar.Scattering
