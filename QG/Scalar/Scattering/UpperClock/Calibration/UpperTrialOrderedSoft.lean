import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedReads
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialReserveEnergy
import QG.Scalar.Fields.Transfers.MovingOrderedWaitSoftDecay
import QG.Scalar.Fields.Transfers.MovingOrderedWaitSlackPolynomial

/-! The ordered soft word with the separate physical measurements and
Wick rows of its two lower-edge copies. -/

noncomputable section
open MeasureTheory Set
open scoped Polynomial

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open QG.Scalar.Fields
open private trialOrderedMeasuredAngle from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasurements
open private softLambda from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier

variable {c : Constants} (x : Realized c) (F : Profiles) (j : ℕ) (q r h a : ℝ)

/-- The length correction on the whole occupation carrier has this
finite bound, independently of the physical radius and occupations. -/
def trialOrderedLengthBound : ℝ := (8*a)^2 * (16*a+a/h^2)

private theorem trialOrderedLengthBound_nonneg (ha : 0 < a) :
    0 ≤ trialOrderedLengthBound h a := by unfold trialOrderedLengthBound; positivity

local notation "R[" f "," B "]" => trialOrderedRead x F j q r h f B
local notation "J" => R[trialOrderedSineSymbol a,1]
local notation "K" => R[trialOrderedCosineSymbol a,1]
local notation "U" => R[trialOrderedDefectSymbol a h,1]
local notation "A" => R[trialOrderedSubtractionSymbol a,1]
local notation "C" => R[trialOrderedLengthSymbol a h,trialOrderedLengthBound h a]

private theorem trialOrderedAbsSine (z : ℝ × ℝ × ℝ) : |trialOrderedSineSymbol a z| ≤ 1 :=
  Real.abs_sin_le_one (trialOrderedMeasuredAngle a z)

private theorem trialOrderedAbsCosine (z : ℝ × ℝ × ℝ) : |trialOrderedCosineSymbol a z| ≤ 1 :=
  Real.abs_cos_le_one (trialOrderedMeasuredAngle a z)

private theorem trialOrderedAbsDefect (z : ℝ × ℝ × ℝ) :
    |trialOrderedDefectSymbol a h z| ≤ 1 :=
  (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le (Real.smoothTransition.le_one _)

private theorem trialOrderedAbsSubtraction (z : ℝ × ℝ × ℝ) :
    |trialOrderedSubtractionSymbol a z| ≤ 1 :=
  (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le (Real.smoothTransition.le_one _)

private theorem trialOrderedAbsLength (ha : 0 < a) (hr : 0 < r) (n : ℕ) (k : Shell n) :
    |trialOrderedLengthSymbol a h ((trialOrderedMeasurement (c := c) F j q r h).value n k)| ≤
      trialOrderedLengthBound h a :=
  trialOrderedLengthSymbol_bound ha (norm_nonneg _)
    (trialOrderedMeasuredMomentum_le F j q r k hr)

/-- The biased mass row enters the polynomial before either
noncommuting step; the length is the free reading of this same copy. -/
def trialOrderedPhysicalSlack (M : Op x.H) : Op x.H :=
  movingOrderedWait_slack M C

def trialOrderedPhysicalGate (p : ℝ[X]) (M : Op x.H) : Op x.H :=
  movingOrderedWait_slackGate p (trialOrderedPhysicalSlack x F j q r h a M) J K U

def trialOrderedPhysicalCopy (p : ℝ[X]) (bias gamma beta : ℝ) (M E₀ Eν : Op x.H) :
    Op x.H :=
  movingOrderedWait_softCopy bias gamma beta M (trialOrderedPhysicalGate x F j q r h a p M) A E₀ Eν

theorem trialOrderedPhysicalSlack_norm (ha : 0 < a) (M : Op x.H) :
    ‖trialOrderedPhysicalSlack x F j q r h a M‖ ≤ ‖M‖ + trialOrderedLengthBound h a :=
  (norm_add_le _ _).trans (add_le_add_right (trialOrderedRead_norm x F j q r h
    (trialOrderedLengthSymbol_measurable a h) (trialOrderedLengthBound_nonneg h a ha)) _)

theorem trialOrderedPhysicalGate_spec (ha : 0 < a) (p : ℝ[X]) {M : Op x.H}
    (hM : IsSelfAdjoint M) {B : ℝ} (hB : ‖M‖ + trialOrderedLengthBound h a ≤ B)
    (hp : ∀ t ∈ Icc (-B) B, p.eval t ∈ Icc (0 : ℝ) 1) :
    let W := trialOrderedPhysicalGate x F j q r h a p M
    0 ≤ W ∧ W ≤ 1 ∧ ‖W‖ ≤ 1 ∧ ‖1-W‖ ≤ 1 := by
  apply movingOrderedWait_slackGate_contractions
  · exact hM.add (trialOrderedRead_selfAdjoint x F j q r h
      (trialOrderedLengthSymbol_measurable a h) (trialOrderedLengthBound_nonneg h a ha))
  · exact trialOrderedRead_selfAdjoint x F j q r h (trialOrderedSineSymbol_measurable a) zero_le_one
  · exact trialOrderedRead_selfAdjoint x F j q r h (trialOrderedCosineSymbol_measurable a) zero_le_one
  · exact trialOrderedRead_selfAdjoint x F j q r h (trialOrderedDefectSymbol_measurable a h) zero_le_one
  · exact trialOrderedTrig_identity x F j q r h a
  · exact trialOrderedRead_norm x F j q r h (trialOrderedDefectSymbol_measurable a h) zero_le_one
  · exact (trialOrderedPhysicalSlack_norm x F j q r h a ha M).trans hB
  · exact hp

/-- The physical read has no upward free-energy transfer. This uses the
original four-charge marginal and also holds for the bounded clipping. -/
private theorem trialOrderedRead_commutesProjection {f : ℝ × ℝ × ℝ → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ n (k : Shell n),
      |f ((trialOrderedMeasurement (c := c) F j q r h).value n k)| ≤ B)
    (I : Set ℝ) (hI : MeasurableSet I) :
    Commute (trialOrderedRead x F j q r h f B) (x.F.energy.P I) := by
  rw [x.F.totalEnergy _ hI]
  exact trialOrderedRead_charge x F j q r h hf hB bound _ (measurable_fst hI)

/-- Each literal copy satisfies the self-adjointness, norm budget and
two-ended dispersion statements needed by the ordered shell, with all
spectators kept on their initial measure. -/
theorem trialOrderedPhysicalCopy_spec (ha : 0 < a) (hr : 0 < r)
    (p : ℝ[X]) (bias gamma beta : ℝ) {M E₀ Eν : Op x.H}
    (hM : IsSelfAdjoint M) (hE₀ : IsSelfAdjoint E₀) (hEν : IsSelfAdjoint Eν)
    (hMfree : decaysOnFree x M) (hE₀free : decaysOnFree x E₀) (hEνfree : decaysOnFree x Eν)
    {B : ℝ} (hB : ‖M‖ + trialOrderedLengthBound h a ≤ B)
    (hp : ∀ t ∈ Icc (-B) B, p.eval t ∈ Icc (0 : ℝ) 1) :
    let T := trialOrderedPhysicalCopy x F j q r h a p bias gamma beta M E₀ Eν
    IsSelfAdjoint T ∧
      ‖T‖ ≤ (1+|bias| + |gamma|) * ‖M‖ + |beta| * ‖E₀‖ + ‖Eν‖ ∧ decaysOnFree x T := by
  obtain ⟨hW₀, _, hW, hW'⟩ := trialOrderedPhysicalGate_spec x F j q r h a ha p hM hB hp
  refine ⟨movingOrderedWait_softCopy_selfAdjoint _ _ _ hM (IsSelfAdjoint.of_nonneg hW₀)
    (trialOrderedRead_selfAdjoint x F j q r h (trialOrderedSubtractionSymbol_measurable a)
      zero_le_one) hE₀ hEν,
    movingOrderedWait_softCopy_norm _ _ _ hW hW'
      (trialOrderedRead_norm x F j q r h (trialOrderedSubtractionSymbol_measurable a) zero_le_one), ?_⟩
  apply movingOrderedWait_softCopy_decays p bias gamma beta M C J K U A E₀ Eν hMfree hE₀free hEνfree
  · exact trialOrderedRead_free x F j q r h (trialOrderedLengthSymbol_measurable a h)
      (trialOrderedLengthBound_nonneg h a ha) (trialOrderedAbsLength F j q r h a ha hr)
  · exact trialOrderedRead_free x F j q r h (trialOrderedSineSymbol_measurable a)
      zero_le_one (fun _ _ => trialOrderedAbsSine a _)
  · exact trialOrderedRead_free x F j q r h (trialOrderedCosineSymbol_measurable a)
      zero_le_one (fun _ _ => trialOrderedAbsCosine a _)
  · exact trialOrderedRead_free x F j q r h (trialOrderedDefectSymbol_measurable a h)
      zero_le_one (fun _ _ => trialOrderedAbsDefect h a _)
  · exact trialOrderedRead_free x F j q r h (trialOrderedSubtractionSymbol_measurable a)
      zero_le_one (fun _ _ => trialOrderedAbsSubtraction a _)

/-- The measured diagonal factors commute with every spatial-cut
projector. Spatial conservation of the Wick rows therefore passes
through the actual order of the noncommuting soft copy. -/
theorem trialOrderedPhysicalCopy_charge (ha : 0 < a) (hr : 0 < r)
    (p : ℝ[X]) (bias gamma beta : ℝ) {M E₀ Eν : Op x.H} (hM : IsSelfAdjoint M)
    {V : Set Space3} (hV : MeasurableSet V)
    (hM' : Commute M (x.F.charge.P (Prod.snd ⁻¹' V)))
    (hE₀ : Commute E₀ (x.F.charge.P (Prod.snd ⁻¹' V)))
    (hEν : Commute Eν (x.F.charge.P (Prod.snd ⁻¹' V))) :
    Commute (trialOrderedPhysicalCopy x F j q r h a p bias gamma beta M E₀ Eν)
      (x.F.charge.P (Prod.snd ⁻¹' V)) := by
  let S := x.F.charge.P (Prod.snd ⁻¹' V)
  have h₀ {f : ℝ × ℝ × ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B)
      (bound : ∀ n (k : Shell n),
        |f ((trialOrderedMeasurement (c := c) F j q r h).value n k)| ≤ B) :
      Commute (trialOrderedRead x F j q r h f B) S :=
    trialOrderedRead_charge x F j q r h hf hB bound _ (measurable_snd hV)
  have hJ := h₀ (trialOrderedSineSymbol_measurable a) zero_le_one
    (fun _ _ => trialOrderedAbsSine a _)
  have hK := h₀ (trialOrderedCosineSymbol_measurable a) zero_le_one
    (fun _ _ => trialOrderedAbsCosine a _)
  have hU := h₀ (trialOrderedDefectSymbol_measurable a h) zero_le_one
    (fun _ _ => trialOrderedAbsDefect h a _)
  have hA := h₀ (trialOrderedSubtractionSymbol_measurable a) zero_le_one
    (fun _ _ => trialOrderedAbsSubtraction a _)
  have hC := h₀ (trialOrderedLengthSymbol_measurable a h) (trialOrderedLengthBound_nonneg h a ha)
    (trialOrderedAbsLength F j q r h a ha hr)
  have hs := hM.add (trialOrderedRead_selfAdjoint x F j q r h
    (trialOrderedLengthSymbol_measurable a h) (trialOrderedLengthBound_nonneg h a ha))
  have hp : Commute (Polynomial.aeval (M+C) p) S := by
    rw [← cfc_polynomial p (M+C) hs]
    exact (hM'.add_left hC).cfc_real p.eval
  have hw : Commute (trialOrderedPhysicalGate x F j q r h a p M) S :=
    (hJ.pow_left 2).add_left ((((hK.mul_left hU).mul_left hp).mul_left hU).mul_left hK)
  have hw' := (Commute.one_left S).sub_left hw
  have hMed := (((hM'.smul_left bias).sub_left (hE₀.smul_left beta)).sub_left
    ((hA.mul_left hEν).mul_left hA))
  exact (hM'.sub_left (((hw'.mul_left hM').mul_left hw').smul_left gamma)).add_left
    ((hw.mul_left hMed).mul_left hw)

/-- In a copy, the only transfer costs are those of the three Wick
rows and the powers of the biased mass appearing in the slack gate. -/
theorem trialOrderedPhysicalCopy_transfer (ha : 0 < a) (hr : 0 < r)
    (p : ℝ[X]) (bias gamma beta : ℝ) {M E₀ Eν : Op x.H} {m e : ℝ}
    (hm : 0 ≤ m)
    (hM : TrialTransferUp x.F.energy M m)
    (hE₀ : TrialTransferUp x.F.energy E₀ e)
    (hEν : TrialTransferUp x.F.energy Eν e) :
    TrialTransferUp x.F.energy (trialOrderedPhysicalCopy x F j q r h a p bias gamma beta M E₀ Eν)
      (2*((p.natDegree : ℝ)*m) + max m e) := by
  let W := trialOrderedPhysicalGate x F j q r h a p M
  let d := (p.natDegree : ℝ)*m
  have hd : 0 ≤ d := mul_nonneg (Nat.cast_nonneg _) hm
  have h₀ {f : ℝ × ℝ × ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B)
      (bound : ∀ n (k : Shell n),
        |f ((trialOrderedMeasurement (c := c) F j q r h).value n k)| ≤ B) :
      TrialTransferUp x.F.energy (trialOrderedRead x F j q r h f B) 0 :=
    TrialTransferUp.of_commutes fun t =>
      trialOrderedRead_commutesProjection x F j q r h hf hB bound (Iic t) measurableSet_Iic
  have hJ : TrialTransferUp x.F.energy J 0 :=
    h₀ (trialOrderedSineSymbol_measurable a) zero_le_one (fun _ _ => trialOrderedAbsSine a _)
  have hK : TrialTransferUp x.F.energy K 0 :=
    h₀ (trialOrderedCosineSymbol_measurable a) zero_le_one (fun _ _ => trialOrderedAbsCosine a _)
  have hU : TrialTransferUp x.F.energy U 0 :=
    h₀ (trialOrderedDefectSymbol_measurable a h) zero_le_one (fun _ _ => trialOrderedAbsDefect h a _)
  have hA : TrialTransferUp x.F.energy A 0 :=
    h₀ (trialOrderedSubtractionSymbol_measurable a) zero_le_one
      (fun _ _ => trialOrderedAbsSubtraction a _)
  have hC : TrialTransferUp x.F.energy C 0 :=
    h₀ (trialOrderedLengthSymbol_measurable a h) (trialOrderedLengthBound_nonneg h a ha)
      (trialOrderedAbsLength F j q r h a ha hr)
  have hL : TrialTransferUp x.F.energy (M+C) m := hM.add (hC.mono hm)
  have hP := hL.aeval hm p
  have hW : TrialTransferUp x.F.energy W d := by
    apply TrialTransferUp.add
    · exact (hJ.pow 2).mono (by simp [hd])
    · simpa only [add_zero, zero_add, d, trialOrderedPhysicalSlack, movingOrderedWait_slack] using (((hK.mul hU).mul hP).mul hU).mul hK
  have hW' := hW.one_sub hd
  have hE : TrialTransferUp x.F.energy (A*Eν*A) e := by
    simpa only [zero_add, add_zero] using (hA.mul hEν).mul hA
  have hmiddle := ((hM.smulReal bias).mono (le_max_left m e)).sub
    ((hE₀.smulReal beta).mono (le_max_right m e)) |>.sub (hE.mono (le_max_right m e))
  have hcor := ((hW'.mul hM).mul hW').smulReal gamma
  have hcross := (hW.mul hmiddle).mul hW
  have hfinal : TrialTransferUp x.F.energy (W*(bias • M - beta • E₀ - A*Eν*A)*W)
      (2*d + max m e) := by
    convert hcross using 1
    ring
  have hm' : m ≤ 2*d + max m e := (le_max_left m e).trans (by linarith)
  have hd' : d+(m+d) ≤ 2*d+max m e := by linarith [le_max_left m e]
  exact ((hM.mono hm').sub (hcor.mono hd')).add hfinal

/-- One polynomial controls the spectra of both biased slack copies.
The extra radius can include the intended classical interval as well. -/
theorem exists_trialOrderedPhysicalSlack_polynomial (n : ℕ) (M₁ M₂ : Op x.H)
    {C₀ η : ℝ} (hη : 0 < η) :
    let B := max C₀ (max ‖M₁‖ ‖M₂‖ + trialOrderedLengthBound h a)
    0 < a → ∃ p : ℝ[X], (∀ t ∈ Icc (-B) B, p.eval t ∈ Icc (0 : ℝ) 1) ∧
      ∀ i ≤ n, ∀ t ∈ Icc (-B) B,
        |iteratedDeriv i p.eval t - iteratedDeriv i (fun u => Real.smoothTransition (h*u/a^3-1)) t| ≤ η := by
  intro B ha
  have hB : 0 ≤ B := (add_nonneg ((norm_nonneg M₁).trans (le_max_left _ _))
    (trialOrderedLengthBound_nonneg h a ha)).trans (le_max_right _ _)
  exact movingOrderedWait_exists_slack_polynomial n (a := a) (height := h) hB hη

end QG.Scalar.Scattering
