import QG.Scalar.Measurements.Survey.Rim.PilotChosenBands
import QG.Scalar.Measurements.Survey.Rim.PilotChosenPulseTrain
import QG.Scalar.Measurements.Survey.Estimation.PilotRecordTransferEffects
import QG.Scalar.Measurements.Survey.Estimation.SurveyMoments

/-! The ideal refinement moments and occupied accuracy on one chosen cap. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations Filter
open QG.ScalarModel.Stations (Record frequency gridScale levels)
open QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Laboratory.PilotChordInverse (divisor leftArm rightArm)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H}

/-- All three ideal moment constants are chosen before the common cap.
The same cap absorbs the occupied terminal moment and its calibration conversion. -/
theorem pilotChosenAccuracy_rimX (D : PilotSettings.Design)
    {M m sR sG kR kG : ℝ} (hM : 1 ≤ M) (hm : 0 ≤ m) (hsR : 0 < sR)
    (hsG : 0 < sG) (hkR : 0 ≤ kR) (hkG : 0 ≤ kG) :
    ∃ C₀ ≥ (1:ℝ), ∃ B₀ B₁ B₂ : ℕ → ℝ, (∀ p, 0 < p → 0 ≤ B₀ p ∧ 0 ≤ B₁ p ∧ 0 ≤ B₂ p) ∧
    ∀ C ≥ C₀, ∀ᶠ N : ℕ in atTop, ∀ {L : ℝ} (T : PilotPlan w P N L C)
      (S : History → Tangent) (β : P.box) (V : Sectors x.H), x.F = V.fock c.hbar →
    ∀ (d : Fin 6 → Record → Amp) (he : ∀ i r, T.authorized i r)
      (Q : PilotFitSecants S T) {ε : ℝ}, Calibrated S T ε →
    T.design.rimX = D.rimX → T.h₀ = pilotChosenPulse →
    ∀ {d₀ D₀ sep : ℝ}, PilotChosenBands N C d₀ D₀ sep T.K M →
    (∀ l, (Q.upper l+1)/Q.lower l ≤ m) →
    sR ≤ Q.lower 0 → (∀ l : Fin 3, 0 < l.val → sG * pilotDecay N (-(9/4)) ≤ Q.lower l) →
    (∀ i r, (T.arms i r).sample = pilotRegisterSample ∧ Amplitude (d i r)) →
    (∀ i : Fin 6, i.val < 2 → ∀ r, normAmp (d i r) ≤ kR * pilotDecay N 2) →
    (∀ l : Fin 3, 0 < l.val → ∀ i : Fin 6, i.val/2 = l.val → ∀ r,
      refinementSuccess T β (1/(2*C*M)) l r → normAmp (d i r) ≤ kG *
        (pilotDecay N (-(9/4)) * refinementError T (previousFit l) β r + pilotDecay N 2)) →
    let weight := pilotCyclicWeight (pilotIdealKernel T S β V d he)
    (∀ p, 0 < p →
      recordMoment T.records weight (refinementError T 0 β) p ≤ B₀ p * (pilotDecay N (23/8))^p ∧
      recordMoment T.records weight (refinementError T 1 β) p ≤ B₁ p * (pilotDecay N (30/8))^p ∧
      recordMoment T.records weight (refinementError T 2 β) p ≤ B₂ p * (pilotDecay N 4)^p) ∧
    ∀ σ : State x.H, pilotRecordDistance T (T.probability σ) weight ≤ (pilotDecay N 4)^2 →
      Accuracy T β σ := by
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  let pMin : ℝ := 1 / (2*M)
  have hpMin : 0 < pMin := by dsimp [pMin]; positivity
  obtain ⟨δ, hδ, hDenominator⟩ := exists_pilotChosenPulse_rimDenominator (w := w) (P := P) D
  have hSampleNonzero : ∃ t ∈ Set.Ioo (0 : ℝ) 1, pilotRegisterSample t ≠ 0 := by
    obtain ⟨j, hj⟩ := pilotRegisterSample_nonzero_grid (p := 2) (by norm_num)
    refine ⟨(j.val : ℝ)/2, pilotRegisterSample_support ?_, hj⟩
    exact subset_tsupport _ (Function.mem_support.mpr hj)
  obtain ⟨R, G, hRG, hRates⟩ :=
    pilot_ideal_refinement_moments_miss (w := w) (P := P) pilotRegisterSample
      pilotRegisterSample_smooth pilotRegisterSample_support hSampleNonzero
      hm hsR hsG hpMin hpMin hδ hkR hkG
  let B₀ := rimMomentConstant m 1 R
  let B₁ := grazingMomentConstant m 1 (2*P.radius) 1 G B₀
  let B₂ := grazingMomentConstant m 1 (2*P.radius) 1 G B₁
  have hB₀ (p : ℕ) : 0 ≤ B₀ p := by
    dsimp only [B₀, rimMomentConstant]
    positivity [(hRG p).1]
  have hB₁ (p : ℕ) : 0 ≤ B₁ p := by
    dsimp only [B₁, grazingMomentConstant]
    positivity [P.positive.1, (hRG p).2, hB₀ p, hB₀ (8*p)]
  have hB₂ (p : ℕ) : 0 ≤ B₂ p := by
    dsimp only [B₂, grazingMomentConstant]
    positivity [P.positive.1, (hRG p).2, hB₁ p, hB₁ (8*p)]
  let terminal : ℝ := B₂ 2 + (2*P.radius)^2
  let conversion : ℝ := Real.sqrt terminal / (Real.pi * (c.G / 2)) +
    (P.center.1 + P.radius) / (Real.pi * (c.G / 2) * c.G)
  let C₀ := max 1 (max (Real.sqrt terminal) conversion)
  refine ⟨C₀, le_max_left _ _, B₀, B₁, B₂, fun p _ => ⟨hB₀ p, hB₁ p, hB₂ p⟩, ?_⟩
  intro C hC
  have hCpos : 0 < C := zero_lt_one.trans_le ((le_max_left _ _).trans hC)
  let a : ℝ := 1 / (2*C*M)
  have ha : 0 < a := by dsimp [a]; positivity
  filter_upwards [pilotDecay_miss_eventually ha, eventually_gt_atTop (0 : ℕ)] with N hMiss hN
  intro L T S β V hF d he Q ε cal hDesign hPulse d₀ D₀ sep hBands hMeshCap
    hLowerR hLowerG hSample hRimImpulse hGrazingImpulse
  have hCount (i : Fin 6) (r : Record) :
      pMin * pilotChosenRegisterPower N i ≤ ((T.arms i r).P : ℝ) := by
    have hLevels : (T.arms i r).P = levels N i (T.K i) := (T.limits.2.2 i r).2.2.1
    dsimp only [pMin]
    rw [hLevels, div_mul_eq_mul_div, one_mul]
    exact (hBands.countBounds i).1
  have hRadius (l : Fin 3) (hl : 0 < l.val) :
      2 * (a * pilotDecay N (9/4)) ≤ 1 / (C * T.K (leftArm l)) := by
    have hi : ¬ (leftArm l).val < 2 := by
      change ¬ 2*l.val < 2
      omega
    have hCarrier : T.K (leftArm l) ≤ M * pilotDecay N (-(9/4)) := by
      simpa [frequency, hi, pilotDecay] using hBands.carrierUpper (leftArm l)
    have hScale : pilotDecay N (9/4) * pilotDecay N (-(9/4)) = 1 := by
      rw [pilotDecay_mul hN]
      norm_num [pilotDecay]
    apply (le_div_iff₀ (mul_pos hCpos (hBands.carrierPositive _))).mpr
    calc
      _ ≤ 2 * (a * pilotDecay N (9/4)) * (C * (M * pilotDecay N (-(9/4)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCarrier hCpos.le)
          (by positivity [pilotDecay_pos hN (9/4 : ℝ)])
      _ = 1 := by
        rw [← hScale]
        dsimp only [a]
        field_simp
  have hMeshRoom : pilotDecay N 5 ≤ a * pilotDecay N (9/4) :=
    (pilotDecay_antitone hN (by norm_num : (19/8 : ℝ) ≤ 5)).trans hMiss
  have hGrid : gridScale N = pilotDecay N (1/24) := by
    unfold gridScale pilotDecay
    congr 1
    ring
  have hMoments := hRates hN ha (z := 1) (γ := 19/8) zero_lt_one le_rfl
    (by simpa only [one_mul] using hMiss) T S β V hF d he Q cal hMeshRoom hRadius
    hMeshCap hLowerR hLowerG (fun i r => hSample i r.val)
  have hAll : ∀ p, 0 < p →
      let weight := pilotCyclicWeight (pilotIdealKernel T S β V d he)
      recordMoment T.records weight (refinementError T 0 β) p ≤ B₀ p * (pilotDecay N (23/8))^p ∧
      recordMoment T.records weight (refinementError T 1 β) p ≤ B₁ p * (pilotDecay N (30/8))^p ∧
      recordMoment T.records weight (refinementError T 2 β) p ≤ B₂ p * (pilotDecay N 4)^p := by
    apply hMoments
    · intro i hi r
      have hiRim : i.val < 2 := by
        rcases hi with rfl | rfl <;> decide
      have hDiv := hDenominator T hPulse hDesign i hiRim r.val
      refine ⟨?_, ?_, hRimImpulse i hiRim r.val⟩
      · simpa [pilotChosenRegisterPower, hiRim, pilotDecay] using hCount i r.val
      · rw [divisor, ite_eq_left hiRim, ← hGrid]
        exact hDiv.trans (le_abs_self _)
    · intro l hl i hi r
      have hiFit : i.val / 2 = l.val := by
        rcases hi with rfl | rfl <;> simp only [leftArm, rightArm] <;> omega
      have hiGrazing : ¬ i.val < 2 := by omega
      refine ⟨?_, hGrazingImpulse l hl i hiFit r.val⟩
      simpa [pilotChosenRegisterPower, hiGrazing, pilotDecay] using hCount i r.val
  refine ⟨hAll, ?_⟩
  intro σ hDistance
  have hSecond := (hAll 2 (by norm_num)).2.2
  have hTransfer := pilot_refinement_moment_transfer σ (pilotIdealKernel T S β V d he)
    β 2 2 hDistance hSecond
  apply accuracy_of_terminal_moment T β σ (M := terminal)
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans hC
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans hC
  · simpa only [terminal, add_mul] using hTransfer

/-- The original full-design equality supplies the required rim coefficients. -/
theorem pilotChosenAccuracy (D : PilotSettings.Design)
    {M m sR sG kR kG : ℝ} (hM : 1 ≤ M) (hm : 0 ≤ m) (hsR : 0 < sR)
    (hsG : 0 < sG) (hkR : 0 ≤ kR) (hkG : 0 ≤ kG) :
    ∃ C₀ ≥ (1:ℝ), ∃ B₀ B₁ B₂ : ℕ → ℝ, (∀ p, 0 < p → 0 ≤ B₀ p ∧ 0 ≤ B₁ p ∧ 0 ≤ B₂ p) ∧
    ∀ C ≥ C₀, ∀ᶠ N : ℕ in atTop, ∀ {L : ℝ} (T : PilotPlan w P N L C)
      (S : History → Tangent) (β : P.box) (V : Sectors x.H), x.F = V.fock c.hbar →
    ∀ (d : Fin 6 → Record → Amp) (he : ∀ i r, T.authorized i r)
      (Q : PilotFitSecants S T) {ε : ℝ}, Calibrated S T ε →
    T.design = D → T.h₀ = pilotChosenPulse →
    ∀ {d₀ D₀ sep : ℝ}, PilotChosenBands N C d₀ D₀ sep T.K M →
    (∀ l, (Q.upper l+1)/Q.lower l ≤ m) →
    sR ≤ Q.lower 0 → (∀ l : Fin 3, 0 < l.val → sG * pilotDecay N (-(9/4)) ≤ Q.lower l) →
    (∀ i r, (T.arms i r).sample = pilotRegisterSample ∧ Amplitude (d i r)) →
    (∀ i : Fin 6, i.val < 2 → ∀ r, normAmp (d i r) ≤ kR * pilotDecay N 2) →
    (∀ l : Fin 3, 0 < l.val → ∀ i : Fin 6, i.val/2 = l.val → ∀ r,
      refinementSuccess T β (1/(2*C*M)) l r → normAmp (d i r) ≤ kG *
        (pilotDecay N (-(9/4)) * refinementError T (previousFit l) β r + pilotDecay N 2)) →
    let weight := pilotCyclicWeight (pilotIdealKernel T S β V d he)
    (∀ p, 0 < p →
      recordMoment T.records weight (refinementError T 0 β) p ≤ B₀ p * (pilotDecay N (23/8))^p ∧
      recordMoment T.records weight (refinementError T 1 β) p ≤ B₁ p * (pilotDecay N (30/8))^p ∧
      recordMoment T.records weight (refinementError T 2 β) p ≤ B₂ p * (pilotDecay N 4)^p) ∧
    ∀ σ : State x.H, pilotRecordDistance T (T.probability σ) weight ≤ (pilotDecay N 4)^2 →
      Accuracy T β σ := by
  obtain ⟨C₀, hC₀, B₀, B₁, B₂, hB, hAccuracy⟩ :=
    pilotChosenAccuracy_rimX (w := w) (P := P) D hM hm hsR hsG hkR hkG
  refine ⟨C₀, hC₀, B₀, B₁, B₂, hB, ?_⟩
  intro C hC
  filter_upwards [hAccuracy C hC] with N hN
  intro L T S β V hF d he Q ε cal hDesign
  exact hN T S β V hF d he Q cal (congrArg PilotSettings.Design.rimX hDesign)

end QG.Scalar.Measurements.Stations
