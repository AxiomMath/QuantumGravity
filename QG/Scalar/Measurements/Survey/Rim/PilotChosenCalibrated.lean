import QG.Scalar.Measurements.Survey.Rim.PilotRimSecants
import QG.Scalar.Measurements.Survey.Rim.PilotChosenSecants
import QG.Scalar.Measurements.Survey.Rim.PilotChosenPlan
import QG.Scalar.Measurements.Survey.Rim.PilotPlanTableCalibrated

/-! Calibration and fitting secants on the installed chosen grid table. -/

noncomputable section

open scoped Classical Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations Filter MeasureTheory Set
open QG.ScalarModel.Stations (Record gridScale frequency faceSlopes)
open QG.Scalar.Laboratory.NativePilotAdmission (pilotRegisterSample)
open QG.Scalar.Laboratory.PilotChordInverse QG.Scalar.Laboratory.PilotRimPhaseComparison
variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H}

theorem pilotChosenCalibrated_rimX (D : PilotSettings.Design) (κ : Fin 6 → ℝ)
    {s m V M : ℝ} (hs : 0 < s) (hm : 0 < m) (hV : 0 ≤ V) (hM : 0 ≤ M)
    (hl : let F := fun β => faceSlopes (P.D β).g b
      ∀ v : Param, s*‖v‖ ≤ ‖fderiv ℝ F P.center v‖)
    (hRef : let F := fun β => faceSlopes (P.D β).g b
      ∀ β ∈ P.box, ‖fderiv ℝ F β - fderiv ℝ F P.center‖ ≤ s/4) :
    ∃ η > (0:ℝ), ∃ C₀ ≥ (1:ℝ), ∃ B ≥ (0:ℝ), ∀ C ≥ C₀, ∀ᶠ N : ℕ in atTop,
    ∀ {D' : PilotSettings.Design}, D'.rimX = D.rimX →
    ∀ {t₀ L d d' sep M₀ ξ : ℝ} {disk : Fin 5} {A : PilotChosenSchedule D' κ N t₀ C}
      {J : PilotChosenBands N C d d' sep (fun i => κ i * frequency N i) M₀}
      (S : History → Tangent) (u : P.box)
      (rows : (i : Fin 6) → (v : ↥(pilotGrid N u)) → PilotChosenGridArm w L A J disk ξ i v.val)
      (ht : t₀ < P.time) (hξ : 0 ≤ ξ) {ε : ℝ}, 0 ≤ ε → ε ≤ η →
    let T := (pilotChosenPlanTable S u rows ht hξ).plan
    (∀ i, frequency N i ≤ T.K i) →
    (∀ i r, Flight P T.disk (T.arms i r) N C (T.predict i r) (T.sites i r)) →
    (∀ i r, pairedFlight S T i r) → (∀ i r β, returnedBand S T i r β) →
    (∀ i : Fin 6, i.val < 2 → ∀ r β, rim S T i (T.arms i r) β ε) →
    (∀ r ∈ T.records, let R := fun β => rimPhasePair S T r β - faceSlopes (P.D β).g b
       ∀ β ∈ P.box, DifferentiableAt ℝ R β ∧ DifferentiableAt ℝ (fderiv ℝ R) β ∧
         ‖fderiv ℝ (fderiv ℝ R) β‖ ≤ M) →
    (∀ r ∈ T.records, ∀ l : Fin 3, 0 < l.val →
      let F := phasePair S T r (leftArm l) (rightArm l)
      let K := T.K (leftArm l)
      let p := (T.predict (leftArm l) r).val
      (∀ v : Param, m*K*‖v‖ ≤ ‖fderiv ℝ F p v‖) ∧ ‖fderiv ℝ F p‖ ≤ V*K ∧
      ∀ β ∈ domain T l r, DifferentiableAt ℝ F β ∧
        DifferentiableAt ℝ (fderiv ℝ F) β ∧ ‖fderiv ℝ (fderiv ℝ F) β‖ ≤ M*K^2) →
    Calibrated S T ε ∧ ∃ Q : PilotFitSecants S T, (∀ l, (Q.upper l+1)/Q.lower l ≤ B) ∧
       s/Real.pi ≤ Q.lower 0 ∧ ∀ l : Fin 3, 0 < l.val →
         m/Real.pi * pilotDecay N (-(9/4)) ≤ Q.lower l := by
  obtain ⟨η, hη, hRimEvent⟩ := pilotRimSecants_rimX (w := w) (P := P) D hs hM hRef
  obtain ⟨C₀, hC₀, B, hB, hSecants⟩ := pilotChosenSecants (w := w) (P := P) hs hm hV hM hl
  refine ⟨η, hη, C₀, hC₀, B, hB, ?_⟩
  intro C hC
  filter_upwards [hRimEvent, eventually_gt_atTop (0:ℕ)] with N hRimSecants hN
  intro D' hRimX t₀ L d d' sep M₀ ξ disk A J S u rows ht hξ ε hε hεη T
    hCarrier hFlight hPaired hBand hRim hHessian hGrazing
  let table := pilotChosenPlanTable S u rows ht hξ
  have hPulse : T.h₀ = pilotChosenPulse := rfl
  have hDesign : T.design.rimX = D.rimX := hRimX
  obtain ⟨hQ, hRank⟩ := hSecants C hC hN T S hCarrier
    (fun r hr => hRimSecants T S r hPulse hDesign hε hεη
      (fun i hi => hRim i hi r) (hHessian r hr))
    hGrazing
  refine ⟨PilotPrediction.calibrated table.plan_matches hN ?_ hRank, hQ⟩
  intro i r
  have hSample := table.plan_sample (m := fun _ => pilotRegisterSample) (by
    intro j v
    rw [pilotChosenPrediction_arm S u rows j v]
    exact (rows j v).sample_eq)
  exact ⟨fun _ => hFlight i r, hPaired i r, hBand i r,
    (hSample i r).trans (hSample i 0).symm, fun hi => hRim i hi r⟩

theorem pilotChosenCalibrated (D : PilotSettings.Design) (κ : Fin 6 → ℝ)
    {s m V M : ℝ} (hs : 0 < s) (hm : 0 < m) (hV : 0 ≤ V) (hM : 0 ≤ M)
    (hl : let F := fun β => faceSlopes (P.D β).g b
      ∀ v : Param, s*‖v‖ ≤ ‖fderiv ℝ F P.center v‖)
    (hRef : let F := fun β => faceSlopes (P.D β).g b
      ∀ β ∈ P.box, ‖fderiv ℝ F β - fderiv ℝ F P.center‖ ≤ s/4) :
    ∃ η > (0:ℝ), ∃ C₀ ≥ (1:ℝ), ∃ B ≥ (0:ℝ), ∀ C ≥ C₀, ∀ᶠ N : ℕ in atTop,
    ∀ {t₀ L d d' sep M₀ ξ : ℝ} {disk : Fin 5} {A : PilotChosenSchedule D κ N t₀ C}
      {J : PilotChosenBands N C d d' sep (fun i => κ i * frequency N i) M₀}
      (S : History → Tangent) (u : P.box)
      (rows : (i : Fin 6) → (v : ↥(pilotGrid N u)) → PilotChosenGridArm w L A J disk ξ i v.val)
      (ht : t₀ < P.time) (hξ : 0 ≤ ξ) {ε : ℝ}, 0 ≤ ε → ε ≤ η →
    let T := (pilotChosenPlanTable S u rows ht hξ).plan
    (∀ i, frequency N i ≤ T.K i) →
    (∀ i r, Flight P T.disk (T.arms i r) N C (T.predict i r) (T.sites i r)) →
    (∀ i r, pairedFlight S T i r) → (∀ i r β, returnedBand S T i r β) →
    (∀ i : Fin 6, i.val < 2 → ∀ r β, rim S T i (T.arms i r) β ε) →
    (∀ r ∈ T.records, let R := fun β => rimPhasePair S T r β - faceSlopes (P.D β).g b
       ∀ β ∈ P.box, DifferentiableAt ℝ R β ∧ DifferentiableAt ℝ (fderiv ℝ R) β ∧
         ‖fderiv ℝ (fderiv ℝ R) β‖ ≤ M) →
    (∀ r ∈ T.records, ∀ l : Fin 3, 0 < l.val →
      let F := phasePair S T r (leftArm l) (rightArm l)
      let K := T.K (leftArm l)
      let p := (T.predict (leftArm l) r).val
      (∀ v : Param, m*K*‖v‖ ≤ ‖fderiv ℝ F p v‖) ∧ ‖fderiv ℝ F p‖ ≤ V*K ∧
      ∀ β ∈ domain T l r, DifferentiableAt ℝ F β ∧
        DifferentiableAt ℝ (fderiv ℝ F) β ∧ ‖fderiv ℝ (fderiv ℝ F) β‖ ≤ M*K^2) →
    Calibrated S T ε ∧ ∃ Q : PilotFitSecants S T, (∀ l, (Q.upper l+1)/Q.lower l ≤ B) ∧
       s/Real.pi ≤ Q.lower 0 ∧ ∀ l : Fin 3, 0 < l.val →
         m/Real.pi * pilotDecay N (-(9/4)) ≤ Q.lower l := by
  obtain ⟨η,hη,C₀,hC₀,B,hB,hCalibrated⟩ :=
    pilotChosenCalibrated_rimX (w := w) (P := P) D κ hs hm hV hM hl hRef
  refine ⟨η,hη,C₀,hC₀,B,hB,?_⟩
  intro C hC
  apply (hCalibrated C hC).mono
  intro N hN
  exact hN (D' := D) rfl

end QG.Scalar.Measurements.Stations
