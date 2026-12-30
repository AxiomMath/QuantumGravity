import QG.Scalar.Measurements.Survey.Rim.PilotChosenPulseTrain
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimPhaseComparison
import QG.Scalar.Measurements.Survey.Apparatus.PilotChordInverse
import Mathlib.Analysis.Normed.Group.Bounded

/-! Rim derivative comparison and eventual phase differences inside one half-turn. -/

noncomputable section

open scoped Classical Interval Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations Filter MeasureTheory Set
open QG.ScalarModel.Stations (Record gridScale frequency faceSlopes)
open QG.Scalar.Laboratory.PilotChordInverse QG.Scalar.Laboratory.PilotRimPhaseComparison
variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H}

theorem pilotRimSecants_rimX (D : PilotSettings.Design) {s M : ℝ}
    (hs : 0 < s) (hM : 0 ≤ M)
    (hRef : let F := fun β => faceSlopes (P.D β).g b
      ∀ β ∈ P.box, ‖fderiv ℝ F β - fderiv ℝ F P.center‖ ≤ s/4) :
    ∃ η > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ {L C : ℝ} (T : PilotPlan w P N L C)
      (S : History → Tangent) (r : Record), T.h₀ = pilotChosenPulse → T.design.rimX = D.rimX →
      ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ η →
      (∀ i : Fin 6, i.val < 2 → ∀ β, rim S T i (T.arms i r) β ε) →
      (let R := fun β => rimPhasePair S T r β - faceSlopes (P.D β).g b
       ∀ β ∈ P.box, DifferentiableAt ℝ R β ∧ DifferentiableAt ℝ (fderiv ℝ R) β ∧
          ‖fderiv ℝ (fderiv ℝ R) β‖ ≤ M) →
      let F := phasePair S T r (leftArm 0) (rightArm 0)
      0 < divisor T r (leftArm 0) ∧ 0 < divisor T r (rightArm 0) ∧
      (∀ β ∈ P.box, DifferentiableAt ℝ F β ∧
        ‖fderiv ℝ F β - fderiv ℝ (fun β => faceSlopes (P.D β).g b) P.center‖ ≤ s/2) ∧
      (∀ β ∈ P.box, ∀ γ ∈ P.box, ∀ i ∈ ({leftArm 0,rightArm 0} : Finset (Fin 6)),
        ‖Canonical.Stations.phase S P (T.arms i r) β -
          Canonical.Stations.phase S P (T.arms i r) γ‖ ≤ Real.pi) := by
  let Z := fun β => faceSlopes (P.D β).g b
  let δ := min P.radius (s / (16 * (M + 1)))
  have hDen : 0 < 16 * (M + 1) := by positivity
  have hδ : 0 < δ := lt_min P.positive.1 (div_pos hs hDen)
  have hδR : δ ≤ P.radius := min_le_left _ _
  have hCurvature : 2*M*δ ≤ s/8 := by
    have h := (le_div_iff₀ hDen).mp (min_le_right P.radius (s / (16 * (M + 1))))
    have hδnonneg := hδ.le
    change δ * (16 * (M + 1)) ≤ s at h
    nlinarith
  let η := s * δ / 16
  have hη : 0 < η := by positivity
  have hZ : ContinuousOn Z P.box := fun β hβ =>
    (P.fullRank β hβ).1.continuousAt.continuousWithinAt
  obtain ⟨W, hW⟩ := (show IsCompact P.box from isCompact_closedBall _ _)
    |>.exists_bound_of_continuousOn hZ
  let coeff (side : Bool) := D.rimX side *
    (∫ t in (0:ℝ)..1, (∫ u in (0:ℝ)..t, pilotChosenPulse u)^2) / 2
  have hGrid : Tendsto gridScale atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => (n : ℝ)^(-1/24:ℝ)) atTop (𝓝 0)
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/24)).comp tendsto_natCast_atTop_atTop
  have hSmall (side : Bool) : ∀ᶠ N in atTop,
      (coeff side * gridScale N) * (2 * (W + η)) < Real.pi := by
    have h := (hGrid.const_mul (coeff side)).mul_const (2 * (W + η))
    exact h.eventually_lt_const (by simpa only [mul_zero, zero_mul] using Real.pi_pos)
  refine ⟨η, hη, ?_⟩
  filter_upwards [hSmall false, hSmall true] with N hFalse hTrue
  intro L C T S r hPulse hDesign ε hε hεη hRim hSmooth F
  have hF : F = rimPhasePair S T r := rfl
  have hValue (β : Param) (hβ : β ∈ P.box) : ‖rimPhasePair S T r β - Z β‖ ≤ ε := by
    rw [Prod.norm_def]
    apply max_le
    · simpa [rimPhasePair, Z, Real.norm_eq_abs, Canonical.Stations.phase] using
        (hRim 0 (by decide) ⟨β,hβ⟩).2.2.1
    · simpa [rimPhasePair, Z, Real.norm_eq_abs, Canonical.Stations.phase] using
        (hRim 1 (by decide) ⟨β,hβ⟩).2.2.1
  have hValueDerivative : 2*ε/δ ≤ s/8 := by
    apply (div_le_iff₀ hδ).mpr
    change ε ≤ s*δ/16 at hεη
    linarith
  have hCenter : P.center ∈ P.box := Metric.mem_closedBall_self P.positive.1.le
  refine ⟨(hRim 0 (by decide) ⟨P.center,hCenter⟩).1,
    (hRim 1 (by decide) ⟨P.center,hCenter⟩).1, ?_, ?_⟩
  · intro β hβ
    rw [hF]
    have hd := (hSmooth β hβ).1.add (P.fullRank β hβ).1
    have hEq : (fun γ => rimPhasePair S T r γ - Z γ + Z γ) = rimPhasePair S T r := by
      funext γ
      exact sub_add_cancel _ _
    have hd' : DifferentiableAt ℝ (fun γ => rimPhasePair S T r γ - Z γ + Z γ) β := hd
    rw [hEq] at hd'
    refine ⟨hd', ?_⟩
    exact (divided_rim_derivative_compare (S := S) (T := T) r hδ hδR hε hM
      (fun γ hγ => (hSmooth γ hγ).1) (fun γ hγ => (hSmooth γ hγ).2.1) hValue
      (fun γ hγ => (hSmooth γ hγ).2.2) hRef hβ).trans (by linarith)
  · intro β hβ γ hγ i hi
    have hi' : i.val < 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with hi | hi <;> subst i <;> decide
    let d := rimDenominator T i (T.arms i r)
    let a := Canonical.Stations.phase S P (T.arms i r)
    have hd : 0 < d := (hRim i hi' ⟨β,hβ⟩).1
    have hDenScale : d = coeff (decide (i ≠ 0)) * gridScale N := by
      dsimp only [d, coeff]
      rw [installed_rim_denominator i hi' r, hPulse, hDesign]
      ring
    have hPhase (v : Param) (hv : v ∈ P.box) : ‖a v‖ ≤ d * (W + η) := by
      let q := if i = 0 then (Z v).1 else (Z v).2
      have hq : ‖q‖ ≤ W := by
        dsimp only [q]
        split
        · exact (norm_fst_le (Z v)).trans (hW v hv)
        · exact (norm_snd_le (Z v)).trans (hW v hv)
      have hErr : ‖a v / d - q‖ ≤ ε := by
        simpa only [a, d, q, Z, Canonical.Stations.phase, Real.norm_eq_abs] using
          (hRim i hi' ⟨v,hv⟩).2.2.1
      have hNorm : ‖a v / d‖ ≤ W + η := by
        calc
          _ = ‖(a v / d - q) + q‖ := by rw [sub_add_cancel]
          _ ≤ ‖a v / d - q‖ + ‖q‖ := norm_add_le _ _
          _ ≤ _ := by linarith
      rw [norm_div, Real.norm_of_nonneg hd.le] at hNorm
      simpa only [mul_comm d] using (div_le_iff₀ hd).mp hNorm
    change ‖a β - a γ‖ ≤ Real.pi
    calc
      _ ≤ ‖a β‖ + ‖a γ‖ := norm_sub_le _ _
      _ ≤ d * (2 * (W + η)) := by linarith [hPhase β hβ, hPhase γ hγ]
      _ ≤ _ := by
        rw [hDenScale]
        cases decide (i ≠ 0)
        · exact hFalse.le
        · exact hTrue.le

theorem pilotRimSecants (D : PilotSettings.Design) {s M : ℝ}
    (hs : 0 < s) (hM : 0 ≤ M)
    (hRef : let F := fun β => faceSlopes (P.D β).g b
      ∀ β ∈ P.box, ‖fderiv ℝ F β - fderiv ℝ F P.center‖ ≤ s/4) :
    ∃ η > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ {L C : ℝ} (T : PilotPlan w P N L C)
      (S : History → Tangent) (r : Record), T.h₀ = pilotChosenPulse → T.design = D →
      ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ η →
      (∀ i : Fin 6, i.val < 2 → ∀ β, rim S T i (T.arms i r) β ε) →
      (let R := fun β => rimPhasePair S T r β - faceSlopes (P.D β).g b
       ∀ β ∈ P.box, DifferentiableAt ℝ R β ∧ DifferentiableAt ℝ (fderiv ℝ R) β ∧
          ‖fderiv ℝ (fderiv ℝ R) β‖ ≤ M) →
      let F := phasePair S T r (leftArm 0) (rightArm 0)
      0 < divisor T r (leftArm 0) ∧ 0 < divisor T r (rightArm 0) ∧
      (∀ β ∈ P.box, DifferentiableAt ℝ F β ∧
        ‖fderiv ℝ F β - fderiv ℝ (fun β => faceSlopes (P.D β).g b) P.center‖ ≤ s/2) ∧
      (∀ β ∈ P.box, ∀ γ ∈ P.box, ∀ i ∈ ({leftArm 0,rightArm 0} : Finset (Fin 6)),
        ‖Canonical.Stations.phase S P (T.arms i r) β -
          Canonical.Stations.phase S P (T.arms i r) γ‖ ≤ Real.pi) := by
  obtain ⟨η,hη,hSecants⟩ := pilotRimSecants_rimX (w := w) (P := P) D hs hM hRef
  refine ⟨η,hη,?_⟩
  apply hSecants.mono
  intro N hN L C T S r hPulse hDesign
  exact hN T S r hPulse (congrArg PilotSettings.Design.rimX hDesign)

end QG.Scalar.Measurements.Stations
