import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingDatePairs

/-! Two candidate derivatives through the original ordered pulse integral. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
open QG.Scalar.Laboratory.PilotChordInverse QG.Scalar.Laboratory.PilotGrazingPhaseHessian
open scoped Classical Topology
open private twice_under_integral pulseMajorant norm_orderedWeight_le
  from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingPhaseHessian
open QG.Scalar.Laboratory.PilotGrazingDatePairs (measurable_candidate_fderiv)

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {w : Field x} {L b : ℝ}
  {e : Canonical.Background x} {H : Harmonics} {χ : Test} {P : Prior e χ b H}
  {S : History → Tangent}

theorem pilotRimParam_integral (a : Arm w L) {O : Set Param} (hO : IsOpen O)
    {β : Param} (hβ : β ∈ O) {M₀ M₁ M₂ : ℝ} (h₀ : 0 ≤ M₀) (h₁ : 0 ≤ M₁)
    (h₂ : 0 ≤ M₂)
    (meas : ∀ z ∈ O, Measurable (fun q => orderedWeight a.h q • returnedSkew S P a z q))
    (smooth : ∀ q, orderedWeight a.h q ≠ 0 →
      ContDiffOn ℝ 2 (fun z => returnedSkew S P a z q) O)
    (bounds : ∀ q z, z ∈ O → orderedWeight a.h q ≠ 0 →
      let f := fun z => returnedSkew S P a z q
      ‖f z‖ ≤ M₀ ∧ ‖fderiv ℝ f z‖ ≤ M₁ ∧ ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M₂) :
    let g := Canonical.Stations.phase S P a
    DifferentiableAt ℝ g β ∧ DifferentiableAt ℝ (fderiv ℝ g) β ∧
      ‖fderiv ℝ (fderiv ℝ g) β‖ ≤ M₂ * (∫ t, ‖a.h t‖)^2 := by
  let W := orderedWeight a.h
  let B := pulseMajorant a.h
  let skew (q : DatePair) (z : Param) := returnedSkew S P a z q
  let v (z : Param) (q : DatePair) := W q • skew q z
  let v₁ (z : Param) (q : DatePair) := W q • fderiv ℝ (skew q) z
  let v₂ (z : Param) (q : DatePair) := W q • fderiv ℝ (fderiv ℝ (skew q)) z
  have jets (q : DatePair) (z : Param) (hz : z ∈ O) :
      HasFDerivAt (fun p => v p q) (v₁ z q) z ∧
        HasFDerivAt (fun p => v₁ p q) (v₂ z q) z := by
    by_cases hq : W q = 0
    · have hz₂ (u : PhaseHessian) : (0 : ℝ) • u = 0 := by
        apply ContinuousLinearMap.ext
        intro p
        apply ContinuousLinearMap.ext
        intro q
        simp only [smul_apply,zero_apply,smul_eq_mul,zero_mul]
      simp only [v,v₁,v₂,hq,zero_smul,hz₂]
      exact ⟨hasFDerivAt_const (x := z) (c := (0 : ℝ)),
        hasFDerivAt_const (x := z) (c := (0 : PhaseDiff))⟩
    have cs := smooth q hq
    have hNear := hO.mem_nhds hz
    have h := ((cs.differentiableOn (by decide) z hz).differentiableAt hNear).hasFDerivAt
    have hd := (((cs.fderiv_of_isOpen (m := 1) hO (by decide)).differentiableOn
      one_ne_zero z hz).differentiableAt hNear).hasFDerivAt
    refine ⟨h.const_smul (W q), ?_⟩
    change HasFDerivAt (W q • fderiv ℝ (skew q)) (W q • fderiv ℝ (fderiv ℝ (skew q)) z) z
    exact hd.const_smul (W q)
  have meas₁ (z : Param) (hz : z ∈ O) : Measurable (v₁ z) := by
    have h := measurable_candidate_fderiv hO hz meas (fun q => (jets q z hz).1.differentiableAt)
    convert h using 1
    exact funext fun q => (jets q z hz).1.fderiv.symm
  have meas₂ (z : Param) (hz : z ∈ O) : Measurable (v₂ z) := by
    have h := measurable_candidate_fderiv hO hz meas₁ (fun q => (jets q z hz).2.differentiableAt)
    convert h using 1
    exact funext fun q => (jets q z hz).2.fderiv.symm
  have scale {G : Type} [SeminormedAddCommGroup G] [NormedSpace ℝ G]
      (q : DatePair) {u : G} {m : ℝ} (hm : 0 ≤ m) (hu : W q ≠ 0 → ‖u‖ ≤ m) :
      ‖W q • u‖ ≤ m * B q := by
    by_cases hq : W q = 0
    · rw [hq,zero_smul,norm_zero]
      exact mul_nonneg hm (by dsimp [B,pulseMajorant]; positivity)
    · rw [norm_smul, mul_comm m]
      exact mul_le_mul (norm_orderedWeight_le a.h q) (hu hq) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  let E : Fin 3 → ℝ := ![M₀,M₁,M₂]
  have major (q : DatePair) (z : Param) (hz : z ∈ O) :
      ‖v z q‖ ≤ E 0 * B q ∧ ‖v₁ z q‖ ≤ E 1 * B q ∧ ‖v₂ z q‖ ≤ E 2 * B q :=
    ⟨scale q h₀ (fun h => (bounds q z hz h).1),
      scale q h₁ (fun h => (bounds q z hz h).2.1),
      scale (G := PhaseHessian) q h₂ (fun h => (bounds q z hz h).2.2)⟩
  have hInt : Integrable a.h volume :=
    (a.valid.1 0).continuous.integrable_of_hasCompactSupport
      (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) a.valid.2.1)
  have hB : Integrable B volume := hInt.norm.mul_prod hInt.norm
  obtain ⟨hφ,hφ'⟩ := twice_under_integral hO hβ v v₁ v₂ (fun j q => E j * B q)
    (fun j => hB.const_mul (E j))
    (fun z hz => ⟨(meas z hz).aestronglyMeasurable, (meas₁ z hz).aestronglyMeasurable,
      (meas₂ z hz).aestronglyMeasurable⟩) major jets
  have hEq : Canonical.Stations.phase S P a = fun z => ∫ q, v z q := by
    funext z
    rw [phase_eq_ordered_skew]
    apply integral_congr_ae
    filter_upwards with q
    unfold v W skew orderedWeight returnedSkew
    split <;> simp only [smul_eq_mul,zero_mul]
    ring
  rw [hEq]
  refine ⟨hφ.differentiableAt,hφ'.differentiableAt,?_⟩
  rw [hφ'.fderiv]
  calc
    _ ≤ ∫ q, ‖v₂ β q‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ q, M₂ * B q := integral_mono_of_nonneg
      (.of_forall fun q => norm_nonneg (E := PhaseHessian) (v₂ β q)) (hB.const_mul _)
      (.of_forall fun q => (major q β hβ).2.2)
    _ = _ := by
      rw [integral_const_mul, show B = (fun q : DatePair => ‖a.h q.1‖ * ‖a.h q.2‖) from rfl,
        Measure.volume_eq_prod, integral_prod_mul (fun t => ‖a.h t‖) (fun t => ‖a.h t‖)]
      ring

end QG.Scalar.Measurements.Stations
