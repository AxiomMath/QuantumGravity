import QG.Scalar.Measurements.Stations.Recovery.StationBandSpaces
import QG.Scalar.Measurements.Stations.Pulses.StationPortNorm
import QG.Scalar.Measurements.Survey.Apparatus.PilotCoefficientAnalysis
import QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointFourier
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimVariation

/-! Uniform envelope and returned-axis bounds before the pilot cap is chosen. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.StationFlags
open QG.Canonical.Stations QG.Canonical.StationSources
open QG.Scalar.Laboratory.NativePilotAdmission
  (GrazingTensorHigh GrazingTensorInfrared grazingQuadratureVector)
open scoped Classical Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.ScalarModel.Stations (armPair)
open QG.Boson.Labels (fieldScale)
open QG.Canonical.PilotSettings (synthesis)
open QG.Scalar.Geometry.DifferenceProof (amplitudeReal amplitudeSum mapRealSum mapValid normCongr)
open QG.Scalar.Laboratory.NativePilotAdmission
  (grazingQuadratureVector_norm_sq grazingSynthesis_of_tensorBounds pilotCoordinates_norm_le_of_synthesis)
open private grazingWindow_data from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm
open private grazingCarrier_positive from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointJetBounds
open private rimWindow_variation_data from QG.Scalar.Measurements.Survey.Apparatus.PilotRimVariation

private theorem stationForceEnvelope_armPair {u h : ℝ → ℝ} {d e start stop : ℝ}
    (hPair : armPair u d e h) (hTime : start ≤ stop) :
    (∫ t in start..stop, |h t|) ≤ 2 := by
  obtain ⟨_, hSmooth, hNonneg, hMass, rfl⟩ := hPair
  have hIntegrable : Integrable u volume :=
    Integrable.of_integral_ne_zero (by rw [hMass]; exact one_ne_zero)
  have hContinuous (s : ℝ) : Continuous (fun t => u (t - s)) :=
    (hSmooth 0).continuous.comp (continuous_id.sub continuous_const)
  have hBump (s : ℝ) : (∫ t in start..stop, u (t - s)) ≤ 1 := by
    rw [intervalIntegral.integral_comp_sub_right, intervalIntegral.integral_of_le (sub_le_sub_right hTime s),
      ← hMass]
    exact setIntegral_le_integral hIntegrable (ae_of_all _ hNonneg)
  calc
    _ ≤ ∫ t in start..stop, (u (t - d) + u (t - e)) :=
      intervalIntegral.integral_mono_on hTime
        (((hContinuous d).sub (hContinuous e)).abs.intervalIntegrable _ _)
        (((hContinuous d).add (hContinuous e)).intervalIntegrable _ _)
        (fun t _ => (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hNonneg (t - d)),
          abs_of_nonneg (hNonneg (t - e))]))
    _ = (∫ t in start..stop, u (t - d)) + (∫ t in start..stop, u (t - e)) :=
      intervalIntegral.integral_add ((hContinuous d).intervalIntegrable _ _)
        ((hContinuous e).intervalIntegrable _ _)
    _ ≤ 2 := by linarith [hBump d, hBump e]

theorem StationAngularTransport.forceEnvelope {c : Constants} {x : Realized c}
    {w : Field x} {e : Canonical.Background x} {b : ℝ} {χ : Test}
    {P : Prior e χ b Barriers.modes} {K R : ℝ} {S : History → Tangent}
    (h : StationAngularTransport S P K) (hK : 1 ≤ K) (hR : 0 ≤ R)
    (W : PilotGrazingInstalledCosts) :
    ∃ A ≥ (1:ℝ), ∀ {N : ℕ} {L C : ℝ} (T : PilotPlan w P N L C), 0 < L →
    ∀ (i : Fin 6) (r : ScalarModel.Stations.Record) (β : P.box),
      let a := T.arms i r
      let g := returnedAxis S P a β.val
      (∀ {f y p}, T.sites i r = .rim f y p →
        (∫ t in a.start..a.stop, |a.h t|) = (∫ t in (0:ℝ)..1, |T.h₀ t|) ∧
        (normAmp (a.axis a.start) ≤ R → ∀ t ∈ tsupport a.h, normAmp (g t) ≤ K*R)) ∧
      ∀ {y p u date E}, T.sites i r = .grazing y p u date E →
        (∫ t in a.start..a.stop, |a.h t|) ≤ 2 ∧
        ∀ (f : Amp), Amplitude f → normAmp f ≤ R →
        ∀ side, GrazingTensorHigh (E side) (T.K i) W.high →
        GrazingTensorInfrared (E side) (T.K i) W.infrared →
        ∀ t ∈ bumpDates u (date side),
          (E side).coefficients t = Canonical.PilotSettings.coordinates
            ((E side).q (T.K i)) ((E side).p (T.K i))
            ((S [(P.z (T.predict i r).val,t)]).direct f) →
          let G := pilotBandAxes (S [(P.z β.val,t)]) (E side) (T.K i)
          (∀ j, Amplitude (G j)) ∧ stationSynthesisBound G A ∧
            ‖grazingQuadratureVector ((E side).coefficients t)‖ ≤ A ∧ normAmp (g t) ≤ A := by
  let B := (2 * ‖fieldScale c.hbar‖ * Real.sqrt c.hbar) * (Real.sqrt W.high + W.infrared)
  let M := K * B
  let V := B * (K * R)
  let A := 2 + M + V + M * V
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hB : 0 ≤ B := by
    have hInfrared := W.infrared_nonneg
    dsimp only [B]
    positivity
  have hM : 0 ≤ M := mul_nonneg hK₀ hB
  have hV : 0 ≤ V := mul_nonneg hB (mul_nonneg hK₀ hR)
  have hMV : 0 ≤ M * V := mul_nonneg hM hV
  have hA : 1 ≤ A := by dsimp only [A]; linarith
  have hMA : M ≤ A := by dsimp only [A]; linarith
  have hVA : V ≤ A := by dsimp only [A]; linarith
  have hMVA : M * V ≤ A := by dsimp only [A]; linarith
  refine ⟨A, hA, ?_⟩
  intro N L C T hL i r β a g
  constructor
  · intro f y p hSite
    constructor
    · let τ := a.stop - a.start
      have hτ : 0 < τ := sub_pos.mpr a.forward
      obtain ⟨_, _, _, hPulse, _, _⟩ := rimWindow_variation_data i r hSite
      change a.h = (fun t => T.h₀ ((t - a.start) / τ) / τ) at hPulse
      have hAbs (z : ℝ) : |z / τ| = τ⁻¹ * |z| := by
        rw [abs_div, abs_of_pos hτ, div_eq_inv_mul]
      rw [hPulse]
      simp_rw [hAbs]
      have hChange : (∫ t in a.start..a.stop, |T.h₀ ((t - a.start) / τ)|) =
          τ * ∫ t in (0 : ℝ)..1, |T.h₀ t| := by
        calc
          _ = ∫ t in (0 : ℝ)..τ, |T.h₀ (t / τ)| := by
            simpa only [sub_self] using intervalIntegral.integral_comp_sub_right
              (a := a.start) (b := a.stop) (f := fun z => |T.h₀ (z / τ)|) a.start
          _ = _ := by
            simpa only [zero_div, div_self hτ.ne', smul_eq_mul] using
              intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := τ)
                (fun z => |T.h₀ z|) hτ.ne'
      rw [intervalIntegral.integral_const_mul, hChange, ← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul]
    · intro hAxisNorm t ht
      have ht' := a.valid.2.1 ht
      have hStart : 0 ≤ a.start := T.limits.1.trans (T.limits.2.2 i r).1
      have hStop : a.stop ≤ P.time := (T.limits.2.2 i r).2.1.trans T.limits.2.1.le
      have hDate : t ∈ Icc 0 P.time := ⟨hStart.trans ht'.1, ht'.2.trans hStop⟩
      obtain ⟨_, _, _, _, _, hWindow⟩ := (T.limits.2.2 i r).2.2
      rw [hSite] at hWindow
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hAxis, _⟩ := hWindow
      have hAxisEq : a.axis t = a.axis a.start := (hAxis t).trans (hAxis a.start).symm
      calc
        normAmp (g t) ≤ K * normAmp (a.axis t) := ((h β t hDate).1.2 _ (a.valid.2.2 t)).2
        _ ≤ K * R := by rw [hAxisEq]; exact mul_le_mul_of_nonneg_left hAxisNorm hK₀
  intro y p u date E hSite
  have hWindow := grazingWindow_data T i r hSite
  refine ⟨stationForceEnvelope_armPair hWindow.2.1 a.forward.le, ?_⟩
  intro f hf hfR side hHigh hInfrared t ht hMatch G
  let F := E side
  let k := T.K i
  let U := S [(P.z β.val,t)]
  let predicted := S [(P.z (T.predict i r).val,t)]
  let raw (j : AxisIndex (Fin F.n)) := if j.2 then F.p k j.1 else F.q k j.1
  have hDate := Ioo_subset_Icc_self (pilotGrazing_registeredJetDates T hSite side ht)
  have hEndpoint := hWindow.1 side
  have hq (j : Fin F.n) : Amplitude (F.q k j) :=
    amplitudeReal _ (amplitude_valid c.quantum _)
  have hp (j : Fin F.n) : Amplitude (F.p k j) :=
    amplitudeReal _ (amplitude_valid c.quantum _)
  have hRaw (j : AxisIndex (Fin F.n)) : Amplitude (raw j) := by
    rcases j with ⟨j, _ | _⟩
    · exact hq j
    · exact hp j
  have hG (j : AxisIndex (Fin F.n)) : Amplitude (G j) :=
    mapValid U.continuous.2 (hRaw j)
  have hSynthesis (v : Fin F.n → Bool → ℝ) :
      normAmp (synthesis (F.q k) (F.p k) v) ≤ B * ‖grazingQuadratureVector v‖ :=
    (grazingSynthesis_of_tensorBounds F hL (grazingCarrier_positive hSite)
      W.high_nonneg W.infrared_nonneg hEndpoint.2.2.2.2.1 hHigh hInfrared v).1
  have hCoeff : ‖grazingQuadratureVector ((E side).coefficients t)‖ ≤ V := by
    rw [hMatch]
    refine (pilotCoordinates_norm_le_of_synthesis (F.q k) (F.p k) hq hp hB hSynthesis
      (mapValid predicted.continuous.1 hf)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hB
    exact ((h (T.predict i r) t hDate).1.2 f hf).1.trans (mul_le_mul_of_nonneg_left hfR hK₀)
  have hSum (v : Fin F.n → Bool → ℝ) :
      synthesis (F.q k) (F.p k) v = ∑ j : AxisIndex (Fin F.n), v j.1 j.2 • raw j := by
    simp only [synthesis, Fintype.sum_prod_type, Fintype.sum_bool, raw, Bool.false_eq_true,
      ite_true, ite_false]
    exact Finset.sum_congr rfl fun _ _ => add_comm _ _
  have hReturned (v : Fin F.n → Bool → ℝ) :
      normAmp (∑ j : AxisIndex (Fin F.n), v j.1 j.2 • G j) ≤ M * ‖grazingQuadratureVector v‖ := by
    have hv : Amplitude (synthesis (F.q k) (F.p k) v) := by
      rw [hSum]
      exact amplitudeSum _ fun j _ => amplitudeReal _ (hRaw j)
    have hMap := mapRealSum U.continuous.2 Finset.univ (fun j => v j.1 j.2)
      (fun j _ => hRaw j)
    change U.inverse (∑ j : AxisIndex (Fin F.n), v j.1 j.2 • raw j) =ᵐ[volume]
      ∑ j : AxisIndex (Fin F.n), v j.1 j.2 • G j at hMap
    rw [← hSum] at hMap
    rw [← normCongr hMap]
    refine ((h β t hDate).1.2 _ hv).2.trans ?_
    rw [show M = K * B from rfl, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hSynthesis v) hK₀
  refine ⟨hG, ?_, hCoeff.trans hVA, ?_⟩
  · intro z
    let v (j : Fin F.n) (s : Bool) := z (j, s)
    have hSumSq : (∑ j : AxisIndex (Fin F.n), (z j)^2) =
        ∑ j : Fin F.n, ((v j false)^2 + (v j true)^2) := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, v]
      exact Finset.sum_congr rfl fun _ _ => add_comm _ _
    have hNorm : ‖grazingQuadratureVector v‖ ≤ Real.sqrt (∑ j, (z j)^2) := by
      rw [← Real.sqrt_sq (norm_nonneg (grazingQuadratureVector v))]
      apply Real.sqrt_le_sqrt
      rw [grazingQuadratureVector_norm_sq, ← hSumSq]
      exact div_le_self (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
    exact (hReturned v).trans (mul_le_mul hMA hNorm (norm_nonneg _) (zero_le_one.trans hA))
  have hAxis := (hEndpoint.2.2.2.2.2.1 t ht).2.2.1
  calc
    normAmp (g t) ≤ K * normAmp (a.axis t) := ((h β t hDate).1.2 _ (a.valid.2.2 t)).2
    _ ≤ M * ‖grazingQuadratureVector ((E side).coefficients t)‖ := by
      change a.axis t = synthesis (F.q k) (F.p k) ((E side).coefficients t) at hAxis
      rw [hAxis, show M = K * B from rfl, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hSynthesis _) hK₀
    _ ≤ M * V := mul_le_mul_of_nonneg_left hCoeff hM
    _ ≤ A := hMVA

end QG.Scalar.Measurements.Stations
