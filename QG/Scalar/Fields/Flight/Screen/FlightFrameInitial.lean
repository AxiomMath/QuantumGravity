import QG.Scalar.Fields.Flight.Screen.FlightFrameAxis
import QG.Scalar.Fields.Flight.Screen.FlightFrameRamp
import QG.Scalar.Fields.Flight.Screen.FlightFrameRaw
import QG.Scalar.Fields.Flight.Screen.TTMomentumCoordinates
import QG.Scalar.Geometry.Flow.TangentAmplitude

/-! The time-zero estimates in the signed evolution use the same
projected series as the envelope dynamics. -/

noncomputable section

open Filter MeasureTheory
open scoped SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory QG.Scalar.Geometry QG.Scalar.Measurements.Stations
open Geometry.DifferenceProof (mapValid normCongr)
open private frame_pair_phase from QG.Scalar.Fields.Flight.Screen.FlightFramePair
open private toAmp_sub_eq from QG.Scalar.Geometry.Flow.TangentAmplitude
open private amplitude_congr from QG.Scalar.Geometry.Flow.Composition

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

private theorem frame_initial_triangle {u v w : Amp} (hu : Amplitude u)
    (hv : Amplitude v) (hw : Amplitude w) :
    normAmp (u-w) ≤ normAmp (u-v) + normAmp (w-v) := by
  rw [← ampLp_norm (amplitude_sub hu hw),← ampLp_norm (amplitude_sub hu hv),
    ← ampLp_norm (amplitude_sub hw hv),ampLp_sub hu hw,ampLp_sub hu hv,ampLp_sub hw hv,
    norm_sub_rev (ampLp w) (ampLp v)]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- The j = 1, r = 16 term of PilotGrazingLaunchPath suffices for
both norms, with either phase taken before the real inverse. -/
theorem flight_frame_initial (c : Constants) {b R B P : ℝ} (hb : 0 < b) (hR : 1 ≤ R)
    (hP : 1 ≤ P) (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i) :
    ∃ K ≥ B, ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val →
    let l := Real.sqrt (κ i * ScalarModel.Stations.frequency N i)
    ∀ {T : Tangent}, StationWaveFrame b R T → StationWaveFrame b R (tangentInv T) →
    ∀ {z g : Amp}, SmoothEnergy z → Amplitude g →
    ∀ f : Component → 𝓢(Space3, ℂ),
    (∀ᵐ k ∂volume, g k = radialMeshFibreProjection k (fun a => faceFlatComplexFourier (f a) k)) →
    (∀ a, (∫ k, ((1+‖k‖/l^2)^1 * ‖z k a - faceFlatComplexFourier (f a) k‖)^2) ≤
      (P*(l⁻¹)^16)^2) →
    ∀ {a : ℂ}, ‖a‖ = 1 → ∀ {M ε lam : ℝ}, FlightFrameAxis c T N l R M B ε lam (a • z) →
      let u := toEnergy c (T.inverse (a • g))
      let w := flightFrameSeed c T l (a • z)
      Amplitude u ∧ Amplitude (toAmp c u) ∧
      normAmp (u-w) ≤ K*pilotDecay N 6 ∧ normAmp (toAmp c (u-w)) ≤ K*pilotDecay N 6 := by
  obtain ⟨C,hC,hRamp⟩ := flight_frame_ramp c hb hR
  let U := Real.sqrt (Fintype.card Component)
  obtain ⟨D,hD,hRate⟩ := flight_frame_rate κ hκ (le_max_left 1 (C*(U*P)))
  refine ⟨D+B,le_add_of_nonneg_left (zero_le_one.trans hD),?_⟩
  filter_upwards [hRate 1 zero_lt_one] with N hN
  intro i hi l T hT hI z g hz hg f he hErr a ha M ε lam hAxis u w
  obtain ⟨hl,_,h14,h16,_⟩ := hN i hi
  have hl₀ := zero_lt_one.trans_le hl
  have hz₀ := X_zero_iff.mp (hz 0)
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hEP : 0 ≤ P*(l⁻¹)^16 := mul_nonneg (zero_le_one.trans hP) (by positivity)
  obtain ⟨hW,hW'⟩ := flight_frame_raw f hg hz he hl hEP hErr
  obtain ⟨hWa,hWa',_⟩ := frame_pair_phase (amplitude_sub hg hz₀) ha _ hW
  rw [smul_sub] at hWa hWa'
  obtain ⟨ha₀,hd,hd'⟩ := hRamp hT hI hl (mul_nonneg hU hEP)
    (amplitude_smul a hg) (amplitude_smul a hz₀) hWa (hWa'.trans_le hW')
  let v := toEnergy c (T.inverse (a • z))
  obtain ⟨hw,_,_,_,_,_,_,hv₁,hEnergy,hAmp,_⟩ := hAxis
  have hv : Amplitude v := X_zero_iff.mp (lower_X (by decide : 0 ≤ 1) hv₁).1
  have hu : Amplitude u := by
    have h : Amplitude ((u-v)+v) := amplitude_add hd hv
    rwa [sub_add_cancel] at h
  have htg := mapValid T.continuous.2 (amplitude_smul a hg)
  have htz := mapValid T.continuous.2 (amplitude_smul a hz₀)
  have heq : toAmp c u =ᵐ[volume] T.inverse (a • g) := toAmp_toEnergy c _
  have h14' : normAmp (u-v) ≤ D * pilotDecay N 6 := by
    refine hd'.trans ?_
    have hPow : l^2 * (l⁻¹)^16 = (l⁻¹)^14 := by
      rw [show 16 = 2+14 from rfl,pow_add,← mul_assoc,← mul_pow,mul_inv_cancel₀ hl₀.ne',
        one_pow,one_mul]
    calc
      _ = C*(U*P) * (l^2*(l⁻¹)^16) := by ring
      _ ≤ _ := by
        rw [hPow]
        exact (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)).trans h14
  have h16' : normAmp (T.inverse (a • g) - T.inverse (a • z)) ≤ D * pilotDecay N 6 := by
    refine ha₀.trans ?_
    rw [← mul_assoc U,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)).trans h16
  refine ⟨hu,amplitude_congr heq.symm htg,?_,?_⟩
  · rw [add_mul]
    exact (frame_initial_triangle hu hv (X_zero_iff.mp (hw.1 0))).trans (add_le_add h14' hEnergy)
  rw [toAmp_sub_eq,normCongr (heq.sub (EventuallyEq.rfl (f := toAmp c w))),add_mul]
  exact (frame_initial_triangle htg htz hw.2).trans (add_le_add h16' hAmp)

end QG.Scalar.Fields
