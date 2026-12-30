import QG.Scalar.Fields.Flight.Columns.FlightFramePacket
import QG.Scalar.Fields.Flight.Screen.FlightFrameReading
import QG.Scalar.Fields.Flight.Screen.FlightFrameTruncate
import QG.Scalar.Fields.Flight.Screen.FlightFramePairing

/-! At the actual date, an energy estimate on the uncut inverse gives
the ordinary fit of the exact solution. The same projected complex
series supplies both real components. -/

noncomputable section

open Filter MeasureTheory Set Metric

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations
open Geometry.DifferenceProof (mapValid)
open QG.Scalar.Laboratory.PilotGrazingFrozenSymbol (ordinaryPacket)
open private amplitude_ordinaryPacket from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFrozenSymbol

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}

theorem flight_frame_sample (F : EinsteinFlow c) (B : SeedBox e hχ b τ center)
    {D V R A W M : ℝ} (hD : 0 ≤ D) (L : ℕ) (hV : 1 ≤ V) (hR : 1 ≤ R)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hM : 0 ≤ M)
    (n : ℕ) (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q) :
    ∃ C ≥ (1:ℝ), ∀ {θ : Param} {t : ℝ} {Y : FrameOp}, FlightFrameLogAt B θ t D Y →
    ∀ {q : List (Factor)}, q.length ≤ L → (∀ d ∈ q, FlightFrameShift b V d) →
    ∀ {T : Tangent}, FlightFrameAt b R Y q T →
    ∀ {l : ℝ} {y p : Space3} {m : Amp}, 16 ≤ l → y ≠ 0 → 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
      FlightFrameSeries n S l y p m →
      let lam := (B.A θ).ψ (t,‖y‖)^4
      let r := l * Real.sqrt l
      0 < lam ∧ Real.sqrt lam ≤ C ∧ (Real.sqrt lam)⁻¹ ≤ C ∧ normAmp m ≤ C ∧
      0 < r ∧ 2*r ≤ ‖l^2 • p‖ ∧
      (∀ a, (∫ k in {k : Space3 | r ≤ ‖k-l^2 • p‖}, ‖m k a‖^2) ≤ (C*l⁻¹)^2) ∧
      (∀ {a : ℂ}, ‖a‖ = 1 →
        let f := flightFrameSeed c T l (a • m)
        AmpCore c f ∧ xNorm 1 f ≤ C*l^3 ∧
        normAmp (T.inverse (a • m) - ordinaryPacket lam (a • m)) ≤ C * (Real.sqrt l)⁻¹ ∧
        normAmp (toAmp c f - ordinaryPacket lam (a • m)) ≤ C * (Real.sqrt l)⁻¹) ∧
      ∀ {z : Amp} {d : ℝ}, F.TangentInterval A z d →
      F.TangentInterval A (F.flow z t) d → 2*|t| ≤ d →
      ∀ {a : ℂ} {f : Amp}, ‖a‖ = 1 → AmpCore c f → Amplitude (toAmp c (toAmp c f)) →
      normAmp (toAmp c (toAmp c f)) ≤ W*l →
      normAmp (F.tangent z f t - toEnergy c (T.inverse (a • m))) ≤ M*(l⁻¹)^8 →
        normAmp (toAmp c (F.tangent z f t) - ordinaryPacket lam (a • m)) ≤
          C * (Real.sqrt l)⁻¹ := by
  obtain ⟨P,hP,hPacket⟩ := flight_frame_packet B.spans.1 n S hS
  obtain ⟨J,hJ,hRead⟩ := flight_frame_reading B hD L hV
  obtain ⟨H,hH,hCut⟩ := flight_frame_truncate c B.spans.1 hR hP
  let K := Real.sqrt ((A*W+H)*(M+H))
  let C := max P (max J (K + (H + J*(3*P))))
  have hPC : P ≤ C := le_max_left ..
  have hJC : J ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hKC : K + (H + J*(3*P)) ≤ C := (le_max_right ..).trans (le_max_right ..)
  have hH₀ := zero_le_one.trans hH
  have hP₀ := zero_le_one.trans hP
  have hJ₀ := zero_le_one.trans hJ
  refine ⟨C,hP.trans hPC,?_⟩
  intro θ t Y hY q hq hShift T hT l y p m hl hy hp₀ hp₁ hSeries lam r
  obtain ⟨hLam,hRoot,hInv,hFit⟩ := hRead hY hq hShift hT hy
  obtain ⟨hr,hSep,hTail,hNear,hm,hPlus,hPlus',hMinus,hLow⟩ :=
    hPacket hl hp₀ hp₁ hSeries
  have hl₁ : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 16).trans hl
  have hl₀ := zero_lt_one.trans_le hl₁
  have hi := inv_nonneg.mpr hl₀.le
  have hρ := inv_nonneg.mpr (Real.sqrt_nonneg l)
  have hScale (j : ℕ) (hj : j ≠ 0) : (l⁻¹)^j ≤ (Real.sqrt l)⁻¹ :=
    (pow_le_of_le_one hi (inv_le_one_of_one_le₀ hl₁) hj).trans
      (inv_anti₀ (Real.sqrt_pos.mpr hl₀)
        (Real.sqrt_le_iff.mpr ⟨hl₀.le,le_self_pow₀ hl₁ (by decide)⟩))
  have hRaw {a : ℂ} (ha : ‖a‖ = 1) :
      let f := flightFrameSeed c T l (a • m)
      AmpCore c f ∧ Amplitude (toAmp c (toAmp c f)) ∧ normAmp (toAmp c (toAmp c f)) ≤ H ∧
      Amplitude (toEnergy c (T.inverse (a • m))) ∧
      normAmp (f - toEnergy c (T.inverse (a • m))) ≤ H*(l⁻¹)^14 ∧ xNorm 1 f ≤ H*l^3 ∧
      normAmp (T.inverse (a • m) - ordinaryPacket lam (a • m)) ≤ J*(3*P)*(Real.sqrt l)⁻¹ ∧
      normAmp (toAmp c f - ordinaryPacket lam (a • m)) ≤ (H + J*(3*P))*(Real.sqrt l)⁻¹ := by
    intro f
    obtain ⟨hw,hw',hDouble,hu,hE,hAmp,hSmall,hX⟩ :=
      hCut hl₁ hT.1 hT.2.1 hSeries.1 hm hPlus hPlus' hMinus hLow ha
    have hAm := amplitude_smul a hSeries.1
    have hOrd := amplitude_ordinaryPacket lam hAm
    have hU := mapValid T.continuous.2 hAm
    have hFit' := hFit hAm (mul_nonneg hP₀ hi) (mul_nonneg hP₀ hρ) (hNear.phase ha)
    have hh := mul_le_mul_of_nonneg_left (hScale 2 (by decide)) hP₀
    have hh' := mul_le_mul_of_nonneg_left (show l⁻¹ ≤ (Real.sqrt l)⁻¹ by
      simpa only [pow_one] using hScale 1 (by decide)) hP₀
    have hPrice : normAmp (T.inverse (a • m) - ordinaryPacket lam (a • m)) ≤
        J*(3*P)*(Real.sqrt l)⁻¹ := by
      refine hFit'.trans ?_
      rw [mul_assoc J]
      exact mul_le_mul_of_nonneg_left ((add_le_add (hSmall.trans hh)
        (add_le_add le_rfl hh')).trans_eq (by ring)) hJ₀
    refine ⟨hw,hw',hDouble,hu,hE,hX,hPrice,?_⟩
    rw [add_mul]
    exact (flight_frame_triangle hw.2 hU hOrd).trans (add_le_add
      (hAmp.trans (mul_le_mul_of_nonneg_left (hScale 16 (by decide)) hH₀)) hPrice)
  refine ⟨hLam,hRoot.trans hJC,hInv.trans hJC,hm.trans hPC,hr,hSep,fun a =>
    (hTail a).trans (pow_le_pow_left₀ (mul_nonneg hP₀ hi)
      (mul_le_mul_of_nonneg_right hPC hi) 2),?_,?_⟩
  · intro a ha f
    obtain ⟨hw,_,_,_,_,hX,hPrice,hAmp⟩ := hRaw ha
    have hWidth : H + J*(3*P) ≤ C := (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hKC
    exact ⟨hw,hX.trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (by positivity)).trans hWidth) (by positivity)),
      hPrice.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left hH₀).trans hWidth) hρ),
      hAmp.trans (mul_le_mul_of_nonneg_right hWidth hρ)⟩
  intro z d hFor hRev ht a f ha hf hf' hInv' hError
  obtain ⟨hw,hw',hDouble,hu,hE,_,_,hAmp⟩ := hRaw ha
  have hPair := flight_frame_pairing F hA hW hM hH₀ hFor hRev ht hl₁ hf hw hf' hw'
    hInv' hDouble hu hE hError
  have hOrd := amplitude_ordinaryPacket lam (amplitude_smul a hSeries.1)
  have hVt := ((hFor.physical hf).1 t (by linarith only [ht,abs_nonneg t])).1.2
  refine (flight_frame_triangle hVt hw.2 hOrd).trans ((add_le_add hPair hAmp).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hKC hρ

end QG.Scalar.Fields
