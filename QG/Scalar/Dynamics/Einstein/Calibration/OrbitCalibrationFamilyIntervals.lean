import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationFamily
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRingScale
import QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervalVolume

/-! `sp:II:qu:calibration`. The gain from restricting one slot to a small volume pays the
interval test at all dates of each signed arc. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open Canonical.RadialDelay (legEnergy)
open QG.Scalar.Geometry (xNorm_nonneg xNorm_eq_of_ae)
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private orbit_ring_indicator_congr from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRingScale
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

namespace OrbitBank

variable {S : ℕ → OrbitBank} {c : Constants} {r : ℝ} {x p : ℕ → Amp}
    {L s : ℕ → ℝ} {y : ℕ → ℝ → Amp}

local notation "Ical" => uIcc 0 (-1:ℝ)

private theorem thin_cost {l a K : ℝ} (hl : 1 ≤ l) (ha : a ≤ l^(-3/10:ℝ))
    (hK : K ≤ l^(1/10:ℝ)) :
    K * Real.sqrt a ≤ (l^(-1/200:ℝ))^2 := by
  have hp := zero_lt_one.trans_le hl
  calc
    _ ≤ l^(1/10:ℝ) * Real.sqrt (l^(-3/10:ℝ)) :=
      mul_le_mul hK (Real.sqrt_le_sqrt ha) (Real.sqrt_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le, ← Real.rpow_add hp,
        ← Real.rpow_mul_natCast hp.le]
      exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)

theorem Family.intervals (h : Family S c r x y) (hp : OrbitCalibrationPoint c L p)
    (he : ∀ n, toEnergy c (p n) =ᵐ[volume] x n) (hL : Tendsto L atTop atTop)
    (hPay : subpower atTop L (fun n => (S n).thinPrice c) 0) (hs : ∀ n, s n ∈ Ical) :
    OpeningIntervals c L (fun n => toAmp c (y n (s n))) := by
  obtain ⟨K,hK,hI⟩ := hp.entry.intervals
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [h.flow,hI,hL.eventually_ge_atTop 1,hL.eventually (opening_interval_volume c),
    hPay (1/10) (by norm_num)] with n hn hi hl hv hP lo top hlo hOrder hTop hWidth
  let A := (legEnergy c) ⁻¹' Icc lo top
  have hA : MeasurableSet A := measurableSet_Icc.preimage (by unfold legEnergy; fun_prop)
  obtain ⟨hFin,hVol⟩ := hv lo top hlo hOrder hTop hWidth
  have hMass := hi lo top hlo hOrder hTop hWidth
  rw [orbit_ring_indicator_congr (he n)] at hMass
  rw [zero_add,abs_of_nonneg ((S n).thin_price_nonneg c)] at hP
  rw [orbit_ring_indicator_congr (toEnergy_toAmp c (y n (s n)))]
  have hl₀ := zero_le_one.trans hl
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  refine (hn.thin hA hFin (hs n)).trans
    ((add_le_add (pow_le_pow_left₀ (Real.sqrt_nonneg _) hMass 2)
      (thin_cost hl hVol hP)).trans ?_)
  nlinarith only [mul_nonneg hK (sq_nonneg (L n ^ (-1/200:ℝ)))]

theorem Family.moving (h : Family S c r x y) (hp : OrbitCalibrationPoint c L p)
    (he : ∀ n, toEnergy c (p n) =ᵐ[volume] x n) (hL : Tendsto L atTop atTop)
    (hPay : subpower atTop L (fun n => (S n).thinPrice c) 0) (hs : ∀ n, s n ∈ Ical) :
    OrbitCalibrationPoint c L (fun n => toAmp c (y n (s n))) := by
  refine ⟨⟨?_,h.intervals hp he hL hPay hs⟩,?_,?_⟩
  · simpa only [abs_one] using h.input (entry_label hp he) hs
  · obtain ⟨η,hη,hM⟩ := hp.positive
    refine ⟨η/4,by positivity,?_⟩
    filter_upwards [h.flow,hM] with n hn hm
    rw [xNorm_eq_of_ae 0 (toEnergy_toAmp c (y n (s n)))]
    rw [xNorm_eq_of_ae 0 (he n)] at hm
    have hSq := pow_le_pow_left₀ (div_nonneg (xNorm_nonneg 0 (x n)) (by norm_num)) (hn.lower (hs n)) 2
    linarith only [hm,hSq]
  · filter_upwards [h.flow] with n hn
    rw [xNorm_eq_of_ae 2 (toEnergy_toAmp c (y n (s n)))]
    exact (hn.cap _).trans hn.small.unit

theorem Family.track (h : Family S c r x y) (hp : OrbitCalibrationPoint c L p)
    (he : ∀ n, toEnergy c (p n) =ᵐ[volume] x n) (hL : Tendsto L atTop atTop)
    (hPay : subpower atTop L (fun n => (S n).thinPrice c) 0) :
    OrbitCalibrationTrack c Ical L (fun n => Flow.path (y n)) := by
  refine ⟨h.flow.mono (fun _ hn => hn.curve),fun t ht => ?_⟩
  simpa only [fun n => Flow.path_eq (y n) (ht n)] using
    h.moving hp he hL hPay ht

end OrbitBank

end QG.Scalar.Dynamics.Einstein
