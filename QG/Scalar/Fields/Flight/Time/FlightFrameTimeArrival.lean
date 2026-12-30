import QG.Scalar.Fields.Flight.Time.FlightFrameTimeSpatial
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeCore
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeGrowth

/-! Signed time bounds for both physical arrivals of one incident packet. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Scalar.Measurements.Stations Metric

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Time" => Param × ℝ
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Symbol" => Space3 → Space3 → ℂ

variable {c : Constants} {τ : ℝ}

def FlightFrameTimeArrivalPath (F : EinsteinFlow c) (x : Amp) (τ : ℝ) (j : ℕ)
    (M s η : ℝ) (w : Label) : Prop :=
  let v := fun t => F.tangent x (energyData c w) t
  AmpCore c (energyData c w) ∧ normAmp (toAmp c (energyData c w)) ≤ M ∧
  ContinuousOn (coordinates 2 ∘ v) (Icc (-(τ/4)) (τ/4)) ∧
  ∀ t, |t| ≤ τ/4 → AmpCore c (v t) ∧
    xNorm 2 (v t) + normAmp (toAmp c (v t)) ≤ M * s^36 ∧
    xNorm 17 (v t) ≤ M * s^36 ∧
    normAmp (weightedAmp (toAmp c (v t)) (fun k => (bracket k)⁻¹ ^ (j+2))) ≤
      M * (η + (s⁻¹)^(2*(j+1)))

def FlightFrameTimeArrival (F : EinsteinFlow c) (x : Amp) (τ : ℝ)
    (W : FrameOp) (j : ℕ) (M s η : ℝ) (w u : Label) : Prop :=
  2 ≤ s ∧ 0 < η ∧ η ≤ 1 ∧
    FlightFrameTimeArrivalPath F x τ j M s η w ∧ FlightFrameTimeArrivalPath F x τ j M s η u ∧
  ∃ z : amplitudeSpace, ‖z‖ = 1 ∧
    ‖ampLp (amplitude c.hbar w) - (W z).val‖ ≤ η ∧
    ‖ampLp (amplitude c.hbar u) - (W (Complex.I • z)).val‖ ≤ η ∧
    ∀ l : ℝ, 3*l^2+10 ≤ s^2 → ∀ᵐ k ∂volume, frameRep z.val k ≠ 0 → 3*l^2 ≤ ‖k‖

theorem flight_frame_time_arrivals (F : EinsteinFlow c) (hτ : 0 < τ) :
    ∃ cap > (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
      (B : SeedBox e hχ b τ center),
    (∀ θ ∈ closedBall center B.r, xNorm 6 (energyData c (B.z θ)) < cap) →
    ∀ {Q V m I p n} {g : Fin n → Param → ℝ → Factor} {G},
    FlightFrameTimeScreen F V B Q m I p g G →
    let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
    ∀ j : ℕ, ∀ D ≥ (1:ℝ), ∃ M ≥ (1:ℝ),
    ∀ θ ∈ closedBall center B.r, ∀ {s η : ℝ}, 2 ≤ s → η ∈ Ioc 0 1 →
    ∀ {a : Space3}, ‖a‖ = 1 →
    ∀ {z : Amp} (hz : Amplitude z), normAmp z = 1 → tsupport z ⊆ ball (s^2 • a) 10 →
    let y := amplitudePoint hz
    ∀ w u : Label,
    ‖amplitudePoint (amplitude_valid c.quantum w) - W θ 0 y‖ ≤ η →
    ‖amplitudePoint (amplitude_valid c.quantum u) - W θ 0 (Complex.I • y)‖ ≤ η →
    xNorm 17 (energyData c w) ≤ D*(1+s^2)^18 →
    xNorm 17 (energyData c u) ≤ D*(1+s^2)^18 →
      FlightFrameTimeArrival F (energyData c (B.z θ)) τ (W θ 0) j M s η w u := by
  obtain ⟨d, hd, K, hK, hCore⟩ := flight_frame_time_core F hτ
  obtain ⟨q, hq, hGrowth⟩ := flight_frame_time_growth F hτ
  refine ⟨min d q, lt_min hd hq, ?_⟩
  intro x e χ hχ b center B hSmall Q V m I p n g G hScreen W j D hD
  obtain ⟨C, hC, hHigh⟩ := hGrowth B
    (fun θ hθ => (hSmall θ hθ).trans_le (min_le_right ..)) 17
  obtain ⟨_, _, _, _, _, _, _, _, ⟨_, H, hH, hFrame⟩, hLow, _⟩ := hScreen
  obtain ⟨L, hL, hLow⟩ := hLow (j+1)
  let R := C * (D * (2:ℝ)^18)
  let N := K * (H+1)
  let M := max (max 1 L) (R+N)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hML : L ≤ M := (le_max_right 1 L).trans (le_max_left ..)
  have hMRN : R+N ≤ M := le_max_right ..
  have hHN : H+1 ≤ N := le_mul_of_one_le_left (by positivity) hK
  refine ⟨M, (le_max_left 1 L).trans (le_max_left ..), ?_⟩
  intro θ hθ s η hs hη a ha z hz hn hSupport y w u hw hu hwHigh huHigh
  have hy : ‖y‖ = 1 := (ampLp_norm hz).trans hn
  have hyI : ‖Complex.I • y‖ = 1 := by rw [norm_smul, Complex.norm_I, hy, one_mul]
  have hW : ‖W θ 0‖ ≤ H := ((hFrame θ hθ).1 0 (by simpa only [abs_zero] using
    (show 0 ≤ τ / 2 by positivity))).1
  let x₀ := energyData c (B.z θ)
  have hBase : SmoothEnergy x₀ := CarrierLabels.smoothLabels c (B.z θ)
  have hx₀ : xNorm 6 x₀ ≤ d := (hSmall θ hθ).le.trans (min_le_left ..)
  obtain ⟨⟨T, hT, hInterval⟩, _⟩ := hCore hBase hx₀ (t := τ)
    (by rw [abs_of_pos hτ])
  have hTime : τ / 4 ≤ τ := by linarith only [hτ]
  have hs₀ : 0 ≤ s := zero_le_two.trans hs
  have hs1 : 1 ≤ s^2 := one_le_pow₀ (one_le_two.trans hs)
  have hScale : (1+s^2)^18 ≤ (2:ℝ)^18 * s^36 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1+s^2)
      (show 1+s^2 ≤ 2*s^2 by linarith only [hs1]) 18
    simpa only [mul_pow, ← pow_mul] using h
  have hs36 : 1 ≤ s^36 := one_le_pow₀ (one_le_two.trans hs)
  have path (v : amplitudeSpace) (hv : v ∈ ({y,Complex.I • y} : Set amplitudeSpace))
      (hvNorm : ‖v‖ = 1) (label : Label)
      (near : ‖ampLp (amplitude c.hbar label) - (W θ 0 v).val‖ ≤ η)
      (initialHigh : xNorm 17 (energyData c label) ≤ D*(1+s^2)^18) :
      FlightFrameTimeArrivalPath F x₀ τ j M s η label := by
    have hInitial : AmpCore c (energyData c label) :=
      ⟨CarrierLabels.smoothLabels c label, energy_toAmp c label⟩
    have hInitialAmp : normAmp (toAmp c (energyData c label)) ≤ H+1 := by
      rw [← ampLp_norm hInitial.2,
        ampLp_congr hInitial.2 (amplitude_valid c.quantum label) (energy_toAmp_ae c label)]
      have hImage := (W θ 0).le_opNorm v
      rw [hvNorm, mul_one] at hImage
      have hImage' : ‖(W θ 0 v).val‖ ≤ H := hImage.trans hW
      exact (norm_le_norm_sub_add _ (W θ 0 v).val).trans
        (by linarith only [near, hη.2, hImage'])
    refine ⟨hInitial, hInitialAmp.trans (hHN.trans
      ((le_add_of_nonneg_left hR).trans hMRN)), ?_, ?_⟩
    · intro t ht
      have htT : |t| ≤ T := ((abs_le.mpr ht).trans hTime).trans
        (by simpa only [abs_of_pos hτ] using hT.le)
      exact ((hInterval.equation _ hInitial.1 t htT).2 2).continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨hTangent, hWeighted⟩ := hLow θ hθ hs ha hz hn hSupport v hv near t ht
      have h17 : xNorm 17 (F.tangent x₀ (energyData c label) t) ≤ R * s^36 := by
        calc
          _ ≤ C * xNorm 17 (energyData c label) := (hHigh θ hθ t ht _ hInitial.1).1
          _ ≤ C * (D * (1+s^2)^18) := mul_le_mul_of_nonneg_left initialHigh (zero_le_one.trans hC)
          _ ≤ C * (D * ((2:ℝ)^18 * s^36)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hScale (zero_le_one.trans hD)) (zero_le_one.trans hC)
          _ = _ := by simp only [R, mul_assoc]
      have h2 := (lower_X (by decide : 2 ≤ 17) (hTangent.1 17)).2.trans h17
      have hOp := (hCore hBase hx₀ (ht.trans hTime)).2
      have hAmp : normAmp (toAmp c (F.tangent x₀ (energyData c label) t)) ≤ N * s^36 :=
        ((hOp.bound _ hInitial).trans (mul_le_mul_of_nonneg_left hInitialAmp (zero_le_one.trans hK))).trans
          (le_mul_of_one_le_right hN hs36)
      refine ⟨hTangent, (add_le_add h2 hAmp).trans ?_, h17.trans ?_,
        hWeighted.trans (mul_le_mul_of_nonneg_right hML
          (add_nonneg hη.1.le (pow_nonneg (inv_nonneg.mpr hs₀) _)))⟩
      · rw [← add_mul]
        exact mul_le_mul_of_nonneg_right hMRN (by positivity)
      · exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right hN).trans hMRN) (by positivity)
  refine ⟨hs, hη.1, hη.2, path y (mem_insert ..) hy w hw hwHigh,
    path (Complex.I • y) (mem_insert_of_mem _ (mem_singleton _)) hyI u hu huHigh, y, hy, hw, hu, ?_⟩
  intro l hl
  have hRep : frameRep y.val =ᵐ[volume] z := frameRep_ampLp hz
  filter_upwards [hRep] with k hk hNonzero
  have hkBall : k ∈ ball (s^2 • a) 10 :=
    hSupport (subset_tsupport z (fun hz₀ => hNonzero (hk.trans hz₀)))
  have hkDist : ‖k - s^2 • a‖ < 10 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hkBall
  have hTriangle := norm_add_le (s^2 • a - k) k
  rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg (sq_nonneg s), ha, mul_one, norm_sub_rev] at hTriangle
  linarith only [hTriangle, hkDist, hl]

end QG.Scalar.Fields
