import QG.Scalar.Measurements.Stations.Waves.StationWaveBallTest
import QG.Scalar.Measurements.Stations.Waves.StationWaveColumnSum
import QG.Scalar.Measurements.Stations.Waves.StationWaveDecay
import QG.Scalar.Measurements.Stations.Waves.StationWaveSlotOp

/-! From a single bounded Fourier packet to all the temporal launch tests. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical.Null Fields QG.Scalar.Geometry
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ ε cap l : ℝ} {center θ : Param}
    {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint}
    {B : SeedBox e hχ b τ center} {J : Set ℝ} {ψ : ℝ → ℝ}

local notation "Radial" => Lp ℂ 2 (volume : Measure ℝ)

open scoped Classical

attribute [local instance] flightFrameTopology

local notation "Time" => Param × ℝ
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Mat" => Matrix Component Component ℂ

/-- The displaced input is in just one Cartesian slot. All its translated
moments are available before the time and angular orders are chosen. -/
def StationWavePacketDecay {N : ℕ} (F : EinsteinFlow c) (B : SeedBox e hχ b τ center)
    (Q : Param × QuotientPoint → QuotientPoint) (l : ℝ) (ψ : ℝ → ℝ)
    (a : Param → List (ℝ → Factor)) (V : In)
    (G : Component → Component → Fin (N+1) → Time → Symbol) (p : Time → Function3) : Prop :=
  ∃ M ≥ (0:ℝ), ∃ δ > (0:ℝ), ∀ θ ∈ closedBall center B.r,
    ∀ i : ModeIndex × ℤ, i.1.type = .odd →
    ∀ s ≥ (2:ℝ), ∀ r : Space3, ‖r‖ = 1 →
    (0 ≤ i.2 ∨ |Records.dialCenteredFreq l i.2| < δ*(1+s^2)) →
    ∀ j : Component, ∀ f : FourierLp,
      (∀ᵐ k ∂volume, f k ≠ 0 → ‖k-s^2 • r‖ ≤ 9) →
      (∀ m, FlightFrameMoment s r m f (6^m * ‖f‖)) →
      let v := pilotGrazingMarchState F χ a V G p (θ,0) s
      let Z := stationWaveObserver B Q l ψ θ i
      let y : Slots := Pi.single j f
      ‖Z (v y).1 + Complex.I • Z (v (Complex.I • y)).1‖ ≤
        M * ‖f‖ / (1+s^2+((i.1.degree:ℝ)+|(i.2:ℝ)|))^15

/-- The Cartesian extraction preserves the incident shell almost everywhere.
Ball averaging gives a uniform price even on the unrestricted positive sign. -/
theorem StationWavePacketDecay.decay {N : ℕ} {F : EinsteinFlow c}
    {a : Param → List (ℝ → Factor)} {U : Out} {V : In}
    {G : Component → Component → Fin (N+1) → Time → Symbol} {p : Time → Function3}
    (h : StationWavePacketDecay F B Q l ψ a V G p)
    (hU : ∀ (u : amplitudeSpace) (j : Component), ⇑(U u j) =ᵐ[volume] fun k => frameRep u.val k j) :
    StationWaveDecay F B Q l ψ a U V G p := by
  obtain ⟨M,hM,δ,hδ,tests⟩ := h
  obtain ⟨C,hC,balls⟩ := stationWaveBallTest
  have hb := B.spans.1
  let D := (Fintype.card Component:ℝ) * (C * ((2+b)^13 * M) * ‖U‖)
  refine ⟨D/2,by dsimp only [D]; positivity,δ/(1+b),by positivity,?_⟩
  intro θ hθ v i hi H hH z hz hu cut Z u
  let d := (i.1.degree:ℝ) + |(i.2:ℝ)|
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hH₀ := zero_lt_one.trans_le hH
  let read := fun y => Z (v y).1 + Complex.I • Z (v (Complex.I • y)).1
  have bound (j : Component) :
      ‖read (Pi.single j (u j))‖ ≤ C * ((2+b)^13 * M / (1+H+d)^13) * ‖U‖ := by
    obtain ⟨T,hT⟩ := stationWaveSlotOp F χ a V G p (θ,0) Z j
    have value : T (u j) = read (Pi.single j (u j)) := hT 2 (u j)
    have hnorm : ‖u j‖ ≤ ‖U‖ := by
      refine (norm_le_pi_norm u j).trans ((U.le_opNorm _).trans_eq ?_)
      change ‖U‖ * ‖ampLp z‖ = ‖U‖
      rw [ampLp_norm hz.1,hu,mul_one]
    rw [← value]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hnorm (by positivity))
    apply balls (T := T) (w := Records.dialCenteredFreq l i.2) (sign := 0 ≤ i.2)
      hb hδ hH hd hM
    · intro s hs r hr allowed f support moments
      rw [hT s f]
      exact tests θ hθ i hi s hs r hr allowed j f support moments
    rcases cut with first | ⟨gap,shell⟩
    · exact Or.inl first
    refine Or.inr ⟨gap,?_⟩
    filter_upwards [hU (amplitudePoint hz.1) j,frameRep_ampLp hz.1] with k hk he
    intro ne
    apply (shell k (subset_tsupport z ?_)).1
    intro hzero
    apply ne
    change u j k = frameRep (ampLp z) k j at hk
    rw [hk,he,hzero]
    rfl
  have eq : read u = ∑ j : Component, read (Pi.single j (u j)) :=
    stationWaveColumnSum F χ a V G p (θ,0) 2 Z u
  change ‖read u‖ ≤ _
  rw [eq, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine (norm_sum_le_of_le _ (fun j _ => bound j)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, D, d]
  rw [← add_assoc (1+H), ← mul_div_assoc, div_mul_eq_mul_div, ← mul_div_assoc]

end QG.Scalar.Measurements.Stations
