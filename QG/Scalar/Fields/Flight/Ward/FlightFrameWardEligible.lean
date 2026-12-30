import QG.Scalar.Fields.Flight.Ward.FlightFrameWardBand
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardEchoes

/-! The extra negative frequencies use the upper support of the
same incident data. At positive sign or low time frequency only the
original cutoffs on the low end of the packet are needed. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations QG.Scalar.Laboratory Records

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
  {B : SeedBox e hχ b τ center} {Q : Param × QuotientPoint → QuotientPoint}
  {V : In} {F : EinsteinFlow c} {m : ℕ} {W : Param → ℝ → FrameOp}

/-- An incident pair can be tested on the whole excluded set when
we know the upper edge of its support and the low incident echo. -/
def FlightFrameWardEligible (F : EinsteinFlow c) (V : In) (B : SeedBox e hχ b τ center)
    (Q : Param × QuotientPoint → QuotientPoint) (W : Param → ℝ → FrameOp)
    (m : ℕ) (θ : Param) (δ T : ℝ) (k : ℤ) (s η : ℝ) (w u : Label) : Prop :=
  (0 ≤ k ∨ |dialCenteredFreq T k| < δ*(1+s^2)) ∨
  1+s^2 < δ*|dialCenteredFreq T k| ∧ FlightFrameWardEchoes F V B Q W m ∧
    ∃ z : amplitudeSpace, ‖z‖ = 1 ∧
      ‖ampLp (amplitude c.hbar w) - (W θ 0 z).val‖ ≤ η ∧
      ‖ampLp (amplitude c.hbar u) - (W θ 0 (Complex.I • z)).val‖ ≤ η ∧
      ∀ᵐ r ∂volume, frameRep z.val r ≠ 0 → ‖r‖ ≤ s^2+10

theorem flight_frame_ward_eligible (echo : FlightFrameWardEchoes F V B Q W m)
    {θ : Param} {δ T s η : ℝ} {k : ℤ} (hk : FlightFrameWardIndex δ T k s)
    {a : Space3} (ha : ‖a‖ = 1) {z : Amp} (hz : Amplitude z) (hn : normAmp z = 1)
    (hs : tsupport z ⊆ ball (s^2 • a) 10) {w u : Label}
    (hw : ‖amplitudePoint (amplitude_valid c.quantum w) - W θ 0 (amplitudePoint hz)‖ ≤ η)
    (hu : ‖amplitudePoint (amplitude_valid c.quantum u) - W θ 0 (Complex.I • amplitudePoint hz)‖ ≤ η) :
    FlightFrameWardEligible F V B Q W m θ δ T k s η w u := by
  rcases hk with hk|hk|hk
  · exact Or.inl (Or.inl hk)
  · exact Or.inl (Or.inr hk)
  refine Or.inr ⟨hk,echo,amplitudePoint hz,?_,hw,hu,?_⟩
  · exact (ampLp_norm hz).trans hn
  have rep : frameRep (amplitudePoint hz).val =ᵐ[volume] z := frameRep_ampLp hz
  filter_upwards [rep] with r hr hr₀
  have hBall : r ∈ ball (s^2 • a) 10 :=
    hs (subset_tsupport z (fun h => hr₀ (hr.trans h)))
  have hDist : ‖r - s^2 • a‖ < 10 := by simpa only [Metric.mem_ball,dist_eq_norm] using hBall
  have hTri := norm_add_le (r - s^2 • a) (s^2 • a)
  rw [sub_add_cancel,norm_smul,Real.norm_of_nonneg (sq_nonneg s),ha,mul_one] at hTri
  linarith only [hTri,hDist]

end QG.Scalar.Fields
