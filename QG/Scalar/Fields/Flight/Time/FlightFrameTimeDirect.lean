import QG.Scalar.Fields.Flight.Time.FlightFrameTimeDrift
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeFlow
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeLower
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeChain
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeDial

/-! The direct time phase on a translated packet. Frequency and test
velocity are in physical coordinates. The dial uses the observer sign. -/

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
set_option maxHeartbeats 2400000

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Time" => Param × ℝ
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "Mat" => Matrix Component Component ℂ
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Factor" => (FrameOp) × (FrameOp)

open scoped InnerProductSpace SchwartzMap
open Canonical.Null

set_option backward.isDefEq.respectTransparency false

local notation "Cut" => amplitudeSpace →L[ℝ] RealFrameAmbient

open Records

local notation "Poly" => MvPolynomial Axis ℂ
local notation "Phase" => Space3 × Space3
local notation "Readout" => (Slots) →L[ℂ] ℂ

variable {c : Constants} {χ : Test} {F : EinsteinFlow c}
    {n m M : ℕ} {I K : Set (Time)} {D R B : ℝ}
    {G : Component → Component → Fin (n+1) → Time → Symbol}

def flightFrameTimeForcing (L : Time → Symbol)
    (G : Component → Component → Fin (n+1) → Time → Symbol)
    (m : ℕ) (l : ℝ) (P : Poly) (a : Component) (z : Time × Phase)
    (v : ℝ × Space3) : Slots :=
  flightFrameTimeDrift l z.2.1 z.2.2 P a v.2 +
    (v.1:ℂ) • (Complex.I • flightFrameTimeLower (m+1) l z.2.1 z.2.2 P a
      (L z.1) (fun i j r => G i j r z.1))

theorem flight_frame_time_direct (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hF : FlightFrameDegree I 1 (flightFrameFrequency F χ) (fun k => (‖k‖:ℂ)))
    (hG : ∀ i j r, FlightFrameSeparable I (G i j r) 0)
    (hD : 0 ≤ D) (hR : 0 ≤ R) (hB : 0 ≤ B) (m M : ℕ) (P : Poly) (a : Component) :
    ∃ C ≥ (0:ℝ), ∀ {l : ℝ}, 2 ≤ l →
      ∀ {x v : Amp} {V : In} {W : ℝ → FrameOp} {θ : Param} {σ : ℝ},
        FlightFrameTimeFlow F χ x V W G θ σ D m M →
        AmpCore c v → normAmp (toAmp c v) ≤ B →
      ∀ {s t : ℝ} {T : ℝ → ℝ}, HasDerivAt T t s → |t| ≤ R → |T s| ≤ σ → (θ,T s) ∈ K →
      ∀ {Y : ℝ → Space3} {w : Space3}, HasDerivAt Y w s →
      ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
      ∀ (k : ℤ) (b : ℝ) {d H : ℝ}, dialCenteredFreq b k +
        l^2 * (t * (flightFrameFrequency F χ (θ,T s) (Y s) p).re - ⟪p,w⟫_ℝ) = d * H →
      let Z := fun r : ℝ => (fourier k (r : AddCircle b) : ℂ) •
        flightFrameTimeTest F x v (flightFrameTimeCut c l) V W (T r)
      let u := fun r => Z r (Pi.single a (flightFrameTimeCarrier l (Y r) p P))
      let q := flightFrameTimeForcing (flightFrameFrequency F χ) G m l P a
        ((θ,T s),Y s,p) (t,w)
      ‖u s‖ ≤ C ∧ ∃ e : ℂ, ‖e‖ ≤ C * (l⁻¹)^m ∧ HasDerivAt u
        (Complex.I * ((d*H:ℝ):ℂ) * u s + (l:ℂ) * Z s q + e) s := by
  obtain ⟨A,hA,lower⟩ := flight_frame_time_lower hI hK hKI hF.sep hG P a m
  obtain ⟨L,hL,slot⟩ := flight_frame_time_slot P M
  have hL₀ := zero_le_one.trans hL
  let C := D*B*L + R*(D*B*A + D*B*L)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro l hl x v V W θ σ flow hv hBv s t T hT ht hσ hθ Y w hY p hp hp' k b d H he Z u q
  have hl₁ : 1 ≤ l := one_le_two.trans hl
  have hl₀ := zero_lt_one.trans_le hl₁
  let z := fun r => (Pi.single a (flightFrameTimeCarrier l (Y r) p P) : Slots)
  let U := flightFrameTimeTest F x v (flightFrameTimeCut c l) V W
  have hd := flight_frame_time_drift hl₀ P a hY p
  obtain ⟨hslot,hm⟩ := slot hl₁ (Y s) p a
  obtain ⟨price,test⟩ := flow _ hσ hl
  have hU : ‖U (T s)‖ ≤ D*B :=
    (price v hv).trans (mul_le_mul_of_nonneg_left hBv hD)
  have hLow := lower hl₁ _ hθ (Y s) p hp hp'
  dsimp only at hLow
  have hReal : flightFrameFrequency F χ (θ,T s) (Y s) p =
      ((flightFrameFrequency F χ (θ,T s) (Y s) p).re:ℂ) := rfl
  rw [hReal] at hLow
  have hZ := flight_frame_time_chain (mul_nonneg hD hB) ht hU hLow
    (u := fun r => U (T r) (z r)) rfl ((test p hp hp' hL₀).2 v hv rfl hT hd hm)
  obtain ⟨ha,e,he',hder⟩ := flight_frame_time_dial k hZ he
  refine ⟨?_,e,?_,hder⟩
  · change ‖(fourier k (s : AddCircle b) : ℂ) * U (T s) (z s)‖ ≤ C
    rw [norm_mul,ha,one_mul]
    exact ((U (T s)).le_opNorm _).trans
      ((mul_le_mul hU hslot (norm_nonneg _) (by positivity)).trans
        (le_add_of_nonneg_right (by positivity)))
  · have hi : 0 ≤ (l⁻¹)^m := by positivity
    refine he'.trans ?_
    calc
      _ ≤ R*(D*B*(A*(l⁻¹)^m) + D*B*L*(l⁻¹)^m) := by gcongr
      _ = R*(D*B*A + D*B*L)*(l⁻¹)^m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hi

end QG.Scalar.Fields
