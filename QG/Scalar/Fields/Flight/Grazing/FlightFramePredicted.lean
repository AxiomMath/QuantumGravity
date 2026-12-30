import QG.Scalar.Fields.Flight.Screen.FlightFrameNearby
import QG.Scalar.Fields.Flight.Grazing.FlightFrameParameter
import QG.Scalar.Fields.Flight.Grazing.FlightFrameWide
import QG.Scalar.Fields.Flight.Screen.FlightFrameSymbol

/-! The signed generator test also suffices at the frozen
parameter. Use two frequency signs on the same physical frame.
All bounds on the principal symbol come from the actual cone. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped SchwartzMap Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open Barriers (modes)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Env" => 𝓢(Space3, ℂ)
local notation "Tensor" => Axis → Axis → Env

local notation "Phase" => Space3 × Space3
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Poly" => MvPolynomial (Fin 3) ℂ

open QG.Scalar.Laboratory.PilotGrazingFrozenSymbol QG.Scalar.Laboratory.PilotGrazingAmbient

theorem flight_frame_predicted {c : Constants} (F : EinsteinFlow c)
    {x : Realized c} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
    {b τ : ℝ} {center : Param} (B : SeedBox e hχ b τ center)
    (hτ : 0 < τ) (hFlow : e.flow = F.flow) (hSize : e.small ≤ F.size) (hTime : e.time ≤ F.time)
    (hRadius : e.radius ≤ F.base.radius) (hLift : e.lift = F.base.lift)
    {ρ : ℝ} (hIn : cthickening ρ (closedBall center B.r) ⊆ B.V ∩ {θ : Param | 0 < θ.1})
    {H : Harmonics} {C : ℝ} (V : ∀ θ ∈ closedBall center B.r,
      Canonical.Null.Inverse H (B.D θ) true C)
    {I : Band} (hI : I.B ≤ 7*b/8) (J : SeedPilotAnnulus B)
    (L : ℕ) {W : ℝ} (hW : 1 ≤ W) :
    ∃ D ≥ (0:ℝ), ∃ R ≥ (1:ℝ), ∃ E ≥ (1:ℝ), ∃ d > (0:ℝ),
    ∃ T₀ : ℕ → ℝ, (∀ j, 0 ≤ T₀ j) ∧
    ∀ {c' : ℝ}, 0 < c' → ∀ (order : ℕ → ℕ) (T : ℕ → ℝ), (∀ j, 0 ≤ T j) →
    ∀ (n : ℕ) (S : ℕ × ℕ → ℝ), (∀ j, 0 ≤ S j) → ∀ M ≥ (1:ℝ),
    ∀ ξ > (0:ℝ), ∀ᶠ l : ℝ in atTop, ∀ {θ : Param} {t : ℝ} {y p : Space3} {m : Amp},
      θ ∈ closedBall center B.r → t ∈ Icc 0 J.T → ‖y‖ ∈ Icc J.lo J.hi →
      1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → FlightFrameSeries n S l y p m →
      (∀ β ∈ closedBall θ ρ, ∀ Y : ℝ → FrameOp,
        (∀ s, |s| < τ/2 → FlightFrameLogAt B β s D (Y s)) →
        ∃ q : List (ℝ → Factor), q.length ≤ L ∧
          (∀ g ∈ q, FlightFrameShift b W (g t) ∧
            DifferentiableAt ℝ (fun s => (g s).1) t ∧ DifferentiableAt ℝ (fun s => (g s).2) t ∧
            ‖deriv (fun s => (g s).1) t‖ ≤ W ∧ ‖deriv (fun s => (g s).2) t‖ ≤ W) ∧
          let a := fun s => q.map (fun g => g s)
          let P := fun s => flightFrameInverse (Y s) (a s)
          DifferentiableAt ℝ P t → ‖P t‖ ≤ E → ‖deriv P t‖ ≤ E →
          ∀ U : Tangent, FlightFrameAt b R (Y t) (a t) U →
          ∀ (k : Space3) (u : Amp), (k = p ∧ u = m) ∨ (k = -p ∧ u = realMate m) →
          1/2 ≤ ‖k‖ → ‖k‖ ≤ 2 → FlightFrameSeries n S l y k u →
          ∀ (hu : Amplitude u) (A : Phase → ℂ),
          (∀ z ∈ ball (0:Phase) d, A z =
            (ScalarModel.Stations.coneFrequency (B.D β).g t (y+z.1) (k+z.2) : ℂ)) →
          PilotGrazingSymbolBounds l c' 0 0 order (T₀+T) A →
          ∃ G : Component → Component → Phase → ℂ,
            (∀ i j, PilotGrazingSymbolBounds l c' 0 0 order (T₀+T) (G i j)) ∧
            ∀ w, FlightFrameSymbol n S l y k A G (amplitudePoint hu) w →
              normAmp (flightFrameVelocity c l (P t) (deriv P t) 1 (amplitudePoint hu) w -
                vectorField (F.gradient.linearization (F.flow (energyData c (seedLabel c χ β)) t)
                  (flightFrameSeed c U l u))) ≤ M) →
      let u := (ball (l^2 • p) (l * Real.sqrt l)).indicator m
      let lam := (B.A θ).ψ (t,‖y‖)^4
      FlightGrazingPrincipal F B ρ ξ θ t y p (l^2) (toEnergy c (ordinaryPacket lam u)) u := by
  have hK : IsCompact (cthickening ρ (closedBall center B.r)) :=
    (isCompact_closedBall center B.r).cthickening
  obtain ⟨D,hD,R,hR,E,hE,nearby⟩ := flight_frame_nearby B hτ F.base hLift hRadius hK hIn L hW
  obtain ⟨d,hd,T₀,hT₀,wide⟩ := flight_frame_wide B hτ V hI J F.base hLift hRadius hK hIn
  refine ⟨D,hD,R,hR,E,hE,d,hd,T₀,hT₀,?_⟩
  intro c' hc' order T hT n S hS M hM ξ hξ
  have hSum (i) : 0 ≤ (T₀+T) i := add_nonneg (hT₀ i) (hT i)
  obtain ⟨A₀,_,symbol⟩ := flight_frame_symbol n S hS hc' order (T₀+T) hSum
  let Q := max E (max M A₀)
  have hEQ : E ≤ Q := le_max_left ..
  have hMQ : M ≤ Q := (le_max_left ..).trans (le_max_right ..)
  have hAQ : A₀ ≤ Q := (le_max_right ..).trans (le_max_right ..)
  filter_upwards [eventually_ge_atTop (1:ℝ),flight_frame_parameter F B hτ hFlow hSize hTime
    hRadius hLift hIn V hI J hD L hW hR (hE.trans hEQ) n S hS ξ hξ] with l hl read
  intro θ t y p m hθ ht hy hp hp' hm lower
  apply read hθ ht hy hp hp' hm
  intro β hβ
  have hβ' := closedBall_subset_cthickening hθ ρ hβ
  have hDate : |t| < τ/2 := by
    rw [abs_of_nonneg ht.1]
    exact ht.2.trans_lt (J.cap.trans_le (min_le_right ..))
  obtain ⟨Y,hY,price⟩ := nearby β hβ'
  obtain ⟨q,hq,hg,hLower⟩ := lower β hβ Y hY
  obtain ⟨hP,hP',hSlope,U,hU⟩ := price t hDate q hq hg
  let a := fun s => q.map (fun g => g s)
  let P := fun s => flightFrameInverse (Y s) (a s)
  refine ⟨Y t,a t,U,deriv P t,hY t hDate,by simpa only [a,List.length_map] using hq,
    ?_,hU,hSlope.trans hEQ,?_⟩
  · intro g h
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
    exact (hg f hf).1
  intro k u hu hu'
  have hSide : 1/2 ≤ ‖k‖ ∧ ‖k‖ ≤ 2 ∧ FlightFrameSeries n S l y k u := by
    rcases hu with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hp,hp',hm⟩
    exact ⟨by rwa [norm_neg],by rwa [norm_neg],hm.reverse.1⟩
  obtain ⟨A,hA,hBound⟩ := wide hβ' ht hy hSide.1 hSide.2.1
  have hF := hBound (c' := c') hl order T hT
  obtain ⟨G,hG,estimate⟩ := hLower hP hP' hSlope U hU k u hu hSide.1 hSide.2.1 hSide.2.2 hu' A hA hF
  have hCenter : A 0 = (ScalarModel.Stations.coneFrequency (B.D β).g t y k : ℂ) := by
    simpa only [Prod.fst_zero,Prod.snd_zero,add_zero] using hA 0 (mem_ball_self hd)
  obtain ⟨w,hw,hErr⟩ := symbol hl hSide.2.2 hu' hCenter hF hG
  exact ⟨w,hErr.trans (mul_le_mul_of_nonneg_right hAQ (zero_le_one.trans hl)),(estimate w hw).trans hMQ⟩

end QG.Scalar.Fields
