import QG.Scalar.Fields.Flight.Screen.FlightFrameSlab
import QG.Scalar.Fields.Flight.Screen.FlightFramePhysical
import QG.Scalar.Fields.Flight.Screen.FlightFrameAxis

/-! Uniform moving frames on the positive signed slab. The initial member
can be fixed first, including all the factors of the launch inverse. -/

noncomputable section

open Set Metric

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations
open Geometry.Dirichlet (StationaryEnergy)
open private frame_enlarge from QG.Scalar.Fields.Flight.Screen.FlightFramePhysical
open private frame_comp from QG.Scalar.Fields.Flight.Screen.FlightFrameProduct

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

attribute [local instance] flightFrameTopology

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}

theorem FlightFrameAt.mono {R S : ℝ} {A : FrameOp} {p : List (Factor)} {T : Tangent}
    (h : FlightFrameAt b R A p T) (hRS : R ≤ S) : FlightFrameAt b S A p T :=
  ⟨frame_enlarge h.1 hRS, frame_enlarge h.2.1 hRS, h.2.2⟩

/-- For every allowed list of corrections and prescribed starting
frame, use one graph bound uniformly on both halves of the strip. -/
theorem flight_frame_motion (B : SeedBox e hχ b τ center)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    {K : Set Param} (hK : IsCompact K) (hIn : K ⊆ B.V ∩ {θ : Param | 0 < θ.1})
    {d : ℝ} (hd : d < τ) {D₀ V : ℝ} (hD₀ : 0 ≤ D₀) (hV : 1 ≤ V) (L : ℕ) (R₀ : ℝ) :
    ∃ D ≥ D₀, ∃ R ≥ R₀, 1 ≤ R ∧
    ∀ {θ : Param}, θ ∈ K → ∀ (p : ℝ → List (Factor)),
      (∀ t, |t| ≤ d → (p t).length ≤ L ∧ ∀ q ∈ p t, FlightFrameShift b V q) →
    ∀ {A : FrameOp} {T : Tangent}, FlightFrameSlice B θ D₀ A → FlightFrameAt b R₀ A (p 0) T →
      ∃ (Y : ℝ → FrameOp) (U : ℝ → Tangent), Y 0 = A ∧ U 0 = T ∧
      ∀ t, |t| ≤ d → FlightFrameLogAt B θ t D (Y t) ∧ FlightFrameAt b R (Y t) (p t) (U t) := by
  have hDates : Icc (-d) d ⊆ Ioo (-τ) τ :=
    fun _ ht => ⟨(neg_lt_neg hd).trans_le ht.1,ht.2.trans_lt hd⟩
  obtain ⟨_,_,D',_,hDates'⟩ := flight_frame_slab B E hLift hRadius
    (hK.prod (isCompact_Icc (a := -d) (b := d))) (prod_mono hIn hDates)
  let D := max D₀ D'
  let M := ‖radialAngularFactor‖ * D
  let R := max R₀ (Real.exp M * Real.exp (L*V))
  have hD : 0 ≤ D := hD₀.trans (le_max_left ..)
  have hM : 0 ≤ M := mul_nonneg (norm_nonneg _) hD
  have hV₀ := zero_le_one.trans hV
  have hR : 1 ≤ R := (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hM)
    (Real.one_le_exp (by positivity : 0 ≤ (L:ℝ)*V))).trans (le_max_right ..)
  refine ⟨D,le_max_left ..,R,le_max_left ..,hR,?_⟩
  intro θ hθ p hp A T hA hT
  have hChoice (t : ℝ) : ∃ (Y : FrameOp) (U : Tangent), (t = 0 → Y = A ∧ U = T) ∧
      (|t| ≤ d → FlightFrameLogAt B θ t D Y ∧ FlightFrameAt b R Y (p t) U) := by
    by_cases ht : t = 0
    · subst t
      exact ⟨A,T,fun _ => ⟨rfl,rfl⟩,fun _ =>
        ⟨hA.at_zero.mono (le_max_left ..),hT.mono (le_max_left ..)⟩⟩
    by_cases hd' : |t| ≤ d
    · obtain ⟨Y,hY⟩ := (hDates' (θ,t) ⟨hθ,abs_le.mp hd'⟩).2.2
      have hLog : FlightFrameLogAt B θ t D Y := hY.mono (le_max_right ..)
      obtain ⟨hFactor,hPart⟩ := hLog.factor hD
      obtain ⟨U,hU,hU',hu⟩ := flight_frame_factor hFactor
      rw [hPart] at hu
      obtain ⟨hL,hShift⟩ := hp t hd'
      obtain ⟨W,hW,hW',hw⟩ := flight_frame_product (p t) (fun q hq => (hShift q hq).1)
      have hc : Real.exp M * Real.exp ((p t).length*V) ≤ R :=
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL) hV₀)) (Real.exp_pos M).le).trans
          (le_max_right ..)
      refine ⟨Y,tangentComp U W,fun h => (ht h).elim,fun _ =>
        ⟨hLog,frame_enlarge (frame_comp (Real.exp_pos _).le (Real.exp_pos _).le hU hW) hc,?_,?_⟩⟩
      · rw [tangentInv_comp]
        exact frame_enlarge (frame_comp (Real.exp_pos _).le (Real.exp_pos _).le hW' hU')
          ((mul_comm ..).le.trans hc)
      intro f hf
      obtain ⟨hg,hg'⟩ := (hu hf).1
      obtain ⟨hv,hv'⟩ := (hw hg).1
      obtain ⟨hk,hk'⟩ := (hw hf).2
      obtain ⟨hl,hl'⟩ := (hu hk).2
      exact ⟨⟨hv,by rw [← hg']; exact hv'⟩,⟨hl,by rw [← hk']; exact hl'⟩⟩
    exact ⟨A,T,fun _ => ⟨rfl,rfl⟩,fun h => (hd' h).elim⟩
  choose Y U hZero hBoth using hChoice
  exact ⟨Y,U,(hZero 0 rfl).1,(hZero 0 rfl).2,hBoth⟩

end QG.Scalar.Fields
