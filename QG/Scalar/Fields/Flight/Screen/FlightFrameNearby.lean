import QG.Scalar.Fields.Flight.Screen.FlightFrameBoundedRate
import QG.Scalar.Fields.Flight.Screen.FlightFrameMotion

/-! Physical frames on the whole closed parameter neighborhood.
At a nearby parameter no equatorial normalization of the seed
is needed to form the inverse or its derivative. -/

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

open private frame_enlarge from QG.Scalar.Fields.Flight.Screen.FlightFramePhysical
open private frame_comp from QG.Scalar.Fields.Flight.Screen.FlightFrameProduct

theorem flight_frame_nearby {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} (B : SeedBox e hχ b τ center)
    (hτ : 0 < τ) (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    {K : Set Param} (hK : IsCompact K) (hIn : K ⊆ B.V ∩ {θ : Param | 0 < θ.1})
    (L : ℕ) {V : ℝ} (hV : 1 ≤ V) :
    ∃ D ≥ (0:ℝ), ∃ R ≥ (1:ℝ), ∃ M ≥ (1:ℝ),
    ∀ β ∈ K, ∃ Y : ℝ → FrameOp, (∀ s, |s| < τ/2 → FlightFrameLogAt B β s D (Y s)) ∧
    ∀ t, |t| < τ/2 → ∀ q : List (ℝ → Factor), q.length ≤ L →
    (∀ g ∈ q, FlightFrameShift b V (g t) ∧
      DifferentiableAt ℝ (fun s => (g s).1) t ∧ DifferentiableAt ℝ (fun s => (g s).2) t ∧
      ‖deriv (fun s => (g s).1) t‖ ≤ V ∧ ‖deriv (fun s => (g s).2) t‖ ≤ V) →
    let a := fun s => q.map (fun g => g s)
    let P := fun s => flightFrameInverse (Y s) (a s)
    DifferentiableAt ℝ P t ∧ ‖P t‖ ≤ M ∧ ‖deriv P t‖ ≤ M ∧
      ∃ T : Tangent, FlightFrameAt b R (Y t) (a t) T := by
  have hd := half_lt_self hτ
  obtain ⟨_,_,D,hD,slab⟩ := flight_frame_slab B E hLift hRadius (hK.prod isCompact_Icc)
    (prod_mono hIn (Icc_subset_Ioo (neg_lt_neg hd) hd))
  obtain ⟨M,hM,rate⟩ := flight_frame_bounded_rate B E hLift hRadius hK hIn hd hD L hV
  let A := ‖radialAngularFactor‖*D
  let R := Real.exp A * Real.exp (L*V)
  have hA : 0 ≤ A := mul_nonneg (norm_nonneg _) hD
  have hV₀ := zero_le_one.trans hV
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le (Real.one_le_exp hA)
    (Real.one_le_exp (by positivity))
  refine ⟨D,hD,R,hR,M,hM,?_⟩
  intro β hβ
  have log (s : ℝ) : ∃ Y : FrameOp, |s| < τ/2 → FlightFrameLogAt B β s D Y := by
    by_cases hs : |s| < τ/2
    · obtain ⟨Y,hY⟩ := (slab (β,s) ⟨hβ,abs_le.mp hs.le⟩).2.2
      exact ⟨Y,fun _ => hY⟩
    exact ⟨0,fun h => (hs h).elim⟩
  choose Y hY using log
  refine ⟨Y,hY,?_⟩
  intro t ht q hq hShift a P
  obtain ⟨hP,hP',hdP⟩ := rate hβ hY ht q hq hShift
  refine ⟨hP,hP',hdP,?_⟩
  obtain ⟨hFactor,hPart⟩ := (hY t ht).factor hD
  obtain ⟨U,hU,hU',hu⟩ := flight_frame_factor hFactor
  rw [hPart] at hu
  have hList (d) (h : d ∈ a t) : FlightFrameFactor b V d := by
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
    exact (hShift g hg).1.1
  obtain ⟨W,hW,hW',hw⟩ := flight_frame_product (a t) hList
  have hLen : (a t).length ≤ L := by simpa only [a,List.length_map] using hq
  have hc : Real.exp A * Real.exp ((a t).length*V) ≤ R :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hLen) hV₀)) (Real.exp_pos A).le
  refine ⟨tangentComp U W,frame_enlarge (frame_comp (Real.exp_pos _).le (Real.exp_pos _).le hU hW) hc,?_,?_⟩
  · rw [tangentInv_comp]
    exact frame_enlarge (frame_comp (Real.exp_pos _).le (Real.exp_pos _).le hW' hU')
      ((mul_comm ..).le.trans hc)
  intro f hf
  obtain ⟨hg,hg'⟩ := (hu hf).1
  obtain ⟨hv,hv'⟩ := (hw hg).1
  obtain ⟨hk,hk'⟩ := (hw hf).2
  obtain ⟨hl,hl'⟩ := (hu hk).2
  exact ⟨⟨hv,by rw [← hg']; exact hv'⟩,⟨hl,by rw [← hk']; exact hl'⟩⟩

end QG.Scalar.Fields
