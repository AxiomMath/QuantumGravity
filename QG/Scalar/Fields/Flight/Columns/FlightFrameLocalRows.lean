import QG.Scalar.Fields.Flight.Columns.FlightFrameColumnProduct
import QG.Scalar.Fields.Flight.Columns.FlightFrameColumnFit
import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentSeries
import QG.Scalar.Fields.Flight.Columns.FlightFrameRowRead
import QG.Scalar.Fields.Flight.Columns.FlightFrameMateOperator
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingLocalRows

/-! The two ordinary rows of the actual ordered inverse. We subtract
the uncorrected column before fitting the left symbols, so the
identity contribution to the tensor reading stays exact. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

open Boson Boson.TensorTests

local notation "Slots" => Component → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Mate" => FourierLp →L[ℝ] FourierLp
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Time" => E × ℝ
local notation "Mat" => Matrix Component Component ℂ

attribute [local instance] flightFrameTopology

open QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open scoped SchwartzMap

theorem flight_frame_local_rows {I K : Set (Time)} (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    {ι : Type*} (L : List ι) {m : ι → ℕ}
    {F : ι → Time → Space3 → Space3 → Mat} {g : ι → E → ℝ → Factor}
    (hL : ∀ i ∈ L, 1 ≤ m i ∧ FlightFrameQuantizedMatrix I K (m i) (F i) (g i))
    (n : ℕ) (S : ℕ × ℕ → ℝ) (hS : ∀ i, 0 ≤ S i) :
    ∃ T : ℕ → ℝ, (∀ r, 0 ≤ T r) ∧ ∃ M ≥ (1:ℝ), ∀ θ t, (θ,t) ∈ K →
    ∀ {l : ℝ}, 2 ≤ l → ∀ y p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
      PilotGrazingLocalRows n S l 1 M 0 0 T y p (L.map fun i => g i θ t) := by
  obtain ⟨U,V,hU,hV,hVU⟩ := flight_frame_slots
  obtain ⟨J,hJ,hPos,_,hSq,hNorm⟩ := flight_frame_mate_operator
  have hRef : FlightFrameReflection J := ⟨hJ,hPos,hSq,hNorm⟩
  obtain ⟨P,hP,N,C,_,hErr⟩ :=
    flight_frame_column_product hU hV hVU hRef hI hK hKI L hL 5
  let A (t : Time) (v : Slots) := P t v - V v
  have hA (i : Component) : FlightFrameColumn I K J 0 (fun t v => U (A t v) i) := by
    have hStart : FlightFrameColumn I K J 0 (fun _ v => U (V v) i) :=
      FlightFrameColumn.screen hU hV i
    refine ((hP i).add (hStart.scale (c := -1) (by norm_num))).congr fun t _ v => ?_
    simp only [A,sub_eq_add_neg,map_add,map_neg,Pi.add_apply,Pi.neg_apply,neg_smul,one_smul]
  obtain ⟨H,hH,N',C',_,hFit⟩ := flight_frame_column_fit hVU hRef hI hK hKI (A := A) hA 10
  obtain ⟨T,hT,hRead⟩ := flight_frame_row_read hI hK hKI hH n S hS
  obtain ⟨B,hB,hMoment⟩ := flight_frame_moment_series S n (max N N')
  refine ⟨T,hT,max 1 (C*B+C'*B),le_max_left ..,?_⟩
  intro θ t ht l hl y p hp hp' Z q d f _ hd _ hf a _ ha
  let z := (θ,t)
  let u : Slots := fun j => (faceFlatComplexFourier (f j)).toLp 2 volume
  have he : a = V u := by
    apply Subtype.ext
    apply frameRep_ext
    have hRaw (j : Component) : ⇑(u j) =ᵐ[volume] ⇑(faceFlatComplexFourier (f j)) :=
      (faceFlatComplexFourier (f j)).coeFn_toLp 2 volume
    filter_upwards [ha,hV u,ae_all_iff.mpr hRaw] with k hk hk' heq
    rw [hk,hk']
    exact congrArg (radialMeshFibreProjection k) (funext fun j => (heq j).symm)
  have hu (j : Component) : FlightFrameMoment l p (max N N') (u j) B :=
    hMoment ((by norm_num : (1:ℝ) ≤ 2).trans hl) y p (fun i => d i j) (f j)
      (fun i hi => (hd i hi j).2) (hf j)
  have h₀ := zero_le_one.trans hB
  have h₁ := hErr z ht hl p hp hp' (u := u) h₀ (fun j => (hu j).lower (le_max_left ..))
  have h₂ := hFit z ht hl p hp hp' (u := u) h₀ (fun j => (hu j).lower (le_max_right ..))
  obtain ⟨R,D,hR,hD,hRep⟩ := hRead z ht hl y p d f (fun i hi b => (hd i hi b).2) hf
  let v : Bool → Slots := fun s i => ∑ j, H s i j z l (u j)
  let w := V (fun i => v false i + J (v true i))
  refine ⟨R,D,a+w,hR,hD,?_,?_⟩
  · rw [he,List.foldl_map]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (P z u) _).trans ?_
    have h₂' : ‖P z u - (V u + w)‖ ≤ C'*B*(l⁻¹)^10 := by
      rw [← sub_sub]
      exact h₂
    refine (add_le_add h₁ h₂').trans ?_
    rw [show 2*5 = (10:ℕ) by decide,← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) ((show Even (8+2:ℕ) by decide).pow_nonneg _)
  intro W
  have hPhysical := flight_frame_slot_mate hV hJ (v := v)
    (g := fun s k i => faceFlatComplexFourier (D s i) k) hRep a
  filter_upwards [hPhysical] with k hk
  exact fun i j => congrArg (fun b : Fibre => b (tt i j)) hk

end QG.Scalar.Fields
