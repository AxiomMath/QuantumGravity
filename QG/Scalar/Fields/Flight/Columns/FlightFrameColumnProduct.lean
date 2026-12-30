import QG.Scalar.Fields.Flight.Columns.FlightFrameColumnExponential
import QG.Scalar.Fields.Flight.Screen.FlightFrameAdjustmentColumn
import QG.Scalar.Fields.Flight.Columns.FlightFrameQuantizedBound

/-! Approximate the ordered physical inverse on the raw data by
finite words. Each Taylor tail starts at the next unexpanded
power, acting on the preceding polynomial, before taking norms. -/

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

open private frameExponential_norm from QG.Scalar.Fields.Flight.Screen.FlightFrameExponential

local notation "Input" => (Slots) → amplitudeSpace

theorem flight_frame_column_product {U : Out} {V : In} {J : Mate}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u) (hJ : FlightFrameReflection J)
    {I K : Set (Time)} (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    {ι : Type*} (L : List ι) {m : ι → ℕ}
    {F : ι → Time → Space3 → Space3 → Mat} {g : ι → E → ℝ → Factor}
    (hL : ∀ i ∈ L, 1 ≤ m i ∧ FlightFrameQuantizedMatrix I K (m i) (F i) (g i)) (r : ℕ) :
    ∃ P : Time → Input, (∀ i, FlightFrameColumn I K J 0 (fun t v => U (P t v) i)) ∧
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l →
    ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ {u : Slots} {B : ℝ}, 0 ≤ B →
      (∀ j, FlightFrameMoment l p N (u j) B) →
      ‖L.foldl (fun v i => NormedSpace.exp (-flightFramePart (g i t.1 t.2)) v) (V u) -
        P t u‖ ≤ C*B*(l⁻¹)^(2*r) := by
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ u => V u,FlightFrameColumn.screen hU hV,0,0,le_rfl,?_⟩
    intros
    simp only [List.foldl_nil,sub_self,norm_zero,zero_mul,le_refl]
  | append_singleton L i ih =>
    obtain ⟨A,hA,N,C,hC,hErr⟩ := ih (fun j hj => hL j (List.mem_append_left _ hj))
    obtain ⟨hm,hg⟩ := hL i (by simp)
    let T (t : Time) := -flightFramePart (g i t.1 t.2)
    obtain ⟨W,_,hW⟩ := hg.bound hK hKI
    have hT (t : Time) (ht : t ∈ K) : ‖T t‖ ≤ W := by
      simpa only [T,ContinuousLinearMap.opNorm_neg] using hW t ht
    obtain ⟨P,hP,M,D,hD,hTail⟩ := flight_frame_column_exponential hVU hJ hI hK hKI
      (T := T) hT (fun {_} {_} h => flight_frame_adjustment_column hJ hU hI hK hKI hm hg h)
      (A := A) hA r
    refine ⟨P,hP,max N M,Real.exp W*C+D,add_nonneg (mul_nonneg (Real.exp_nonneg _) hC) hD,?_⟩
    intro t ht l hl p hp hp' u B hB hu
    let X := NormedSpace.exp (T t)
    let v := L.foldl (fun w j => NormedSpace.exp (-flightFramePart (g j t.1 t.2)) w) (V u)
    have hX : ‖X‖ ≤ Real.exp W :=
      (frameExponential_norm (A := amplitudeSpace →L[ℝ] amplitudeSpace)
        ContinuousLinearMap.norm_id_le (T t)).trans (Real.exp_le_exp.mpr (hT t ht))
    have hOld : ‖v - A t u‖ ≤ C*B*(l⁻¹)^(2*r) :=
      hErr t ht hl p hp hp' hB (fun j => (hu j).lower (le_max_left ..))
    have hNew := hTail t ht hl p hp hp' (u := u) hB (fun j => (hu j).lower (le_max_right ..))
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    change ‖X v - P t u‖ ≤ _
    calc
      _ ≤ ‖X v - X (A t u)‖ + ‖X (A t u) - P t u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ Real.exp W * (C*B*(l⁻¹)^(2*r)) + D*B*(l⁻¹)^(2*r) := by
        rw [← X.map_sub]
        exact add_le_add ((X.le_opNorm _).trans
          (mul_le_mul hX hOld (norm_nonneg _) (Real.exp_nonneg _))) hNew
      _ = _ := by simp only [add_mul,mul_assoc]

end QG.Scalar.Fields
