import QG.Scalar.Fields.Flight.Screen.FlightFrameFactor
import QG.Scalar.Geometry.Flow.Composition

/-! The finite normalization acts on both frames of the same physical
tangent. The leftmost correction is applied last on the direct side. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations
open QG.Scalar.Geometry.DifferenceProof (mapValid)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

attribute [local instance] flightFrameTopology

private theorem frame_comp {b R S : ℝ} {T U : Tangent} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (ht : StationWaveFrame b R T) (hu : StationWaveFrame b S U) :
    StationWaveFrame b (R*S) (tangentComp T U) := by
  constructor
  · intro f hf
    refine (hu.direct (mapValid T.continuous.1 hf)).trans ?_
    rw [mul_comm R S,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ht.direct hf) hS
  intro j hj hj' v hv w hw
  obtain ⟨hg,he⟩ := hu.inverse j hj hj' hv hw
  obtain ⟨hf,hf'⟩ := ht.inverse j hj hj' (mapValid U.continuous.2 hv) hg
  exact ⟨hf,hf'.trans ((mul_le_mul_of_nonneg_left he hR).trans_eq (mul_assoc ..).symm)⟩

/-- Uniform graph bounds depend only on the number of corrections and
the common bound of the quantizations and their adjoints. -/
theorem flight_frame_product {b M : ℝ} (p : List (Factor))
    (h : ∀ q ∈ p, FlightFrameFactor b M q) :
    ∃ T : Tangent, StationWaveFrame b (Real.exp (p.length*M)) T ∧
      StationWaveFrame b (Real.exp (p.length*M)) (tangentInv T) ∧
      ∀ {f : Amp} (hf : Amplitude f),
        (∃ h : Amplitude (T.direct f),
          amplitudePoint h = p.foldr (fun q u => NormedSpace.exp (flightFramePart q) u)
            (amplitudePoint hf)) ∧
        (∃ h : Amplitude (T.inverse f),
          amplitudePoint h = p.foldl (fun u q => NormedSpace.exp (-flightFramePart q) u)
            (amplitudePoint hf)) := by
  induction p with
  | nil =>
    have hi : StationWaveFrame b (Real.exp ((([] : List (Factor)).length:ℝ)*M)) tangentId := by
      rw [List.length_nil,Nat.cast_zero,zero_mul,Real.exp_zero]
      exact ⟨fun {_} _ => (one_mul _).symm.le,fun _ _ _ {_} _ h => ⟨h,(one_mul _).symm.le⟩⟩
    exact ⟨tangentId,hi,hi,fun hf => ⟨⟨hf,rfl⟩,⟨hf,rfl⟩⟩⟩
  | cons q p ih =>
    obtain ⟨T,ht,ht',hT⟩ := ih (fun r hr => h r (List.mem_cons_of_mem q hr))
    obtain ⟨U,hu,hu',hU⟩ := flight_frame_factor (h q (List.mem_cons_self ..))
    refine ⟨tangentComp T U,?_,?_,?_⟩
    · rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,Real.exp_add]
      exact frame_comp (Real.exp_pos _).le (Real.exp_pos _).le ht hu
    · rw [tangentInv_comp,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
        Real.exp_add,mul_comm (Real.exp _)]
      exact frame_comp (Real.exp_pos _).le (Real.exp_pos _).le hu' ht'
    intro f hf
    obtain ⟨hg,he⟩ := (hT hf).1
    obtain ⟨hg',he'⟩ := (hU hg).1
    obtain ⟨hk,hk'⟩ := (hU hf).2
    obtain ⟨hl,hl'⟩ := (hT hk).2
    refine ⟨⟨hg',?_⟩,⟨hl,?_⟩⟩
    · rw [List.foldr_cons,← he]
      exact he'
    · rw [List.foldl_cons,← hk']
      exact hl'

end QG.Scalar.Fields
