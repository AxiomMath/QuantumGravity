import QG.Scalar.Fields.Flight.Corrections.FlightFrameAntiSymbol
import QG.Scalar.Fields.Flight.Corrections.FlightFrameQuantizedMatrix

/-! Quantize the successive homogeneous adjustments of `sp:III:frame-geoslices` in their
order of application to the inverse. The graph and slope prices are uniform on the entire
compact strip before choosing any ray. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 12000000


open scoped ContDiff

set_option backward.isDefEq.respectTransparency false

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

local instance antiFamilyOpSpace : NormedSpace ℝ (FrameOp) := inferInstance
local instance antiFamilyPairSpace : NormedSpace ℝ (Factor) := inferInstance
local instance antiFamilyOpModule : Module ℝ (FrameOp) := inferInstance
local instance antiFamilyPairModule : Module ℝ (Factor) := inferInstance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


open Metric QG.Scalar.Binding.PressureFillingGateCovariance

local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3
local notation "Mat" => Matrix Component Component ℂ
local notation "Time" => E × ℝ

theorem flight_frame_anti_family {I : Set (Time)} (hI : IsOpen I)
    {K : Set (Time)} (hK : IsCompact K) (hKI : K ⊆ I)
    {b : ℝ} (hb : 0 ≤ b) {r : Time → Function3} (hr : FlightFrameAtInfinity I r 1)
    {m : ℕ} {C : Fin m → Time → Space3 → Space3 → Mat}
    (hC : ∀ n i j, FlightFrameSeparable I (fun z x k => C n z x k i j) 0) :
    ∃ W ≥ (1:ℝ), ∃ g : Fin m → E → ℝ → Factor,
      (∀ n, FlightFrameQuantizedMatrix I K (n.val+1)
        (fun z x k => flightFrameAntiSymbol (r z x) (C n z x k)) (g n)) ∧
      ∀ θ : E,
      let a := (List.finRange m).reverse.map (fun n => g n θ)
      a.length = m ∧
      (∀ t, (θ,t) ∈ K → ∀ q ∈ a, FlightFrameShift b W (q t) ∧
        DifferentiableAt ℝ (fun s => (q s).1) t ∧ DifferentiableAt ℝ (fun s => (q s).2) t ∧
        ‖deriv (fun s => (q s).1) t‖ ≤ W ∧ ‖deriv (fun s => (q s).2) t‖ ≤ W) ∧
      ((θ,0) ∈ I → (∀ (U : Rot) x, r (θ,0) (U x) = r (θ,0) x) →
        (∀ n (U : Rot) x, ∀ k ∈ sphere (0:Space3) 1, ∀ w : Fibre,
          (C n (θ,0) (U x) (U k)).mulVec ((componentRotation U).mulVec w) =
            (componentRotation U).mulVec ((C n (θ,0) x k).mulVec w)) →
        ∀ q ∈ a.map (fun f => f 0), ∀ (U : Rot) (u v : amplitudeSpace),
          frameRep v.val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (frameRep u.val) →
          frameRep (q.1 v).val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (frameRep (q.1 u).val)) := by
  choose W hW g hBound hRot hQ using fun n : Fin m =>
    flight_frame_quantized_matrix hI hK hKI hb (Nat.succ_pos n.val)
      (F := fun z x k => flightFrameAntiSymbol (r z x) (C n z x k))
      (flight_frame_anti_separable (C := C n) hr (hC n))
  refine ⟨max 1 (∑ n, W n),le_max_left ..,g,hQ,?_⟩
  intro θ a
  refine ⟨by simp [a],?_,?_⟩
  · intro t ht q hq
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp hq
    have hle : W n ≤ max 1 (∑ j, W j) :=
      (Finset.single_le_sum (fun j _ => zero_le_one.trans (hW j)) (Finset.mem_univ n)).trans
        (le_max_right ..)
    obtain ⟨h,hu,hv,hdu,hdv⟩ := hBound n θ t ht
    exact ⟨h.mono hle,hu,hv,hdu.trans hle,hdv.trans hle⟩
  intro ht hR hU q hq U
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hq
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp hf
  exact hRot n θ 0 ht U (flight_frame_anti_rotation (C := C n (θ,0)) U (hR U) (hU n U))

end QG.Scalar.Fields
