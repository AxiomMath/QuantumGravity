import QG.Scalar.Fields.Flight.Time.FlightFrameTimeAct
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeWindowFit
import QG.Scalar.Fields.Flight.Columns.FlightFrameScreenDual

/-! Apply a matrix of expansions to moving polynomial Gaussian sums.
This includes the exact physical projection after reassembly. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate Matrix

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet Matrix QG.Geometry.Hamiltonian

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Config" => Component ⊕ AuxiliarySlot
local notation "Index" => Component ⊕ ((Config) × Option Axis)
local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Slots" => Component → FourierLp
local notation "Trial" => AuxiliarySlot → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Data" => (Index) → FourierLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {c : Constants} {z : E → Space3 → Jet} {H : E → Space3 → DensityValues}

variable {X : E → ℝ → Space3 → Space3 → FourierLp}

theorem FlightFrameTimeFit.expand (h : FlightFrameTimeFit K X)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    {A : E → ℝ → Op} {d : ℝ} {U : ℕ → E → Space3 → Space3 → ℂ} {a : Space3 → ℂ}
    (hA : FlightFrameExpansion I d A U a) :
    FlightFrameTimeFit K (fun t l y p => A t l (X t l y p)) := by
  refine h.operate hK (fun t l => A t l) (fun _ _ _ _ u v => map_add _ u v)
    (fun t _ l _ r u => (A t l).map_smul_of_tower r u) ?_ ?_
  · obtain ⟨n,C,hC,price⟩ := hA.moderate K hK hKI
    refine ⟨n,C,hC,?_⟩
    intro t ht l hl u v
    rw [← map_sub]
    exact ((A t l).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (price t ht l hl) (norm_nonneg _))
  intro z P
  refine ((hA.time_fit hI hK hKI P).width (fun _ => z) (D := ‖z‖)
    (fun _ _ => le_rfl)).congr ?_
  intro t _ l _ y p
  rw [map_smul]

theorem flight_frame_time_matrix_fit {ι κ : Type*} [Fintype κ]
    {P : E → ℝ → Matrix ι κ (Op)}
    {v : E → ℝ → Space3 → Space3 → κ → FourierLp}
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hP : ∀ i j, ∃ d F a, FlightFramePrincipal I d (fun t l => P t l i j) F a)
    (hv : ∀ j, FlightFrameTimeFit K (fun t l y p => v t l y p j)) (i : ι) :
    FlightFrameTimeFit K (fun t l y p => flightFrameAct (P t l) (v t l y p) i) := by
  unfold flightFrameAct
  apply FlightFrameTimeFit.sum
  intro j _
  obtain ⟨_,_,_,_,h,_⟩ := hP i j
  exact (hv j).expand hI hK hKI h

theorem flight_frame_time_screen_fit {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    {Y : E → ℝ → Space3 → Space3 → Slots}
    (hY : ∀ i, FlightFrameTimeFit K (fun t l y p => Y t l y p i)) (i : Component) :
    FlightFrameTimeFit K (fun t l y p => U (V (Y t l y p)) i) := by
  have h := flight_frame_time_matrix_fit (P := fun _ _ => flightFrameScreenOp)
    (v := Y) hI hK hKI (fun i j => ⟨_,_,_,flight_frame_screen_matrix hI i j⟩) hY i
  exact h.congr fun _ _ _ _ _ _ => congrFun (flight_frame_screen_op hU hV _).symm i

end QG.Scalar.Fields
