import QG.Scalar.Fields.Flight.Columns.FlightFrameCandidate
import QG.Scalar.Fields.Flight.Columns.FlightFrameChargePrice

/-! One moment order works for the jet, the auxiliary residual,
the discarded tails and both free charges. Only the free equation
is required from the moving frame. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Config" => Component ⊕ AuxiliarySlot
local notation "Index" => Component ⊕ ((Config) × Option Axis)

local notation "Op" => FourierLp →L[ℂ] FourierLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}

open scoped Matrix

variable {ι κ : Type*}

local notation "AuxOp" => Matrix (Index) AuxiliarySlot (Op)
local notation "AuxPlane" => Matrix (Index) AuxiliarySlot ℂ
local notation "FreeOp" => Matrix (Index) Component (Op)
local notation "FreePlane" => Matrix (Index) Component ℂ

local notation "Slots" => Component → FourierLp
local notation "Trial" => AuxiliarySlot → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Block" => Matrix Component Component (Op)
local notation "Mat" => Matrix Component Component ℂ

local notation "AuxMatrix" => Matrix AuxiliarySlot AuxiliarySlot (Op)
local notation "AuxValues" => Matrix AuxiliarySlot AuxiliarySlot ℂ

variable {c : Constants} {z : E → Space3 → Jet} {H : E → Space3 → DensityValues}

local notation "JetOp" => Matrix (Index) (Index) (Op)
local notation "Data" => (Index) → FourierLp

variable {K : Set E}

local notation "Rows" => (Index) ⊕ (Index) ⊕ AuxiliarySlot ⊕ Bool × Component

theorem flight_frame_schur_price {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hH : ∀ t ∈ I, ∀ x, ∃ ψ > (0:ℝ), (H t x).metric = ψ^4 • (1:Mat3))
    (hz : ∀ t ∈ I, ∀ x, ∃ A : DensityRates, z t x = ((H t x).coords,A.entry))
    (hA : ∀ i j, FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (z t) i j)
      (flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0))
    (hN : ∀ i j, FlightFrameSeparable I
      (fun t x k => flightFramePlaneN c (H t x) k i j)
      (fun k => flightFramePlaneN c flatValues k i j))
    {m n : ℕ} (hm : 3*n+7 ≤ 2*(m+1)) {v w : E → ℝ → (Slots) → amplitudeSpace}
    (hv : ∀ i, FlightFramePacket K (fun t l u => U (v t l u) i))
    (he : ∀ s i, FlightFrameTestBound K (n+5) (fun t l u =>
      flightFrameDefect (fun a b => flightFrameReduced c (z t) (H t) m a b l)
        l (U (v t l u)) (U (w t l u)) s i)) :
    ∃ N : ℕ, ∃ C ≥ (1:ℝ), ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l →
      ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ {u : Slots} {L : ℝ}, 0 ≤ L →
        (∀ i, FlightFrameMoment l p N (u i) L) →
        FlightFrameFourierPrice c U V (z t) (v t l u) (w t l u) l (C*L) n := by
  obtain ⟨a,ha,hX,hY,hAux,hEq⟩ := flight_frame_candidate (v := fun t l u => U (v t l u))
    hI hK hKI hH hz hA hN m hv
  let X := fun t l u => flightFrameTrialJet l (U (v t l u)) (a t l u)
  let Y := fun t l u => flightFrameAct (flightFrameJetMatrix c (z t) l) (X t l u)
  let F : (Rows) → E → ℝ → (Slots) → FourierLp :=
    Sum.elim (fun i t l u => X t l u i)
      (Sum.elim (fun i t l u => Y t l u i - flightFrameBandCut l (Y t l u i))
        (Sum.elim (fun i t l u => flightFrameAct (flightFrameAuxColumn l)ᴴ (Y t l u) i)
          (fun j t l u => flightFrameCharge l (Y t l u) (U (w t l u)) j.1 j.2)))
  let r : (Rows) → ℕ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 3*n+7)
    (Sum.elim (fun _ => 2*(m+1)) (fun _ => n+5)))
  have hF (i) : FlightFrameTestBound K (r i) (F i) := by
    rcases i with i | i | i | ⟨s,j⟩
    · exact (hX i).bound
    · exact (hY i).band_tail hI hK hKI _
    · exact hAux i
    exact (he s j).congr fun t _ l _ u => congrFun (hEq t l u (U (w t l u)) s) j
  obtain ⟨N,C,hC,h⟩ := FlightFrameTestBound.collect (Z := F) (r := r) hF
  obtain ⟨D,hD,recover⟩ := flight_frame_charge_price c hU hV
  let B := max 1 (max C ((Fintype.card (Index) : ℝ) * C))
  have hB : 1 ≤ B := le_max_left ..
  have hcB : C ≤ B := (le_max_left ..).trans (le_max_right ..)
  refine ⟨N,D*B,one_le_mul_of_one_le_of_one_le hD hB,?_⟩
  intro t ht l hl p hp hP u L hL hu
  have hl₁ : 1 ≤ l := by linarith
  have hl₀ := zero_lt_one.trans_le hl₁
  have hBL := mul_le_mul_of_nonneg_right hcB hL
  have hTest := h t ht hl p hp hP hL hu
  have bound (i) {j : ℕ} (hj : j ≤ r i) : ‖F i t l u‖ ≤ B * L * (l⁻¹)^j :=
    (hTest i).trans (mul_le_mul hBL
      (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl₁) hj)
      (by positivity) ((mul_nonneg hC hL).trans hBL))
  rw [mul_assoc D]
  refine recover hl ((mul_nonneg hC hL).trans hBL) n (z t) (v t l u) (w t l u)
    (a t l u) (ha t ht l hl u) ?_ ?_ ?_ ?_
  · have hOne (i : Index) : ‖X t l u i‖ ≤ C * L := by
      have hi : ‖X t l u i‖ ≤ C * L * (l⁻¹)^0 := hTest (.inl i)
      simpa only [pow_zero,mul_one] using hi
    refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hOne i).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) hL
  · exact fun i => bound (.inr (.inl i)) le_rfl
  · exact fun i => bound (.inr (.inr (.inl i))) hm
  · exact fun s i => bound (.inr (.inr (.inr (s,i)))) le_rfl

end QG.Scalar.Fields
