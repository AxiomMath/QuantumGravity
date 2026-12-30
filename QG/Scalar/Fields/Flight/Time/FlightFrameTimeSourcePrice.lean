import QG.Scalar.Fields.Flight.Time.FlightFrameTimeForced
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeJetPrice

/-! A real source on any one derivative slot. The same moment
order controls its size and all tails of the forced system. -/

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

def flightFrameTimeForce (i : Config) (a : Axis) (g : FourierLp) : Data :=
  flightFrameTimeSource i a (g + flightFrameJ g)

local notation "Rows" => (Index) ⊕ (Index) ⊕ AuxiliarySlot ⊕ Unit

theorem flight_frame_time_source_price (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hH : ∀ t ∈ I, ∀ x, ∃ ψ > (0:ℝ), (H t x).metric = ψ^4 • (1:Mat3))
    (hz : ∀ t ∈ I, ∀ x, ∃ A : DensityRates, z t x = ((H t x).coords,A.entry))
    (hA : ∀ i j, FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (z t) i j)
      (flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0))
    (hN : ∀ i j, FlightFrameSeparable I
      (fun t x k => flightFramePlaneN c (H t x) k i j)
      (fun k => flightFramePlaneN c flatValues k i j))
    {m n : ℕ} (hm : 3*n+7 ≤ 2*(m+1)) (i : Config) (a : Axis)
    {g : E → ℝ → (Slots) → FourierLp} (hg : FlightFramePacket K g) :
    ∃ N : ℕ, ∃ C ≥ (1:ℝ), ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l →
    ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ {u : Slots} {L : ℝ}, 0 ≤ L →
    (∀ j, FlightFrameMoment l p N (u j) L) →
    let R := flightFrameTimeForce i a (g t l u)
    let v := flightFrameTimeTrial c (z t) (H t) m l R
    let X := flightFrameAct (flightFrameAuxColumn l) v
    let Y := flightFrameTimeResidual c (z t) (H t) m l R
    ‖g t l u‖ ≤ C*L ∧
      (∀ j, flightFrameBandCut l (v j) = v j) ∧
      (∑ j, ‖X j‖) ≤ C*L ∧ (∀ j, flightFrameJ (Y j) = Y j) ∧
      (∀ j, ‖Y j - flightFrameBandCut l (Y j)‖ ≤ C*L * (l⁻¹)^(3*n+7)) ∧
      (∀ j, ‖flightFrameAct (flightFrameAuxColumn l)ᴴ Y j‖ ≤ C*L * (l⁻¹)^(3*n+7)) := by
  let R := fun t l u => flightFrameTimeForce i a (g t l u)
  have hR (j : Index) : FlightFramePacket K (fun t l u => R t l u j) := by
    by_cases hj : j = .inr (i,some a)
    · refine (hg.add hg.flip).congr ?_
      intro t _ l _ u
      simp only [R,flightFrameTimeForce,flightFrameTimeSource,hj,Pi.single_eq_same]
    refine (hg.add hg.neg).congr ?_
    intro t _ l _ u
    simp only [R,flightFrameTimeForce,flightFrameTimeSource,Pi.single_eq_of_ne hj,add_neg_cancel]
  have hr (t l u j) : flightFrameJ (R t l u j) = R t l u j := by
    by_cases hj : j = .inr (i,some a)
    · simp only [R,flightFrameTimeForce,flightFrameTimeSource,hj,Pi.single_eq_same,
        map_add,flight_frame_J.1.2.2.1,add_comm]
    simp only [R,flightFrameTimeForce,flightFrameTimeSource,Pi.single_eq_of_ne hj,map_zero]
  obtain ⟨hv,hX,hY,hAux,hReal⟩ := flight_frame_time_forced hI hK hKI hH hz hA hN m hR hr
  let v := fun t l u => flightFrameTimeTrial c (z t) (H t) m l (R t l u)
  let X := fun t l u => flightFrameAct (flightFrameAuxColumn l) (v t l u)
  let Y := fun t l u => flightFrameTimeResidual c (z t) (H t) m l (R t l u)
  let F : (Rows) → E → ℝ → (Slots) → FourierLp :=
    Sum.elim (fun j t l u => X t l u j)
      (Sum.elim (fun j t l u => Y t l u j - flightFrameBandCut l (Y t l u j))
        (Sum.elim (fun j t l u => flightFrameAct (flightFrameAuxColumn l)ᴴ (Y t l u) j)
          (fun _ => g)))
  let r : (Rows) → ℕ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 3*n+7)
    (Sum.elim (fun _ => 2*(m+1)) (fun _ => 0)))
  have hF (j) : FlightFrameTestBound K (r j) (F j) := by
    rcases j with j | j | j | j
    · exact (hX j).bound
    · exact (hY j).band_tail hI hK hKI _
    · exact hAux j
    exact hg.bound
  obtain ⟨N,C,hC,h⟩ := FlightFrameTestBound.collect (Z := F) (r := r) hF
  let B := max 1 (max C ((Fintype.card (Index) : ℝ) * C))
  have hcB : C ≤ B := (le_max_left ..).trans (le_max_right ..)
  refine ⟨N,B,le_max_left ..,?_⟩
  intro t ht l hl p hp hP u L hL hu
  have hl₁ : 1 ≤ l := by linarith
  have hl₀ := zero_lt_one.trans_le hl₁
  have hBL := mul_le_mul_of_nonneg_right hcB hL
  have hTest := h t ht hl p hp hP hL hu
  have bound (j) {k : ℕ} (hj : k ≤ r j) : ‖F j t l u‖ ≤ B * L * (l⁻¹)^k :=
    (hTest j).trans (mul_le_mul hBL
      (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl₁) hj)
      (by positivity) ((mul_nonneg hC hL).trans hBL))
  refine ⟨?_,hv t ht l hl u,?_,hReal t ht l hl u,?_,?_⟩
  · have hg₀ : ‖g t l u‖ ≤ B * L * (l⁻¹)^0 :=
      bound (.inr (.inr (.inr ()))) le_rfl
    simpa only [pow_zero,mul_one] using hg₀
  · have hOne (j : Index) : ‖X t l u j‖ ≤ C * L := by
      have hj : ‖X t l u j‖ ≤ C * L * (l⁻¹)^0 := hTest (.inl j)
      simpa only [pow_zero,mul_one] using hj
    refine (Finset.sum_le_sum (s := Finset.univ) fun j _ => hOne j).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) hL
  · exact fun j => bound (.inr (.inl j)) le_rfl
  exact fun j => bound (.inr (.inr (.inl j))) hm

end QG.Scalar.Fields
