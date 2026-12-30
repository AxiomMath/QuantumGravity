import QG.Scalar.Fields.Flight.Corrections.FlightFrameTestBound
import QG.Scalar.Fields.Flight.Columns.FlightFrameBandTail
import QG.Scalar.Fields.Flight.Columns.FlightFrameFlip

/-! Packets after arbitrary expanded operators still test every
polynomially bounded comparison at its original power. This lets
the finite constraint solve act on the actual restored input. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 250000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

open Boson Boson.TensorTests
open scoped InnerProductSpace

variable {E : Type*} {K : Set E}

local notation "Slots" => Component → FourierLp
local notation "Wave" => E → ℝ → (Slots) → FourierLp

variable {X Y : E → ℝ → (Slots) → FourierLp} {m n : ℕ}

def FlightFramePacket (K : Set E) (X : Wave) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃A B : E → ℝ → Op⦄, FlightFrameModerate K A → FlightFrameModerate K B →
    FlightFrameApproximation K n A B → FlightFrameTestBound K n
      (fun t l u => A t l (X t l u) - B t l (X t l u))

namespace FlightFramePacket

theorem slot (i : Component) : FlightFramePacket K (fun _ _ u => u i) := by
  rintro n A B _ _ ⟨N,C,hC,h⟩
  exact ⟨N,C,hC,fun t ht _ hl p hp hP _ _ _ hu => h t ht hl p hp hP (hu i)⟩

theorem congr (h : FlightFramePacket K X)
    (he : ∀ t ∈ K, ∀ l, 2 ≤ l → ∀ u, Y t l u = X t l u) :
    FlightFramePacket K Y := by
  intro n A B hA hB g
  exact (h hA hB g).congr fun t ht l hl u => by rw [he t ht l hl u]

theorem add (h : FlightFramePacket K X) (g : FlightFramePacket K Y) :
    FlightFramePacket K (fun t l u => X t l u + Y t l u) := by
  intro n A B hA hB hAB
  apply ((h hA hB hAB).add (g hA hB hAB)).congr
  intro t _ l _ u
  rw [map_add,map_add,add_sub_add_comm]

theorem neg (h : FlightFramePacket K X) :
    FlightFramePacket K (fun t l u => -X t l u) := by
  intro n A B hA hB hAB
  refine (h hB hA hAB.symm).congr ?_
  intro t _ l _ u
  rw [map_neg,map_neg]
  abel

theorem sum {ι : Type*} [Fintype ι] {Z : ι → Wave}
    (h : ∀ i, FlightFramePacket K (Z i)) :
    FlightFramePacket K (fun t l u => ∑ i, Z i t l u) := by
  intro n A B hA hB hAB
  refine (FlightFrameTestBound.sum fun i => h i hA hB hAB).congr ?_
  intro t _ l _ u
  rw [map_sum,map_sum,Finset.sum_sub_distrib]

theorem flip (h : FlightFramePacket K X) :
    FlightFramePacket K (fun t l u => flightFrameJ (X t l u)) := by
  intro n A B hA hB hAB
  have modFlip {D : E → ℝ → Op} (hD : FlightFrameModerate K D) :
      FlightFrameModerate K (fun t l => flightFrameFlip (D t l)) := by
    obtain ⟨j,C,hC,hD⟩ := hD
    exact ⟨j,C,hC,fun t ht l hl => (flightFrameFlip.norm_map _).trans_le (hD t ht l hl)⟩
  obtain ⟨N,C,hC,g⟩ := h (modFlip hA) (modFlip hB) hAB.flip
  refine ⟨N,C,hC,?_⟩
  intro t ht l hl p hp hP u L hL hu
  simpa only [flight_frame_flip_apply,← map_sub,flight_frame_J.1.2.2.2] using
    g t ht hl p hp hP hL hu

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}

theorem operate (h : FlightFramePacket K X) {d : ℝ} {D : E → ℝ → Op}
    {U : ℕ → E → Space3 → Space3 → ℂ} {a : Space3 → ℂ}
    (g : FlightFrameExpansion I d D U a) (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I) :
    FlightFramePacket K (fun t l u => D t l (X t l u)) := by
  intro n A B hA hB hAB
  have hD := g.moderate K hK hKI
  have he := h (hA.compose hD) (hB.compose hD) (hAB.pre_expansion hA hB g hI hK hKI)
  simpa only [ContinuousLinearMap.comp_apply] using he

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem bound (h : FlightFramePacket K X) : FlightFrameTestBound K 0 X := by
  let D := fun (_ : E) (_ : ℝ) => ContinuousLinearMap.id ℂ FourierLp
  have hD : FlightFrameModerate K D :=
    .of_bound zero_le_one (fun _ _ _ _ => ContinuousLinearMap.norm_id_le)
  have hZ : FlightFrameModerate K 0 := .of_bound le_rfl (by simp)
  have g : FlightFrameApproximation K 0 D 0 :=
    .of_op zero_le_one (fun _ _ _ _ => by
      simp only [D,Pi.zero_apply,sub_zero,pow_zero,mul_one]
      exact ContinuousLinearMap.norm_id_le)
  exact (h hD hZ g).congr fun _ _ _ _ _ => by simp [D]

theorem band_tail (h : FlightFramePacket K X) (hI : IsOpen I)
    (hK : IsCompact K) (hKI : K ⊆ I) (n : ℕ) :
    FlightFrameTestBound K n (fun t l u => X t l u - flightFrameBandCut l (X t l u)) := by
  have hid := flight_frame_identity_expansion hI
  have hc := (flight_frame_cut_gradient hI).1
  have g := hid.band_tail hI hK hKI n
  simp only [ContinuousLinearMap.comp_id] at g
  have htest := h (hid.moderate K hK hKI) (hc.moderate K hK hKI) g
  simpa only [ContinuousLinearMap.id_apply] using htest

end FlightFramePacket

end QG.Scalar.Fields
