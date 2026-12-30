import QG.Scalar.Fields.Flight.Columns.FlightFrameProjectedTest
import QG.Scalar.Fields.Flight.Screen.FlightFrameVelocityScreen

/-! Test both free equations against the actual rotated variations.
The same screen acts on the two principal rows, with scalar included. -/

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

local notation "Slots" => Component → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace

open private tangent_vectorField_smooth from QG.Scalar.Geometry.Flow.TangentLaws

theorem flight_frame_free_fourier {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k)) :
    ∃ C ≥ (1:ℝ), ∀ {l L : ℝ}, 2 ≤ l → 0 ≤ L →
    ∀ {q p : Slots} {R : Component → Axis → FourierLp},
    (∀ i, ‖U (V (fun j => flightFrameForce l (q j) (R j))) i‖ ≤ L ∧ ‖U (V p) i‖ ≤ L ∧
      ∀ j, ‖R i j - flightFrameBandCut l (R i j)‖ ≤ L) →
    ∀ {w : Amp}, SmoothEnergy w → let z := vectorField w
    ∀ {H : Function3},
    (∀ᵐ x ∂volume, H x = ∑ i, (flightFrameSpatialRead (q i) x * position z i x +
      (flightFrameSpatialRead (p i) x * velocity z i x +
        ∑ j, flightFrameSpatialRead (R i j) x * partialD (position z i) j x))) →
    |∫ x, H x| ≤ C * L * (xNorm 2 z + xNorm 3 w) := by
  obtain ⟨D,hD,velocityTest⟩ := flight_frame_velocity_screen
  let N := (Fintype.card Component : ℝ)
  refine ⟨max 1 (5*N*D),le_max_left ..,?_⟩
  intro l L hl hL q p R price w hw z H hH
  obtain ⟨u,g,hu,hg⟩ := velocityTest hw
  obtain ⟨v,_,hv,he⟩ := velocityTest (tangent_vectorField_smooth hw)
  let X := xNorm 2 z + xNorm 3 w
  let B := D*X
  have hX : 0 ≤ X := add_nonneg (xNorm_nonneg ..) (xNorm_nonneg ..)
  have hD₀ := zero_le_one.trans hD
  have hB : 0 ≤ B := mul_nonneg hD₀ hX
  have hb : D * xNorm 2 w ≤ B := mul_le_mul_of_nonneg_left
    ((lower_X (by decide : 2 ≤ 3) (hw 3)).2.trans (le_add_of_nonneg_left (xNorm_nonneg ..))) hD₀
  have hc : D * xNorm 2 z ≤ B :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (xNorm_nonneg ..)) hD₀
  let F (i) := flightFrameForce l (q i) (R i)
  have hForce : ‖∑ i, ⟪angularFourierL2 (u i),F i⟫_ℂ‖ ≤ N * (B*L) :=
    flight_frame_projected_price hU hV hu hB (fun i => (hg i).2.1.trans hb) (fun i => (price i).1)
  have hMomentum : ‖∑ i, ⟪angularFourierL2 (v i),p i⟫_ℂ‖ ≤ N * (B*L) :=
    flight_frame_projected_price hU hV hv hB (fun i => (he i).2.1.trans hc)
      (fun i => (price i).2.1)
  let tail (i) := ∑ j, ⟪angularFourierL2 (g i j),R i j - flightFrameBandCut l (R i j)⟫_ℂ
  have hTail : ‖∑ i, tail i‖ ≤ N * (3*B*L) := by
    calc
      _ ≤ ∑ _i : Component, 3*B*L := norm_sum_le_of_le _ fun i _ =>
        flight_frame_tail_price hB (fun j => ((hg i).2.2 j).2.1.trans hb) (price i).2.2
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  let J := Component ⊕ (Component × Axis)
  let I := Component ⊕ J
  let T : I → PhysicalL2 := Sum.elim u (Sum.elim v (fun ij => g ij.1 ij.2))
  let A : I → FourierLp := Sum.elim q (Sum.elim p (fun ij => R ij.1 ij.2))
  have hTest : ∀ᵐ x ∂volume, H x = ∑ i, flightFrameSpatialRead (A i) x * T i x := by
    filter_upwards [hH,ae_all_iff.mpr (fun i => (hg i).1),ae_all_iff.mpr (fun i => (he i).1),
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => ((hg i).2.2 j).1))] with x h h₁ h₂ h₃
    rw [h]
    simp only [I,J,T,A,Fintype.sum_sum_type,Fintype.sum_prod_type,Sum.elim_inl,Sum.elim_inr,
      Finset.sum_add_distrib,h₁,h₂,h₃,z,position_vectorField]
  have hSplit :
      (∑ i, ⟪angularFourierL2 (T i),A i⟫_ℂ) =
        (∑ i, ⟪angularFourierL2 (u i),F i⟫_ℂ) + (∑ i, ⟪angularFourierL2 (v i),p i⟫_ℂ) +
          ∑ i, tail i := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type (fun m : J =>
      ⟪angularFourierL2 (T (.inr m)),A (.inr m)⟫_ℂ),
      Fintype.sum_prod_type (fun m : Component × Axis =>
        ⟪angularFourierL2 (T (.inr (.inr m))),A (.inr (.inr m))⟫_ℂ)]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := flight_frame_force_pair hl (u := angularFourierL2 (u i))
      (g := fun j => angularFourierL2 (g i j)) (fun j => ((hg i).2.2 j).2.2) (q i) (R i)
    simp only [T,A,Sum.elim_inl,Sum.elim_inr,tail,F]
    linear_combination h
  rw [flight_frame_spatial_sum T A hTest,hSplit]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  calc
    _ ≤ (N*(B*L)+N*(B*L)) + N*(3*B*L) :=
      add_le_add ((norm_add_le _ _).trans (add_le_add hForce hMomentum)) hTail
    _ = 5*N*D*L*X := by unfold B; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hL) hX

end QG.Scalar.Fields
