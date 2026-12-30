import QG.Scalar.Fields.Flight.Columns.FlightFrameForcePair
import QG.Scalar.Fields.Flight.Columns.FlightFrameAuxSpectrum
import QG.Scalar.Fields.Flight.Columns.FlightFrameInfraPrice
import QG.Scalar.Fields.Flight.Columns.FlightFrameInfraPair

/-! A dual Dirichlet bound from the L² error and the value load at
the origin. The tiny ball can depend on the requested order. -/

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

private theorem entry_price :
    ∃ C ≥ (1:ℝ), ∀ {l L δ A B : ℝ}, 2 ≤ l → 0 ≤ L → 0 < δ → δ ≤ 1 → 0 ≤ A → A * δ ≤ L →
    ∀ {v : FourierLp} {R : Axis → FourierLp},
    (∀ᵐ k ∂volume, ‖k‖ < 1 → ‖v k‖ ≤ A) → ‖flightFrameForce l v R‖ ≤ δ^2 * L →
    (∀ j, ‖R j - flightFrameBandCut l (R j)‖ ≤ L) →
    ∀ {u : PhysicalL2} {g : Axis → PhysicalL2}, 0 ≤ B → (∀ j, ‖g j‖ ≤ B) →
    (∀ j, ⇑(angularFourierL2 (g j)) =ᵐ[volume] derivWeight j (angularFourierL2 u)) →
    ‖⟪angularFourierL2 u,v⟫_ℂ + ∑ j, ⟪angularFourierL2 (g j),R j⟫_ℂ‖ ≤ C * L * B := by
  obtain ⟨C,hC,price⟩ := flight_frame_infra_price
  refine ⟨3*(C+1)+3,by linarith,?_⟩
  intro l L δ A B hl hL hδ hδ₁ hA hsmall v R hLow hForce hTail u g hB hg hd
  have hLow' : ∀ᵐ k ∂volume, ‖k‖ < δ^2 → ‖flightFrameForce l v R k‖ ≤ A := by
    filter_upwards [flight_frame_force_infra hl v R,hLow] with k he hk
    intro h
    have hh := h.trans_le (pow_le_one₀ hδ.le hδ₁)
    rw [he hh]
    exact hk hh
  obtain ⟨w,hw,hw'⟩ := price hδ hA _ hLow'
  have hPrice : ‖w‖ ≤ (C+1)*L := by
    refine hw'.trans ?_
    rw [mul_assoc,add_mul,one_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left hsmall (zero_le_one.trans hC)) ?_
    rwa [inv_mul_le_iff₀ (sq_pos_of_pos hδ)]
  have hTest : (∑ j, ‖angularFourierL2 (g j)‖) ≤ 3*B := by
    calc
      _ ≤ ∑ _j : Axis, B := Finset.sum_le_sum fun j _ => by rw [flight_frame_angular_norm]; exact hg j
      _ = _ := by simp [Axis]
  rw [flight_frame_force_pair hl hd]
  refine (norm_add_le _ _).trans ?_
  have hMain := flight_frame_infra_pair _ _ _ _ hd hw
  calc
    _ ≤ 3*B*((C+1)*L) + 3*B*L :=
      add_le_add (hMain.trans (mul_le_mul hTest hPrice (norm_nonneg _) (by positivity)))
        (flight_frame_tail_price hB hg hTail)
    _ = _ := by ring

theorem flight_frame_aux_fourier :
    ∃ C ≥ (1:ℝ), ∀ {l L δ A : ℝ}, 2 ≤ l → 0 ≤ L → 0 < δ → δ ≤ 1 → 0 ≤ A → A * δ ≤ L →
    ∀ {v : AuxiliarySlot → FourierLp} {R : AuxiliarySlot → Axis → FourierLp},
    (∀ i, (∀ᵐ k ∂volume, ‖k‖ < 1 → ‖v i k‖ ≤ A) ∧ ‖flightFrameForce l (v i) (R i)‖ ≤ δ^2 * L ∧
      ∀ j, ‖R i j - flightFrameBandCut l (R i j)‖ ≤ L) →
    ∀ (d : TestAux), compactAux d → ∀ {H : Function3},
    (∀ᵐ x ∂volume, H x = ∑ i, (flightFrameSpatialRead (v i) x * auxiliarySlot (testAux d) i x +
      ∑ j, flightFrameSpatialRead (R i j) x * partialD (auxiliarySlot (testAux d) i) j x)) →
    |∫ x, H x| ≤ C * L * dirichlet (testAux d) := by
  obtain ⟨C,hC,estimate⟩ := entry_price
  let N := (Fintype.card AuxiliarySlot : ℝ)
  refine ⟨max 1 (N*C),le_max_left ..,?_⟩
  intro l L δ A hl hL hδ hδ₁ hA hsmall v R price d hd H hH
  choose u hu hs using flight_frame_aux_spectrum d hd
  choose g hg hB hD using hs
  let I := AuxiliarySlot ⊕ (AuxiliarySlot × Axis)
  let U : I → PhysicalL2 := Sum.elim u (fun ij => g ij.1 ij.2)
  let V : I → FourierLp := Sum.elim v (fun ij => R ij.1 ij.2)
  have he : ∀ᵐ x ∂volume, H x = ∑ i, flightFrameSpatialRead (V i) x * U i x := by
    filter_upwards [hH,ae_all_iff.mpr hu,ae_all_iff.mpr (fun i => ae_all_iff.mpr (hg i))]
      with x h h₁ h₂
    rw [h]
    simp only [I,U,V,Fintype.sum_sum_type,Fintype.sum_prod_type,Sum.elim_inl,Sum.elim_inr,
      Finset.sum_add_distrib,h₁,h₂]
  rw [flight_frame_spatial_sum U V he]
  let B := dirichlet (testAux d)
  have hb : 0 ≤ B := Real.sqrt_nonneg _
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type (fun m : AuxiliarySlot × Axis =>
    ⟪angularFourierL2 (U (.inr m)),V (.inr m)⟫_ℂ),← Finset.sum_add_distrib]
  change ‖∑ i, (⟪angularFourierL2 (u i),v i⟫_ℂ +
      ∑ j, ⟪angularFourierL2 (g i j),R i j⟫_ℂ)‖ ≤ _
  calc
    _ ≤ ∑ _i : AuxiliarySlot, C*L*B := by
      refine norm_sum_le_of_le _ fun i _ => ?_
      obtain ⟨h₁,h₂,h₃⟩ := price i
      exact estimate hl hL hδ hδ₁ hA hsmall h₁ h₂ h₃ hb (hB i) (hD i)
    _ = N*C*L*B := by simp [N,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hL) hb

end QG.Scalar.Fields
