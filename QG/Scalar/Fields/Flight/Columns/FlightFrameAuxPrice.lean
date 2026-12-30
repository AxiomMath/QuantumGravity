import QG.Scalar.Fields.Flight.Columns.FlightFrameLoadDual
import QG.Scalar.Fields.Flight.Columns.FlightFrameAuxJet

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

theorem flight_frame_aux_price :
    ∃ C ≥ (1:ℝ), ∀ {L : ℝ}, 0 ≤ L →
    ∀ {q : AuxiliarySlot → Function3} {a : AuxiliarySlot → Axis → Function3} {f g : Function3},
    MemLp f (6/5) volume → lpNorm f (6/5) volume ≤ L →
    MemLp g 2 volume → lpNorm g 2 volume ≤ L →
    (∀ᵐ x ∂volume, ∀ i, ‖q i x‖ ≤ ‖f x‖ ∧ ∀ k, ‖a i k x‖ ≤ ‖g x‖) →
    ∀ d : TestAux, compactAux d →
    let z := testAux d
    |∫ x, ∑ i, (q i x * auxiliarySlot z i x +
      ∑ k, a i k x * partialD (auxiliarySlot z i) k x)| ≤ C * L * dirichlet z := by
  obtain ⟨C, hC, hSlots⟩ := flight_frame_aux_slots
  refine ⟨2 * C, by linarith only [hC], ?_⟩
  intro L hL q a f g hf hfl hg hgl hMajor d hd z
  let Q : Function3 := fun x => ∑ i : AuxiliarySlot, ‖auxiliarySlot z i x‖
  let R : Function3 := fun x => ∑ i : AuxiliarySlot, ∑ k, ‖partialD (auxiliarySlot z i) k x‖
  let e : Function3 := fun x => ∑ i, (q i x * auxiliarySlot z i x +
    ∑ k, a i k x * partialD (auxiliarySlot z i) k x)
  obtain ⟨hQ, hQB, hR, hRB⟩ := hSlots d hd
  have hM : 0 ≤ C * dirichlet z :=
    mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans hC) (Real.sqrt_nonneg _)
  have he : ∀ᵐ x ∂volume, ‖e x‖ ≤ ‖f x‖ * Q x + ‖g x‖ * R x := by
    filter_upwards [hMajor] with x hx
    calc
      ‖e x‖ ≤ ∑ i, (‖q i x‖ * ‖auxiliarySlot z i x‖ +
          ∑ k, ‖a i k x‖ * ‖partialD (auxiliarySlot z i) k x‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (norm_add_le _ _).trans (add_le_add (le_of_eq (norm_mul _ _)) ?_)
        simpa only [norm_mul] using
          norm_sum_le Finset.univ (fun k => a i k x * partialD (auxiliarySlot z i) k x)
      _ ≤ ∑ i, (‖f x‖ * ‖auxiliarySlot z i x‖ +
          ∑ k, ‖g x‖ * ‖partialD (auxiliarySlot z i) k x‖) := by
        refine Finset.sum_le_sum fun i _ => add_le_add ?_ (Finset.sum_le_sum fun k _ => ?_)
        · exact mul_le_mul_of_nonneg_right (hx i).1 (norm_nonneg _)
        · exact mul_le_mul_of_nonneg_right ((hx i).2 k) (norm_nonneg _)
      _ = ‖f x‖ * Q x + ‖g x‖ * R x := by
        simp only [Q, R, Finset.sum_add_distrib, Finset.mul_sum]
  change |∫ x, e x| ≤ _
  calc
    _ ≤ 2 * L * (C * dirichlet z) :=
      flight_frame_load_dual hL hM hf hfl hg hgl hQ hQB hR hRB he
    _ = _ := by ring

end QG.Scalar.Fields
