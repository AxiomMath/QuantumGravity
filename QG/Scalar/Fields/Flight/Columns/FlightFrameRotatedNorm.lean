import QG.Scalar.Geometry.Dirichlet.FourierTest
import QG.Scalar.Geometry.Flow.TangentLaws
import QG.Scalar.Geometry.Dirichlet.FieldResidual
import QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigTestNorm

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open scoped ENNReal

open private rimShell_sum_norm from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigTestNorm
open private tangent_vectorField_smooth from QG.Scalar.Geometry.Flow.TangentLaws

theorem flight_frame_rotated_norm :
    ∃ C ≥ (1:ℝ), ∀ {w : Amp}, SmoothEnergy w →
    let z := vectorField w
    let q := fun x => ∑ i : Component, (‖position z i x‖ +
      (‖velocity z i x‖ + ∑ k, ‖partialD (position z i) k x‖))
    MemLp q 2 volume ∧ lpNorm q 2 volume ≤ C * (xNorm 2 z + xNorm 3 w) := by
  let P (i : Component) : Phase →L[ℝ] PhysicalL2 :=
    rateDerivativeL2 [] (by simp) ∘L velocityInput i
  let R : Component × Option Axis → Phase →L[ℝ] PhysicalL2
    | (i, none) => P i
    | (i, some k) => scalarDerivativeL2 [k] (by simp) (by simp) ∘L positionInput i
  let Cp : ℝ := ∑ i, ‖P i‖
  let Cr : ℝ := ∑ s, ‖R s‖
  let C := max 1 (max Cp Cr)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro w hw z q
  have hz : SmoothEnergy z := tangent_vectorField_smooth hw
  have hSlot {y : Amp} (hy : SmoothEnergy y) (T : Phase →L[ℝ] PhysicalL2)
      {f : Function3} (h : ⇑(T (coordinates 2 y)) =ᵐ[volume] f) :
      MemLp f 2 volume ∧ lpNorm f 2 volume ≤ ‖T‖ * xNorm 2 y := by
    refine ⟨(memLp_congr_ae h).mp (Lp.memLp _), ?_⟩
    rw [← toReal_eLpNorm, ← eLpNorm_congr_ae h, ← Lp.norm_def]
    exact (T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (coordinates_norm_le_xNorm (hy 2)) (norm_nonneg _))
  have hP (i : Component) :
      MemLp (position z i) 2 volume ∧ lpNorm (position z i) 2 volume ≤ ‖P i‖ * xNorm 3 w := by
    change MemLp (position (vectorField w) i) 2 volume ∧
      lpNorm (position (vectorField w) i) 2 volume ≤ ‖P i‖ * xNorm 3 w
    rw [position_vectorField]
    have h := hSlot hw (P i) (velocityInput_ae i [] (by simp) hw)
    exact ⟨h.1, h.2.trans
      (mul_le_mul_of_nonneg_left (lower_X (by decide : 2 ≤ 3) (hw 3)).2 (norm_nonneg _))⟩
  let F : Component × Option Axis → Function3
    | (i, none) => velocity z i
    | (i, some k) => partialD (position z i) k
  have hR (s : Component × Option Axis) :
      MemLp (F s) 2 volume ∧ lpNorm (F s) 2 volume ≤ ‖R s‖ * xNorm 2 z := by
    apply hSlot hz (R s)
    rcases s with ⟨i, _ | k⟩
    · exact velocityInput_ae i [] (by simp) hz
    · exact positionInput_derivative_ae hz i [k] (by simp) (by simp)
  let p (x : Space3) := ∑ i, ‖position z i x‖
  let r (x : Space3) := ∑ s, ‖F s x‖
  have hq : q = p + r := by
    funext x
    simp only [q, p, r, Pi.add_apply, Finset.sum_add_distrib,
      Fintype.sum_prod_type, Fintype.sum_option, F]
  obtain ⟨hpMem, hpBound⟩ := rimShell_sum_norm (f := position z)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (fun i => (hP i).1)
  obtain ⟨hrMem, hrBound⟩ := rimShell_sum_norm (f := F)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (fun s => (hR s).1)
  have hp : lpNorm p 2 volume ≤ C * xNorm 3 w := by
    calc
      _ ≤ ∑ i, lpNorm (position z i) 2 volume := hpBound
      _ ≤ ∑ i, ‖P i‖ * xNorm 3 w := Finset.sum_le_sum fun i _ => (hP i).2
      _ = Cp * xNorm 3 w := (Finset.sum_mul ..).symm
      _ ≤ C * xNorm 3 w :=
        mul_le_mul_of_nonneg_right ((le_max_left Cp Cr).trans (le_max_right 1 _)) (xNorm_nonneg 3 w)
  have hr : lpNorm r 2 volume ≤ C * xNorm 2 z := by
    calc
      _ ≤ ∑ s, lpNorm (F s) 2 volume := hrBound
      _ ≤ ∑ s, ‖R s‖ * xNorm 2 z := Finset.sum_le_sum fun s _ => (hR s).2
      _ = Cr * xNorm 2 z := (Finset.sum_mul ..).symm
      _ ≤ C * xNorm 2 z :=
        mul_le_mul_of_nonneg_right ((le_max_right Cp Cr).trans (le_max_right 1 _)) (xNorm_nonneg 2 z)
  rw [hq]
  refine ⟨hpMem.add hrMem, ?_⟩
  calc
    lpNorm (p + r) 2 volume ≤ lpNorm p 2 volume + lpNorm r 2 volume :=
      lpNorm_add_le hpMem (by norm_num)
    _ ≤ C * xNorm 3 w + C * xNorm 2 z := add_le_add hp hr
    _ = C * (xNorm 2 z + xNorm 3 w) := by rw [mul_add, add_comm]

end QG.Scalar.Fields
