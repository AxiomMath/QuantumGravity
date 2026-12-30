import QG.Scalar.Dynamics.Einstein.MarkedWords.UnderClipped
import QG.Scalar.Dynamics.Einstein.MarkedWords.UnderSplit
import QG.Scalar.Dynamics.Einstein.MarkedWords.CapRemoval

/-! `sp:II:letters`, shifts. A propagated input can leave the covering while remaining off
every low face. Only the difference of the marked word from the identity has to re-enter
the covering. -/

noncomputable section
open MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Witness QG.Recognition
open QG.Canonical.BodyPlacement
open QG.Scalar.Fields
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {R : ShiftRows c} {K : ℝ}

theorem square_cap_mono {A B : ℝ} {v : completedHilbert.E} (hv : SquareCap c A v)
    (h : A ≤ B) : SquareCap c B v := by
  let E := clippedSquareSpectrum completedSectors c.hbar
  have he := E.inter _ _ (measurableSet_Iic (a := B)) (measurableSet_Iic (a := A))
  rw [inter_eq_right.mpr (Iic_subset_Iic.mpr h)] at he
  have hw : E.P (Iic A) v = v := hv
  have hm := DFunLike.congr_fun he.symm v
  change E.P (Iic B) (E.P (Iic A) v) = E.P (Iic A) v at hm
  rw [hw] at hm
  exact hm

theorem caps_mono {B A : ℝ} {v : completedHilbert.E} (hv : ClippedCaps c K A v)
    (hA : 0 ≤ A) (h : K ≤ B) : ClippedCaps c B A v :=
  ⟨hv.1.mono (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hA _)),
    square_cap_mono hv.2 (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hA _))⟩

/-- The ordinary or retained price after extraction, or a propagated
column with the same price at the next extraction. -/
def EndpointColumn (R : ShiftRows c) (K : ℝ) (j : ℕ) (v : completedHilbert.E) : Prop :=
  R.Under (K * r j) v ∨ (R.Clear (K * r j) v ∧ ClippedCaps c K (r j) v)

theorem Enclosed.endpoint_split (hr : R.Enclosed) (hK : 1 ≤ K) :
    ∃ D ≥ (1 : ℝ), ∃ B ≥ (1 : ℝ), ∀ j v, R.EndpointColumn K j v →
      ∃ u z, v = u + z ∧ ShiftCap c (D*r j) u ∧
        Supported (base c) z (fun n k σ => ¬ R.low n k σ) ∧
        ClippedCaps c B (r j) z ∧ ‖u‖ ≤ ‖v‖ ∧ ‖z‖ ≤ ‖v‖ := by
  obtain ⟨D,hD,split⟩ := hr.split_under
  obtain ⟨B,hB,caps⟩ := R.under_clipped_caps hK
  refine ⟨D*K,one_le_mul_of_one_le_of_one_le hD hK,max B K,hB.trans (le_max_left ..),?_⟩
  intro j v hv
  have hj := r_one_le j
  have hj₀ := zero_le_one.trans hj
  rcases hv with hv | ⟨hv,hs⟩
  · obtain ⟨u,z,he,hu,hz,hLow,huN,hzN⟩ := split (one_le_mul_of_one_le_of_one_le hK hj) v hv
    refine ⟨u,z,he,by rw [mul_assoc]; exact hu,hLow,?_,huN,hzN⟩
    exact caps_mono (caps j z hz) hj₀ (le_max_left ..)
  · exact ⟨0,v,(zero_add v).symm,map_zero ((base c).F.energy.P _),hv.1,
      caps_mono hs hj₀ (le_max_right ..),by simp,le_rfl⟩

/-- Keep the price on the difference, with the full norm before any
extraction. No orthogonality between two copy chains is needed. -/
theorem Confined.endpoint {X : Unitary completedHilbert completedHilbert}
    (hX : R.Confined (unitaryOp X - 1)) (hK : 1 ≤ K) :
    ∃ D ≥ (1 : ℝ), ∀ j v, R.EndpointColumn K j v → R.Under (D*r j) (X v-v) := by
  obtain ⟨C,hC,hX⟩ := hX
  refine ⟨C*K,one_le_mul_of_one_le_of_one_le hC hK,fun j v hv => ?_⟩
  rw [mul_assoc]
  exact hX (one_le_mul_of_one_le_of_one_le hK (r_one_le j)) v (hv.imp_right And.left)

end QG.Scalar.Dynamics.Radiation.ShiftRows
