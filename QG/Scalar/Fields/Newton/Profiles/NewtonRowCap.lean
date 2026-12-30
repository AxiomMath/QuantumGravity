import QG.Scalar.Fields.Newton.Profiles.NewtonBlockAction
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarseTails

/-! Capping an input preserves the full trial graph after row projection. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering QG.Spectral
open private projected_block_action from QG.Scalar.Fields.Newton.Profiles.NewtonBlockAction
open private freeEnergyCap_commutes from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarseTails

set_option autoImplicit false

/-- A row supported below `2 * b` sees the same input and trial action
after capping the input at `32 * b`. -/
theorem newton_row_cap {c : Constants} (x : Realized c)
    {C : ℕ → Op x.H} {a ζ : ℝ} (D : TrialShellBounds x.F.energy C a ζ)
    {b : ℝ} (hb : 0 < b) (U : Op x.H) (hU : IsStarProjection U)
    (hcut : x.F.energy.P (Iio (2 * b)) * U = U)
    {v w : x.H.E} (hv : Graph D.operator v w) :
    let M := coarseFreeEnergy x b + D.compression (32 * b)
    let P := x.F.energy.P (Iic (32 * b))
    ‖U w‖ ≤ ‖M‖ * ‖v‖ ∧ U (P v) = U v ∧
      ∃ w', Graph D.operator (P v) w' ∧ U w' = U w := by
  intro M P
  let E := coarseFreeEnergy x b
  let B := D.compression (32 * b)
  let Q := x.F.energy.P (Iio (2 * b))
  have hClosed {L : ℝ} (hL : 2 * b ≤ L) : x.F.energy.P (Iic L) * U = U := by
    have hSub : Iio (2 * b) ⊆ Iic L := fun _ he => he.le.trans hL
    have hPQ : x.F.energy.P (Iic L) * Q = Q := by
      change x.F.energy.P (Iic L) * x.F.energy.P (Iio (2 * b)) = _
      rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iio,
        inter_eq_right.mpr hSub]
    calc
      _ = x.F.energy.P (Iic L) * (Q * U) := congrArg (x.F.energy.P (Iic L) * ·) hcut.symm
      _ = U := by rw [← mul_assoc, hPQ]; exact hcut
  have hPU : P * U = U := hClosed (by linarith)
  have hUP : U * P = U := by
    have hP : IsSelfAdjoint P := x.F.energy.symm _ measurableSet_Iic
    simpa only [star_mul, hU.isSelfAdjoint.star_eq, hP.star_eq] using congrArg star hPU
  have hAbsorb (t : x.H.E) : U (P t) = U t := DFunLike.congr_fun hUP t
  have hUw : U w = U (M v) :=
    projected_block_action x D hb U hU.isSelfAdjoint (hClosed le_rfl) hv
  refine ⟨?_, hAbsorb v, ?_⟩
  · rw [hUw]
    calc
      ‖U (M v)‖ ≤ ‖M v‖ := by
        simpa only [one_mul] using U.le_of_opNorm_le (hU.norm_le _) (M v)
      _ ≤ ‖M‖ * ‖v‖ := M.le_opNorm v
  · have hFree := coarseFreeEnergy_graph x hb v
    let u : x.F.energy.operator.domain := ⟨P v, hFree.choose⟩
    refine ⟨D.operator u, ⟨hFree.choose, rfl⟩, ?_⟩
    have hB : B v = P (D.interaction u) := D.compression_apply hFree.choose
    have hEP : E (P v) = P (E v) :=
      (DFunLike.congr_fun (freeEnergyCap_commutes x hb measurableSet_Iic).eq v).symm
    calc
      U (D.operator u) = U (E (P v) + D.interaction u) := by
        congr 1
        change x.F.energy.operator u + D.interaction u = E (P v) + D.interaction u
        rw [hFree.choose_spec]
      _ = U (M v) := by
        change U (E (P v) + D.interaction u) = U (E v + B v)
        simp only [map_add, hEP, hB, hAbsorb]
      _ = U w := hUw.symm

end QG.Scalar.Fields
