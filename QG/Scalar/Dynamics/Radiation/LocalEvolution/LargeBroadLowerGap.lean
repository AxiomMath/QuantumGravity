import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalGroup
import QG.Scalar.Fields.Occupation.GuardDiagonals
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

/-! Duality for the lower tail at a local square-block gap. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open QG.Scalar.Laboratory (newtonLocalVacuum)
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The upper tail of the reverse unitary bounds the lower tail of the
forward unitary on the preserved vacuum sector. -/
theorem broad_lower_gap (E : Spectrum completedHilbert) (P : Op completedHilbert)
    (U : Unitary completedHilbert completedHilbert) (hP : IsStarProjection P)
    (hComm : ∀ v, P (U v) = U (P v)) {a b ε : ℝ} (hε : 0 ≤ ε)
    (hLow : Commute P (E.P (Iic a)))
    (hUpper : ∀ v, P v = v → E.P (Iic a) v = v →
      ‖E.P (Ioi b) (U.symm v)‖ ≤ ε*‖v‖)
    {v : completedHilbert.E} (hvP : P v = v) (hv : E.P (Ioi b) v = v) :
    ‖E.P (Iic a) (U v)‖ ≤ ε*‖v‖ := by
  let L := E.P (Iic a)
  let Q := E.P (Ioi b)
  let T := Q.comp ((unitaryOp U.symm).comp (P.comp L))
  have hL : L * L = L := by
    rw [show L * L = E.P (Iic a) * E.P (Iic a) from rfl,
      ← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hNorm : ‖T‖ ≤ ε := by
    apply ContinuousLinearMap.opNorm_le_bound _ hε
    intro w
    let z := P (L w)
    have hzP : P z = z := DFunLike.congr_fun hP.isIdempotentElem.eq (L w)
    have hzL : L z = z :=
      (DFunLike.congr_fun hLow.symm.eq (L w)).trans (congrArg P (DFunLike.congr_fun hL w))
    have hzN : ‖z‖ ≤ ‖w‖ :=
      ((P.le_of_opNorm_le hP.norm_le (L w)).trans_eq (one_mul _)).trans
        ((fromSpectral E).toEvents.contract measurableSet_Iic w)
    exact (hUpper z hzP hzL).trans (mul_le_mul_of_nonneg_left hzN hε)
  have hAdj : T.adjoint = L.comp (P.comp ((unitaryOp U).comp Q)) := by
    simp only [T, ContinuousLinearMap.adjoint_comp, (E.symm _ measurableSet_Ioi).adjoint_eq,
      (E.symm _ measurableSet_Iic).adjoint_eq, hP.isSelfAdjoint.adjoint_eq,
      show (unitaryOp U.symm).adjoint = unitaryOp U from U.symm.adjoint_eq_symm,
      ContinuousLinearMap.comp_assoc, L, Q]
  have hAdjV : T.adjoint v = L (U v) := by
    rw [hAdj]
    change L (P (U (Q v))) = L (U v)
    rw [show Q v = v from hv, hComm, hvP]
  change ‖L (U v)‖ ≤ _
  rw [← hAdjV]
  exact (T.adjoint.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (by rwa [ContinuousLinearMap.adjoint.norm_map]) (norm_nonneg _))

set_option linter.unusedVariables false in
/-- The local vacuum is a star projection and commutes with every
additive shell-energy cutoff. -/
theorem broad_local_vacuum_ops (c : Constants) (K : ℕ) :
    IsStarProjection (newtonLocalVacuum K) ∧
      ∀ (B : ShellObservable ℝ) (a : ℝ),
        Commute (newtonLocalVacuum K) ((B.spectral completedSectors).P (Iic a)) := by
  let A := {k : Space3 | ‖k‖ ∈ Ioi (6/(2 : ℝ)^(K*K))}
  let N := relativeEntry_countBandNumber A (measurableSet_Ioi.preimage continuous_norm.measurable)
  let E := N.spectral completedSectors
  have hI : MeasurableSet (Iio (1 : ℝ)) := measurableSet_Iio
  refine ⟨?_, fun B a => shell_commute completedSectors N B hI measurableSet_Iic⟩
  change IsStarProjection (E.P (Iio 1))
  refine ⟨?_, E.symm _ hI⟩
  change E.P (Iio 1) * E.P (Iio 1) = E.P (Iio 1)
  rw [← E.inter _ _ hI hI, inter_self]

/-- The two half-line tails bound the norm of the residual outside the
half-open interval. -/
theorem broad_lower_band (E : Spectrum completedHilbert) {a b ε : ℝ} (hab : a ≤ b)
    {x : completedHilbert.E} (hLow : ‖E.P (Iic a) x‖ ≤ ε) (hHigh : ‖E.P (Ioi b) x‖ ≤ ε) :
    ‖x - E.P (Ioc a b) x‖ ≤ 2*ε := by
  have hWhole := outer_projection_compl E (D := Iic b) measurableSet_Iic x
  have hParts := outer_projection_compl E (D := Iic a) measurableSet_Iic (E.P (Iic b) x)
  have hLower : E.P (Iic a) (E.P (Iic b) x) = E.P (Iic a) x := by
    change (E.P (Iic a) * E.P (Iic b)) x = _
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic,
      inter_eq_left.mpr (Iic_subset_Iic.mpr hab)]
  have hBand : E.P (Ioi a) (E.P (Iic b) x) = E.P (Ioc a b) x := by
    change (E.P (Ioi a) * E.P (Iic b)) x = _
    rw [← E.inter _ _ measurableSet_Ioi measurableSet_Iic]
    rfl
  rw [compl_Iic] at hWhole
  rw [compl_Iic, hLower, hBand] at hParts
  have hSplit : x - E.P (Ioc a b) x = E.P (Iic a) x + E.P (Ioi b) x := by
    apply sub_eq_iff_eq_add.mpr
    calc
      x = E.P (Iic a) x + E.P (Ioc a b) x + E.P (Ioi b) x :=
        ((congrArg (· + E.P (Ioi b) x) hParts).trans hWhole).symm
      _ = _ := by abel
  rw [hSplit]
  exact (norm_add_le _ _).trans ((add_le_add hLow hHigh).trans_eq (by ring))

end QG.Scalar.Dynamics.Radiation
