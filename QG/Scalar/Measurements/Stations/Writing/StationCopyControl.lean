import QG.Scalar.Measurements.Stations.Writing.StationCopySwitch

/-! Lift the returned switch, its scalar offset and its battery rotation with an arbitrary idle. -/

noncomputable section

open QG.ScalarModel QG.Witness QG.Recognition QG.Boson

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)
open Records (left_of_commute swapLegs split_commute)
open private slice slice_left slice_right eq_of_slices from QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {K Y H L Z : Hilbert}
    {R : Split x.H K Y} {ι : Type} {f : ι → Amp} {A : Op Y}

/-- Locality on the original field lines is preserved upon adjoining a reference. -/
theorem StationMatrixOn.idle (ha : StationMatrixOn R f A)
    (P : Split Y H Z) (Q : Split x.H L Z)
    (hQ : ∀ B, Q.left.pull B = P.left.pull (R.left.pull B)) :
    StationMatrixOn Q f (P.left.pull A) := by
  intro T ht hw
  apply eq_of_slices P
  intro a b
  rw [slice_right,slice_left]
  apply ha
  · intro B
    let D := P.left.pull (R.right.pull B)
    have hd (X : Op x.H) : Commute D (Q.left.pull X) := by
      rw [hQ]
      change P.left.pull _ * P.left.pull _ = P.left.pull _ * P.left.pull _
      rw [stationLeft_mul,stationLeft_mul,(split_commute R X B).eq]
    have he := left_of_commute (swapLegs Q) x.o (Cutoffs.vacuumNorm x.D) D hd
    have h : Commute T D := by
      rw [← he]
      exact ht _
    unfold D at h
    change _ * _ = _ * _
    simpa only [slice_left,slice_right] using congrArg (fun A => slice P A a b) h.eq
  · intro j t
    have h := hw j t
    rw [hQ] at h
    change _ * _ = _ * _
    simpa only [slice_left,slice_right] using congrArg (fun A => slice P A a b) h.eq

/-- Either sign of the drive and the explicit derivative use the same
bound, with their own scalar coefficient. Battery phases act on equipment. -/
theorem stationCopyControl {D : ℝ} (ha : StationMatrixOn R f A)
    (hN : ‖A‖ ≤ 1) (hc : StationWeylCost (originalSectors x) R A D)
    (W : Unitary Y Y) (U : Unitary K K) (hw : unitaryOp W = R.right.pull (unitaryOp U))
    (z : ℂ) (P : Split Y H Z) (Q : Split x.H L Z)
    (hQ : ∀ B, Q.left.pull B = P.left.pull (R.left.pull B)) :
    let B := P.left.pull (z • ((1 : Op Y) + pullOp W A))
    ‖B‖ ≤ ‖z‖*2 ∧ StationMatrixOn Q f B ∧
      StationWeylCost (originalSectors x) Q B (‖z‖*D) := by
  intro B
  have hw' : unitaryOp W.symm = R.right.pull (unitaryOp U.symm) := by
    calc
      _ = (unitaryOp W).adjoint := W.adjoint_eq_symm.symm
      _ = (R.right.pull (unitaryOp U)).adjoint := congrArg _ hw
      _ = R.right.pull (unitaryOp U).adjoint := (pullAdjoint _ _).symm
      _ = _ := congrArg R.right.pull U.adjoint_eq_symm
  refine ⟨?_,?_,?_⟩
  · apply (pullNorm P.left.toOperation _).trans
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h₁ : ‖(1 : Op Y)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => (one_mul ‖v‖).symm.le
    exact (norm_add_le _ _).trans ((add_le_add h₁ ((stationPullNorm W A).trans hN)).trans
      (by norm_num))
  · apply StationMatrixOn.idle _ P Q hQ
    intro T ht h
    rw [pullOp,hw',hw]
    exact ((Commute.one_right T).add_right
      (((ht _).mul_right (ha T ht h)).mul_right (ht _))).smul_right z
  · have hD := hc.1
    have h₁ : StationWeylCost (originalSectors x) R (unitaryOp W) 0 := by
      rw [hw]
      exact StationWeylCost.equipment _ _ _
    have h₂ : StationWeylCost (originalSectors x) R (unitaryOp W.symm) 0 := h₁.symm
    have h₃ : StationWeylCost (originalSectors x) R (pullOp W A) D := by
      apply ((h₂.mul hc).mul h₁).mono
      rw [zero_mul,zero_add,mul_zero,add_zero]
      exact (mul_le_of_le_one_right (by positivity) (stationUnitaryNorm _)).trans
        (mul_le_of_le_one_left hD (stationUnitaryNorm _))
    have h₄ := (StationWeylCost.one _ _).add h₃
    rw [zero_add] at h₄
    exact (h₄.smul z).idle P Q hQ

end QG.Scalar.Measurements.Stations
