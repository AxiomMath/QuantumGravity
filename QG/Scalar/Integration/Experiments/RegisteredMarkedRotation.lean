import QG.Scalar.Integration.Experiments.RegisteredMarkedFamily
import QG.Scalar.Integration.Emission.RegisteredEmissionEscape
import QG.Scalar.Scattering.Products.FieldClockRotation

/-! The inverse clock rotation has a cut action on the registered family. -/

noncomputable section

open ContinuousLinearMap

namespace QG.Scalar.Integration.Marked.Opening

open ScalarModel ScalarModel.BH Witness Boson Scattering
open QG.Scalar.Microscopic.RadialEmissionBank (physicalLevels physicalLevel_reads)
open QG.Scalar.Microscopic.PhysicalClockFactor (image image_apply fixes_complement)
open private fieldCutLevelSum_zero from QG.Scalar.Scattering.Products.FieldClockRotation
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {c : Constants} {n : ℕ} {τ : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table S n} {O : RegisteredReserveInputs (.marked T)}

local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)

/-- The late head sum and the full radial target contain the rotating columns. -/
theorem inverseClockAction (L : Opening O) (H : L.Bounds) (P : PrincipalFactors c)
    (hQ : FieldCutAction X (fieldCutLevelSum O.Q)) :
    FieldCutAction X
      (unitaryOp (H := completedHilbert) (L.family H P).clockRotation.map.symm -
        (1 : Op completedHilbert)) := by
  rw [(L.family_maps H P).2.2.2.2.2]
  let A := L.clock P
  let Z (j : ℕ) : Op (X).H := O.Q j
  let Q := fieldCutLevelSum Z
  let Y (a : ℕ × ℕ) := (physicalLevels L.sources true).level a.1 a.2
  let R := fieldCutLevelSum Y
  have hCutQ : FieldCutAction X Q := hQ
  have hCutR : FieldCutAction X R := RegisteredEmission.physicalRadialCut L.sources true
  have hQself : IsSelfAdjoint Q := (fieldCutLevelSum_project Z).1
  have hRself : IsSelfAdjoint R := (fieldCutLevelSum_project Y).1
  have hZ (j : ℕ) : Body.project (Z j) := O.heads.project j
  have hZApart : Pairwise fun i j => Z i * Z j = 0 := O.heads.apart
  have hY (a : ℕ × ℕ) : Body.project (Y a) := (physicalLevels L.sources true).projection a.1 a.2
  have hRQ (j : ℕ) : R * Z j = 0 := by
    apply fieldCutLevelSum_zero Y hY (physicalLevels L.sources true).apart
    intro a
    apply ContinuousLinearMap.ext
    intro v
    change Y a (Z j v) = 0
    apply apply_eq_zero_of_inner (hY a).1
    exact fun w => QG.Scalar.Binding.MovingCompatibility.inner_eq_zero_of_noScalarVacancy _
      (physicalLevel_reads L.sources true a.1 a.2 w) (O.scalar j v)
  have hQR (j : ℕ) : Z j * R = 0 := by
    simpa only [star_mul, (hZ j).1.star_eq, hRself.star_eq, star_zero] using
      congrArg star (hRQ j)
  have hQRsum : Q * R = 0 := fieldCutLevelSum_zero Z hZ hZApart R hQR
  have hRQsum : R * Q = 0 := by
    simpa only [star_mul, hQself.star_eq, hRself.star_eq, star_zero] using congrArg star hQRsum
  refine FieldCutAction.of_rest (x := X) (QG.Scalar.Microscopic.PhysicalClockFactor.unitary A).symm
    (hQself.add hRself) (hCutQ.add hCutR) ?_
  intro v
  refine (fixes_complement A (v - (Q + R) v) ?_).2
  intro j
  let I := image A j
  have hHead : Y (0, j) * I = I := by
    apply ContinuousLinearMap.ext
    intro w
    change Y (0, j) (image A j w) = image A j w
    rw [image_apply]
    exact A.targetHead j w
  have hTarget : R * Y (0, j) = Y (0, j) := by
    simpa only [star_mul, (fieldCutLevelSum_project Y).1.star_eq, (hY (0, j)).1.star_eq] using
      congrArg star (fieldCutLevelSum_recover Y (0, j) (hY (0, j)))
  have hRI : R * I = I := by
    calc
      R * I = R * (Y (0, j) * I) := by rw [hHead]
      _ = I := by rw [← mul_assoc, hTarget, hHead]
  have hIR : I.adjoint * R = I.adjoint := by
    simpa only [star_mul, hRself.star_eq, star_eq_adjoint] using congrArg star hRI
  have hIQ : I.adjoint * Q = 0 := by
    rw [← hIR, mul_assoc, hRQsum, mul_zero]
  have hFirst : Z j * (Q + R) = Z j := by
    rw [mul_add, hQR, add_zero]
    exact fieldCutLevelSum_recover Z j (hZ j)
  have hSecond : I.adjoint * (Q + R) = I.adjoint := by
    rw [mul_add, hIQ, zero_add, hIR]
  constructor
  · change Z j (v - (Q + R) v) = 0
    rw [map_sub, sub_eq_zero]
    exact (DFunLike.congr_fun hFirst v).symm
  · change I.adjoint (v - (Q + R) v) = 0
    rw [map_sub, sub_eq_zero]
    exact (DFunLike.congr_fun hSecond v).symm

end QG.Scalar.Integration.Marked.Opening
