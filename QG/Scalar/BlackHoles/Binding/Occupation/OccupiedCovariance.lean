import QG.Canonical.BlackHoles.EmissionCovariance
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingEquivariance
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingRealInsert
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.DefectSymmetry
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! Covariance of the completed occupied column on the physical Fock space. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical QG.Scalar.Microscopic
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Binding.OccupiedCovariance

open private adjoint_intertwines_of_inner adjoint_intertwines_of_selfAdjoint
  from QG.Scalar.BlackHoles.Binding.Vacancies.BindingEquivariance

variable {H : Hilbert}

private theorem second_commutes (D : DefectData H) {P : Op H}
    (hs : Commute D.source P) (ha : Commute D.admitted P)
    (haAdj : Commute D.admitted.adjoint P) (hr : Commute D.reserve P) :
    Commute D.second P := by
  have hdefect := hs.sub_left (haAdj.mul_left ha)
  have hroot : Commute D.root P := by
    change Commute (CFC.sqrt (D.source - D.admitted.adjoint * D.admitted)) P
    exact hdefect.cfcₙ_nnreal NNReal.sqrt
  exact ha.add_left (hr.mul_left hroot)

private theorem second_unitary (D : DefectData H) (U : Unitary H H)
    (hs : Function.Commute D.source U) (ha : Function.Commute D.admitted U)
    (hr : Function.Commute D.reserve U) : Function.Commute D.second U := by
  let P := U.toLinearIsometry.toContinuousLinearMap
  have hComm (T : Op H) (h : Function.Commute T U) : Commute T P :=
    ContinuousLinearMap.ext h
  have haAdj : Function.Commute D.admitted.adjoint U :=
    adjoint_intertwines_of_inner D.admitted U id U.surjective U.inner_map_map ha
  intro v
  exact DFunLike.congr_fun
    (second_commutes D (hComm _ hs) (hComm _ ha) (hComm _ haAdj) (hComm _ hr)).eq v

/-- Momentum cuts, scalar sign, conjugate mate and rotations commute with
the actual completed occupied column when they commute with each supplier. -/
theorem second {c : Constants} {x : Realized c} (D : DefectData x.H)
    (hs : EmissionCovariance.Data (x := x) D.source)
    (ha : EmissionCovariance.Data (x := x) D.admitted)
    (hr : EmissionCovariance.Data (x := x) D.reserve) :
    EmissionCovariance.Data (x := x) D.second where
  momentum E hE := by
    let P := x.F.charge.P (Prod.snd ⁻¹' E)
    have hP : IsSelfAdjoint P := x.F.charge.symm _ (measurable_snd hE)
    have haP : Function.Commute D.admitted P := fun v => DFunLike.congr_fun (ha.momentum E hE).eq v
    have hAdj : Commute D.admitted.adjoint P :=
      ContinuousLinearMap.ext (adjoint_intertwines_of_selfAdjoint D.admitted P hP haP)
    exact second_commutes D (hs.momentum E hE) (ha.momentum E hE) hAdj (hr.momentum E hE)
  scalar := second_unitary D x.θ.boundary.symmetry.sign hs.scalar ha.scalar hr.scalar
  mate :=
    D.second_mate D (bindingRealFockMate x.θ.boundary.symmetry)
      x.θ.boundary.symmetry.anti hs.mate ha.mate hr.mate
  rotation A hA := second_unitary D (x.F.boost A) (hs.rotation A hA)
    (ha.rotation A hA) (hr.rotation A hA)

end QG.Scalar.Binding.OccupiedCovariance
