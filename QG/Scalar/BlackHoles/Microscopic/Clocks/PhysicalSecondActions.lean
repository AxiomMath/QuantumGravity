import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedActions
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedCovariance

/-! The physical 8r reserve and the completed second column on the original late source. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalSecondColumns

open RadialEmissionBank (PhysicalSources FactorInputs embedSource_momentum
  embedSource_sign embedSource_mate embedSource_rotation)
open OpeningOccupiedRestrictions (AdmittedEnclosure)
open private sourceRead from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSecondColumns

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {c : Constants} {x : Realized c} {S : PhysicalSources x}
  {Q : Op x.H} {j : ℕ} (range : (S.source (false, j)).space = Q.range)

private theorem reserve_commutes {D : x.H.E → x.H.E}
    (hQ : Function.Commute Q D)
    (hS : MapsTo D ((S.source (false, j)).space : Set x.H.E) (S.source (false, j)).space)
    (hEmbed : ∀ u : (S.source (false, j)).space,
      D (RadialEmissionBank.physicalEmbed S false 0 j u) =
        RadialEmissionBank.physicalEmbed S false 0 j ⟨D u.val, hS u.property⟩) :
    Function.Commute (reserve Q j range) D := by
  intro v
  change RadialEmissionBank.physicalEmbed S false 0 j (sourceRead Q (false, j) range (D v)) =
    D (RadialEmissionBank.physicalEmbed S false 0 j (sourceRead Q (false, j) range v))
  rw [hEmbed]
  exact congrArg (RadialEmissionBank.physicalEmbed S false 0 j) (Subtype.ext (hQ v))

/-- The literal 8r reserve inherits mate covariance from its source
projection and the original radial embedding. -/
theorem reserve_mate (hQ : Function.Commute Q x.θ.boundary.symmetry.mate) :
    Function.Commute (reserve Q j range) x.θ.boundary.symmetry.mate :=
  reserve_commutes range hQ (S.source (false, j)).mate
    (embedSource_mate x (false, j) 0 (S.source (false, j)))

/-- The radial embedding's physical actions extend to the actual
ambient reserve by restricting the output of the source projection. -/
theorem reserve_covariance (hQ : EmissionCovariance.Data (x := x) Q) :
    EmissionCovariance.Data (x := x) (reserve Q j range) where
  momentum U hU := by
    let V := (fun k : Space3 => (c.hbar / c.length) • k) ⁻¹' U
    have hV : MeasurableSet V := (measurable_id.const_smul (c.hbar / c.length)) hU
    have hCut : RowMomentum.cut x V = x.F.charge.P (Prod.snd ⁻¹' U) :=
      BindingFirstCopies.momentum_cut_eq x U
    have h : Commute Q (RowMomentum.cut x V) := hCut ▸ hQ.momentum U hU
    have hc : Function.Commute (reserve Q j range) (RowMomentum.cut x V) :=
      reserve_commutes range (fun v => DFunLike.congr_fun h.eq v)
        ((S.source (false, j)).momentum V hV)
        (embedSource_momentum x (false, j) 0 (S.source (false, j)) hV)
    exact hCut ▸ (show Commute (reserve Q j range) (RowMomentum.cut x V) from
      ContinuousLinearMap.ext hc)
  scalar := reserve_commutes range hQ.scalar (S.source (false, j)).sign
    (embedSource_sign x (false, j) 0 (S.source (false, j)))
  mate := reserve_mate range hQ.mate
  rotation L hL := reserve_commutes range (hQ.rotation L hL) ((S.source (false, j)).rotation L hL)
    (embedSource_rotation x (false, j) 0 (S.source (false, j)) L hL)

section Completion

variable {E : FactorInputs S} {P : ℕ → Op x.H} {A : AdmittedEnclosure E}
  (R : AdmittedRead P A) (projection : ∀ j, IsStarProjection (P j))
  (ranges : ∀ j, (S.source (false, j)).space = (P j).range)

/-- With the actual reserve, source and admitted covariance suffice for
all four actions of the completed column, including its positive root. -/
theorem second_covariance (j : ℕ) (hP : EmissionCovariance.Data (x := x) (P j))
    (hA : EmissionCovariance.Data (x := x) (R.column j)) :
    EmissionCovariance.Data (x := x) (defect R projection ranges j).second :=
  OccupiedCovariance.second (defect R projection ranges j) hP hA (reserve_covariance (ranges j) hP)

/-- Mate covariance of the completed column requires only the mate
identities for its source and admitted read. -/
theorem second_mate (j : ℕ)
    (hP : Function.Commute (P j) x.θ.boundary.symmetry.mate)
    (hA : Function.Commute (R.column j) x.θ.boundary.symmetry.mate) :
    Function.Commute (defect R projection ranges j).second x.θ.boundary.symmetry.mate :=
  let D := defect R projection ranges j
  D.second_mate D (bindingRealFockMate x.θ.boundary.symmetry)
    x.θ.boundary.symmetry.anti hP hA (reserve_mate (ranges j) hP)

end Completion

end QG.Scalar.Microscopic.PhysicalSecondColumns

namespace QG.Scalar.Microscopic.PhysicalAdmittedRead

open QG.Canonical.BH.IdleLaw (Live Table Feed PolygonRead)
open RadialEmissionBank (PhysicalSources FactorInputs)
open PhysicalAdmittedDepths (Apart Transport mixedLevels)
open PhysicalPreplacementAction (SlicePlacements PlacementActions positiveRead signed_covariance)
open OpeningInactiveStore (ReleasedRead)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} {T : Table B}
  {feed : ∀ s : Live B, Feed p (T.atKey s)} {IZ : Iso x.H x.H}
  {copies : ∀ s : Live B, EmissionSpace.Copies p (T.atKey s).initial
    (feed s).bodies.τ (feed s).bodies.C (T.atKey s).d (T.atKey s).polygonShapes IZ}
  {S : PhysicalSources x} {E : FactorInputs S} {admittedApart : Apart copies} {transport : Transport copies}
  (source : E.source = mixedLevels copies S admittedApart transport)
  (P : PositiveRead copies) (outputApart : OutputApart P)
  (ranges : ∀ j, (S.source (false, j)).space = (lateProjection B.clock j).range)

private theorem lateProject (j : ℕ) : IsStarProjection (lateProjection B.clock j) :=
  ⟨(lateProjection_project B.clock j).2, (lateProjection_project B.clock j).1⟩

/-- The literal admitted read commutes with the mate on the entire ambient space. -/
theorem admitted_mate (j : ℕ) :
    Function.Commute ((admittedRead P source outputApart).column j) x.θ.boundary.symmetry.mate :=
  signed_mate P j

/-- The literal 8r reserve on the full late block commutes with the mate. -/
theorem late_reserve_mate (j : ℕ) :
    Function.Commute (PhysicalSecondColumns.reserve (lateProjection B.clock j) j (ranges j))
      x.θ.boundary.symmetry.mate :=
  PhysicalSecondColumns.reserve_mate (ranges j) (PhysicalClockResolution.late_commutes_mate B j)

/-- The completed physical second column has unconditional mate covariance
once its original signed read and 8r reserve are defined. -/
theorem completed_mate (j : ℕ) :
    Function.Commute
      (PhysicalSecondColumns.defect (admittedRead P source outputApart) (lateProject (B := B)) ranges j).second
      x.θ.boundary.symmetry.mate :=
  PhysicalSecondColumns.second_mate (admittedRead P source outputApart) (lateProject (B := B)) ranges j
    (PhysicalClockResolution.late_commutes_mate B j) (admitted_mate source P outputApart j)

variable {a : QG.Canonical.BH.Inputs B}
  {reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj}
  {image : ∀ s : Live B, PolygonRead (T.atKey s)}
  (K : SlicePlacements reads copies image)
  (apart : Pairwise fun s t => (image s).focus * (image t).focus = 0)
  (signedApart : OutputApart (positiveRead K apart))

/-- Covariance of the literal admitted read made from the key placements. -/
theorem admitted_covariance (actions : PlacementActions K) (j : ℕ) :
    EmissionCovariance.Data (x := x) ((admittedRead (positiveRead K apart) source signedApart).column j) :=
  signed_covariance K apart actions j

/-- Covariance of the completed column with the same original late block,
literal admitted read and radial 8r reserve. -/
theorem completed_covariance (late : ∀ j, PhysicalClockResolution.AngularActions (lateProjection B.clock j))
    (actions : PlacementActions K) (j : ℕ) :
    EmissionCovariance.Data (x := x)
      (PhysicalSecondColumns.defect (admittedRead (positiveRead K apart) source signedApart)
        (lateProject (B := B)) ranges j).second :=
  PhysicalSecondColumns.second_covariance
    (admittedRead (positiveRead K apart) source signedApart) (lateProject (B := B)) ranges j
    ⟨(late j).momentum, (late j).scalar, PhysicalClockResolution.late_commutes_mate B j,
      (late j).rotation⟩
    (admitted_covariance source K apart signedApart actions j)

end QG.Scalar.Microscopic.PhysicalAdmittedRead
