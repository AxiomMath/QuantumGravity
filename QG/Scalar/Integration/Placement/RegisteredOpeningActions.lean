import QG.Scalar.Integration.Placement.RegisteredOpeningColumns

/-! Physical actions on the 8r completion of the signed read and the resulting clock.
Rotation of the late head uses the original cut. -/

noncomputable section

open ContinuousLinearMap Set

namespace QG.Scalar.Integration
open ScalarModel ScalarModel.BH Witness Boson
open Canonical.EmissionCovariance (Data)
open QG.Scalar.Microscopic.PhysicalSecondColumns (reserve)
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources physicalEmbed embedSource_momentum embedSource_sign
  embedSource_mate embedSource_rotation)
open private sourceRead from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSecondColumns

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

/-- Keep the full source of the original two-sided projection, also in
the covariance identities for the reserve part of the second column. -/
theorem registeredReserveActions {c : Constants} {x : Realized c}
    {S : PhysicalSources x} {Q : Op x.H} {j : ℕ}
    (h : Data (x := x) Q) (hr : (S.source (false, j)).space = Q.range) :
    Data (x := x) (reserve (S := S) Q j hr) where
  momentum U hU := by
    let W := (fun k : Space3 => (c.hbar / c.length) • k) ⁻¹' U
    have hW : MeasurableSet W := (measurable_const_smul (c.hbar / c.length)) hU
    have hw : QG.Scalar.Binding.RowMomentum.cut x W = x.F.charge.P (Prod.snd ⁻¹' U) :=
      QG.Scalar.Binding.BindingFirstCopies.momentum_cut_eq x U
    have hc := QG.Scalar.Binding.BindingPhysicalSource.commute_apply (h.momentum U hU)
    rw [← hw] at hc ⊢
    apply show reserve (S := S) Q j hr * QG.Scalar.Binding.RowMomentum.cut x W =
      QG.Scalar.Binding.RowMomentum.cut x W * reserve (S := S) Q j hr from ?_
    apply ContinuousLinearMap.ext
    intro v
    refine Eq.trans ?_ (embedSource_momentum x (false, j) 0 (S.source (false, j)) hW (sourceRead (S := S) Q (false, j) hr v)).symm
    exact congrArg (physicalEmbed S false 0 j) (Subtype.ext (hc v))
  scalar v := by
    refine Eq.trans ?_ (embedSource_sign x (false, j) 0 (S.source (false, j)) (sourceRead (S := S) Q (false, j) hr v)).symm
    exact congrArg (physicalEmbed S false 0 j) (Subtype.ext (h.scalar v))
  mate v := by
    refine Eq.trans ?_ (embedSource_mate x (false, j) 0 (S.source (false, j)) (sourceRead (S := S) Q (false, j) hr v)).symm
    exact congrArg (physicalEmbed S false 0 j) (Subtype.ext (h.mate v))
  rotation R hR v := by
    refine Eq.trans ?_ (embedSource_rotation x (false, j) 0 (S.source (false, j)) R hR (sourceRead (S := S) Q (false, j) hr v)).symm
    exact congrArg (physicalEmbed S false 0 j) (Subtype.ext (h.rotation R hR v))

namespace RegisteredOpeningColumns
variable {c : Constants} {n : ℕ} {C τ : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration n C τ}
    {O : RegisteredOccupiedInputs D} (L : RegisteredOpeningColumns O)
    (P : PrincipalFactors c)

theorem reserveActions (j : ℕ) :
    Data (x := (elementaryInputs c).witness) ((L.clock P).defect j).reserve :=
  registeredReserveActions (S := L.sources) (j := j) (O.covariance j) (L.ranges j)

theorem secondActions
    (admitted : ∀ j, Data (x := (elementaryInputs c).witness) (L.read.column j)) (j : ℕ) :
    Data (x := (elementaryInputs c).witness) ((L.clock P).defect j).second :=
  QG.Scalar.Binding.OccupiedCovariance.second _ (O.covariance j) (admitted j) (L.reserveActions P j)

/-- After choosing the angular spectral measure, only the admitted
read and the two compressed real multipliers require action laws. -/
theorem clockActions
    (admitted : ∀ j, Data (x := (elementaryInputs c).witness) (L.read.column j))
    (cosine : ∀ j, Data (x := (elementaryInputs c).witness)
      ((L.resolution j).bounded (fun t => (Real.cos (L.angle t) : ℂ)) * O.Q j))
    (sine : ∀ j, Data (x := (elementaryInputs c).witness)
      ((L.resolution j).bounded (fun t => (Real.sin (L.angle t) : ℂ)) * O.Q j)) :
    QG.Scalar.Microscopic.PhysicalClockFactor.Actions (L.clock P) where
  second := L.secondActions P admitted
  cosine := cosine
  sine := sine
  occupiedMomentum := O.momentum

end RegisteredOpeningColumns
end QG.Scalar.Integration
