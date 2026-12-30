import QG.Scalar.Integration.Shapes.RegisteredShapeOpeningComponent
import QG.Scalar.Integration.Shapes.RegisteredShapeContinuedShift

/-! The original opening component preserves spatial shifts of the release. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.ReleasedColumn (ReleaseIndex)
open scoped Classical

namespace QG.Scalar.Integration.RegisteredClockBlocks.LineFlights

open QG.Scalar.Binding.OccupiedResidualSplit (residual)
open QG.Scalar.Microscopic.PhysicalRecoilMomentum (shift)
open RegisteredEmission.ShapeGrid (recoilSections recoilSections_ae sectionOld sectionOld_ae)
open private shift_preserving shift_ae from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalRecoilMomentum
open private precut_apply_shift recoilCentre_sub from QG.Scalar.Integration.Shapes.RegisteredShapeContinuedShift

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

variable {c : Constants} {x : Realized c} {s : Schedule} (P : LineFlights x s)
    (t : IdleLaw.Setting) {μ : Measure Front.Fine} [SFinite μ] [IsSeparable μ]
    (h : P.openingMeasurable t μ) {n : ℕ} (rows : (Dits n).E →ₗᵢ[ℂ] Lp x.H.E 2 μ)

local notation "release" => μ.prod (volume : Measure Four)

/-- Shifting the release centre shifts the corresponding opening
component at the same recoil age. -/
theorem openingComponent_shift (Y : Space3) (u v : Lp x.H.E 2 release)
    (huv : ∀ᵐ p : ReleaseIndex ∂release, v p = u (p.1, p.2.1, p.2.2 - Y))
    (j : Fin n) :
    ∀ᵐ q : Four ∂volume, P.openingComponent t h rows j v q =
      P.openingComponent t h rows j u (q.1, q.2 - Y) := by
  let R := residual x
  let G := (QG.Scalar.Binding.OccupiedEnlargement.travel x t.1).regroup
  let column := P.openingColumn t μ R G h
  let pull (q : Four) := q + (0, -Y)
  have hpull : MeasurePreserving pull (volume : Measure Four) volume := shift_preserving (-Y)
  have column_ae (a : Lp x.H.E 2 release) :
      column a =ᵐ[release] fun p => lineFibre x R G (P.openingGuard t) p (a p) :=
    P.openingColumn_ae t μ R G h a
  have hColumn : ∀ᵐ p : ReleaseIndex ∂release, column v p = column u (p.1, pull p.2) := by
    filter_upwards [column_ae v, ((MeasurePreserving.id μ).prod hpull).quasiMeasurePreserving.ae
      (column_ae u), huv] with p hv hu hp
    have hp' : v p = u (p.1, pull p.2) := by
      simpa only [pull, recoilCentre_sub] using hp
    exact hv.trans ((congrArg (lineFibre x R G (P.openingGuard t) p) hp').trans hu.symm)
  have hLabel : ∀ᵐ q : Four ∂volume, ∀ᵐ l ∂μ, column v (l, q) = column u (l, pull q) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := (volume : Measure Four)) (ν := μ)).quasiMeasurePreserving.ae
        hColumn)
  have hSections : ∀ᵐ q : Four ∂volume,
      recoilSections x.H μ (column v) q = recoilSections x.H μ (column u) (pull q) := by
    filter_upwards [hLabel, recoilSections_ae (column v),
      hpull.quasiMeasurePreserving.ae (recoilSections_ae (column u))] with q hq hv hu
    have hFibre : (fun l => column v (l, q)) =ᵐ[μ] fun l => column u (l, pull q) := hq
    exact Lp.ext (hv.trans (hFibre.trans hu.symm))
  have hOld : P.openingOld t h rows j v = shift (-Y) (P.openingOld t h rows j u) := by
    change sectionOld R rows j (column v) = shift (-Y) (sectionOld R rows j (column u))
    apply Lp.ext
    filter_upwards [sectionOld_ae R rows j (column v),
      hpull.quasiMeasurePreserving.ae (sectionOld_ae R rows j (column u)),
      shift_ae (-Y) (sectionOld R rows j (column u)), hSections] with q hv hu he hq
    exact hv.trans ((congrArg _ hq).trans (hu.symm.trans he.symm))
  have hCut : P.openingComponent t h rows j v = shift (-Y) (P.openingComponent t h rows j u) := by
    simp only [openingComponent, ContinuousLinearMap.comp_apply, openingCut_apply]
    rw [hOld, precut_apply_shift]
  rw [hCut]
  filter_upwards [shift_ae (-Y) (P.openingComponent t h rows j u)] with q hq
  simpa only [recoilCentre_sub] using hq

end QG.Scalar.Integration.RegisteredClockBlocks.LineFlights
