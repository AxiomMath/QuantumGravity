import QG.Scalar.Integration.Splitting.RegisteredSpeciesSpectators
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionMeasuredAdjoint
import QG.Scalar.Scattering.Transport.FieldRadialAction

/-! Field phases and adjoints in the original labelled spectator fibres. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Boson.Removal Fields Scattering
open ScalarConversion (spectatorFibres)
open private spectatorFibres_ae from QG.Scalar.Integration.Splitting.RegisteredSpeciesSpectators
open private collisionCompLpL_adjoint collisionFubini_adjoint from
  QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionMeasuredAdjoint

set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem appendSpectator_measurable {a n : ℕ} (w : Shell n) :
    Measurable (fun z : Modes a => Fin.append z.1 w) := by
  have h := ((join_preserving a n).measurable.comp
    (measurable_id.prodMk (measurable_const (a := (w, ScalarConversion.scalarSpin n))))).fst
  exact h

/-- The signed field phase on the active legs with spectator momenta fixed. -/
def groupActivePhase (c : Constants) {a n : ℕ} (w : Shell n)
    (π : SignedPhasePartition (a+n)) (t : ℝ) :
    Lp ℂ 2 (dm a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dm a) :=
  fieldPacketPhase (dm a) c (appendSpectator_measurable w) π t

theorem groupActivePhase_ae (c : Constants) {a n : ℕ} (w : Shell n)
    (π : SignedPhasePartition (a+n)) (t : ℝ) (u : Lp ℂ 2 (dm a)) :
    ⇑(groupActivePhase c w π t u) =ᵐ[dm a]
      fun p => signedPhaseFactor c π t (Fin.append p.1 w) * u p :=
  fieldPacketPhase_ae (dm a) c (appendSpectator_measurable w) π t u

/-- The full signed field phase restricts to the active phase on almost every
labelled spectator fibre, with all original spin labels unchanged. -/
theorem groupSpectator_phase (c : Constants) {a n : ℕ}
    (π : SignedPhasePartition (a+n)) (t : ℝ) (u : Lp ℂ 2 (dm (a+n))) :
    ∀ᵐ z ∂dm n,
      spectatorFibres a n (fieldPacketPhase (dm (a+n)) c measurable_fst π t u) z =
        groupActivePhase c z.1 π t (spectatorFibres a n u z) := by
  let v := fieldPacketPhase (dm (a+n)) c measurable_fst π t u
  have hJoin := (join_preserving a n).comp (Measure.measurePreserving_swap (μ := dm n) (ν := dm a))
  have hPhase := Measure.ae_ae_of_ae_prod (hJoin.quasiMeasurePreserving.ae
    (fieldPacketPhase_ae (dm (a+n)) c measurable_fst π t u))
  filter_upwards [spectatorFibres_ae (d := a) (n := n) v,
    spectatorFibres_ae (d := a) (n := n) u, hPhase] with z hv hu hπ
  apply Lp.ext
  filter_upwards [hv, hu, hπ, groupActivePhase_ae c z.1 π t (spectatorFibres a n u z)]
    with p hp hq hPhase' hActive
  rw [hp, hActive, hq]
  exact hPhase'

/-- An operator with a fixed bounded active row on the spectator fibres has
the adjoint row on the same fibres, with the two active occupations reversed. -/
theorem groupSpectator_adjoint {a b n : ℕ}
    (A : Lp ℂ 2 (dm a) →L[ℂ] Lp ℂ 2 (dm b))
    (T : Lp ℂ 2 (dm (a+n)) →L[ℂ] Lp ℂ 2 (dm (b+n)))
    (hT : ∀ u, ∀ᵐ z ∂dm n, spectatorFibres b n (T u) z = A (spectatorFibres a n u z))
    (u : Lp ℂ 2 (dm (b+n))) :
    ∀ᵐ z ∂dm n, spectatorFibres a n (T.adjoint u) z = A.adjoint (spectatorFibres b n u z) := by
  let J := spectatorFibres a n
  let K := spectatorFibres b n
  have hFibre (v : Lp ℂ 2 (dm (a+n))) : K (T v) = A.compLpL 2 (dm n) (J v) := by
    apply Lp.ext
    filter_upwards [hT v, A.coeFn_compLpL (J v)] with z hz hw
    exact hz.trans hw.symm
  have hLift : T = K.symm.toLinearIsometry.toContinuousLinearMap.comp
      ((A.compLpL 2 (dm n)).comp J.toLinearIsometry.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro v
    change T v = K.symm (A.compLpL 2 (dm n) (J v))
    rw [← hFibre, K.symm_apply_apply]
  have hAdj : T.adjoint = J.symm.toLinearIsometry.toContinuousLinearMap.comp
      ((A.adjoint.compLpL 2 (dm n)).comp K.toLinearIsometry.toContinuousLinearMap) := by
    rw [hLift, collisionFubini_adjoint, collisionCompLpL_adjoint]
  have hRead : J (T.adjoint u) = A.adjoint.compLpL 2 (dm n) (K u) := by
    rw [hAdj]
    exact J.apply_symm_apply _
  change ∀ᵐ z ∂dm n, J (T.adjoint u) z = A.adjoint (K u z)
  rw [hRead]
  exact A.adjoint.coeFn_compLpL (K u)


end QG.Scalar.Integration.RegisteredSplitting
