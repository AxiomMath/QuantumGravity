import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedChart
/-! The physical test of the actual marked wave in the common collar. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson
open scoped Classical

namespace QG.Scalar.Laboratory

open QG.Canonical.ReserveFibre (symmetrization)
open QG.Scalar.Binding.MovingBlockSymmetrization (assemble)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (PositionSector chart read test exterior)
open QG.Scalar.Binding.PressureFillingClosedTensorRead (physicalMemMomentumClosure_allScreened)
open QG.Scalar.Microscopic (visitSectors)
open private momentumSector momentumClosure from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOccupationLocalization
open private append_ae from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateOrderedAppend
open private sectorRep from QG.Boson.Completion
open private ambient_eq ambientWave_rep sectorRep_smul from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison

private theorem oneDateSector_rep {c : Constants} (x : Realized c) (n : ℕ) (v : x.H.E) :
    sectorRep (momentumSector (visitSectors x) n v) =ᵐ[volume] x.F.wave n v :=
  ambientWave_rep _ ((visitSectors x).valid n v).1

private theorem oneDateSymmetrize_congr {n : ℕ} {f g : Sector n}
    (h : f =ᵐ[volume] g) : symmetrize f =ᵐ[volume] symmetrize g := by
  filter_upwards [ae_all_iff.mpr fun π : Equiv.Perm (Fin n) =>
    (shell_perm_preserving π).quasiMeasurePreserving.ae h] with k hk
  funext σ
  unfold symmetrize
  congr 1
  exact Finset.sum_congr rfl fun π _ => congrFun (hk π) (σ ∘ π)

private theorem oneDateMomentum_mem {c : Constants} (x : Realized c) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (n : ℕ) (v : x.H.E) : momentumSector (visitSectors x) n v ∈ momentumClosure hℓ n :=
  physicalMemMomentumClosure_allScreened x hℓ n v

/-- The exact assembled Fock wave reads as the assembled position wave of
its two occupied inputs at one chart length. -/
theorem oneDateMarked_read {c : Constants} (x : Realized c) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {n : ℕ} (u marker w : x.H.E)
    (hw : x.F.wave (n+3) w =ᵐ[volume] assemble (n := n) (h := 0) (l := 3)
      (addSlot (x.F.wave n u) (x.F.wave 3 marker))) :
    read x hℓ (n+3) w = (symmetrization n 0 3 : ℂ) •
      oneDatePositionSymmetrize (n+3) (oneDateAppend (read x hℓ n u) (read x hℓ 3 marker)) := by
  let u₀ := momentumSector (visitSectors x) n u
  let v₀ := momentumSector (visitSectors x) 3 marker
  let p₀ := oneDateAppend u₀ v₀
  let s := oneDatePositionSymmetrize (n+3) p₀
  let z := (symmetrization n 0 3 : ℂ)
  have hp : sectorRep p₀ =ᵐ[volume] addSlot (x.F.wave n u) (x.F.wave 3 marker) :=
    (oneDateAppend_rep _ _).trans (append_ae (oneDateSector_rep x n u) (oneDateSector_rep x 3 marker))
  have hs := (oneDatePositionSymmetrize_rep p₀).trans (oneDateSymmetrize_congr hp)
  have hzs : sectorRep (z • s) =ᵐ[volume] x.F.wave (n+3) w :=
    (sectorRep_smul z s).trans ((hs.const_smul z).trans hw.symm)
  have hPacked := ambient_eq ((oneDateSector_rep x (n+3) w).trans hzs.symm)
  have hu := oneDateMomentum_mem x hℓ n u
  have hv := oneDateMomentum_mem x hℓ 3 marker
  have hP := oneDateAppend_mem_momentumClosure hℓ hu hv
  change chart hℓ (n+3) (momentumSector (visitSectors x) (n+3) w) =
    z • oneDatePositionSymmetrize (n+3) (oneDateAppend (chart hℓ n u₀) (chart hℓ 3 v₀))
  rw [hPacked]
  change chart hℓ (n+3) (z • oneDatePositionSymmetrize (n+3) p₀) = _
  rw [map_smul, oneDateChart_symmetrize hℓ hP, oneDateChart_append hℓ hu hv]

/-- The common sharp exterior bound for the literal registered marked
coefficient, uniform over every coherent filling input. -/
theorem oneDateMarked_test {c : Constants} (x : Realized c) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (r : ℝ) {n : ℕ} (u marker w : x.H.E)
    (hw : x.F.wave (n+3) w =ᵐ[volume] assemble (n := n) (h := 0) (l := 3)
      (addSlot (x.F.wave n u) (x.F.wave 3 marker))) :
    ‖test x hℓ r (n+3) w‖ ≤ symmetrization n 0 3 *
      (‖test x hℓ r n u‖ * ‖read x hℓ 3 marker‖ + ‖read x hℓ n u‖ * ‖test x hℓ r 3 marker‖) := by
  change ‖exterior r (n+3) (read x hℓ (n+3) w)‖ ≤ _
  rw [oneDateMarked_read x hℓ u marker w hw]
  exact oneDateMarkedPosition_exterior r (read x hℓ n u) (read x hℓ 3 marker)

end QG.Scalar.Laboratory
