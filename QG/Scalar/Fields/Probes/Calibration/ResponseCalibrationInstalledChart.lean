import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledMatrix
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Put the outside leg in the eliminated momentum of the scattering conserving chart. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel Recognition FittedCartesianSymmetry
open Canonical.CellFrame (atSpatial)
open private spectatorOutgoing spectatorOutgoing_preserving from
  QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow
open private trialShellSnoc from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianRow
open private atSpatial_eq_snoc from QG.Scalar.Scattering.Reserves.ReserveSpatialFibre

private theorem shellRotate_snoc {n : ℕ} (k : Shell n) (q : Space3) :
    trialShellPerm (finRotate (n+1)).symm (Fin.snoc k q) = Fin.cons q k := by
  funext t
  simp only [trialShellPerm_apply, Fin.snoc_eq_cons_rotate, Equiv.apply_symm_apply]

private theorem incomingOutside_integral (c : Constants) (n : ℕ) (P : Space3)
    (f : Shell (n+2) → ℂ) :
    (∫ z : Shell n × Space3, f (atSpatial c P (Fin.snoc z.1 z.2)) ∂incomingMeasure n) =
      ∫ z : Shell (n+1), f (Fin.cons (c.hbar⁻¹ • P-∑ t, z t) z) := by
  let L (z : Shell (n+1)) := f (atSpatial c P z)
  let σ := (finRotate (n+2)).symm
  let E := trialSpatialFibrePermEquiv c P σ
  have hE := trialSpatialFibrePerm_measurePreserving c P σ
  have hs : MeasurePreserving (trialShellSnoc n) (incomingMeasure n) volume :=
    shell_snoc_volume_preserving n
  change (∫ z, L (trialShellSnoc n z) ∂incomingMeasure n) = _
  rw [hs.integral_comp (trialShellSnoc n).measurableEmbedding L,
    ← hE.integral_comp E.measurableEmbedding L]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change f (atSpatial c P (trialSpatialFibrePerm c P σ z)) = _
    rw [atSpatial_trialSpatialFibrePerm, ← show
      trialShellPerm σ (atSpatial c P z) = (fun t => atSpatial c P z (σ t)) from
        funext (trialShellPerm_apply σ (atSpatial c P z))]
    rw [atSpatial_eq_snoc, shellRotate_snoc]

abbrev ExteriorChart (s q o : ℕ) := (Spectator s q × Shell (o+1)) × Space3

abbrev exteriorChartMeasure (V : Set Space3) (s q o : ℕ) : Measure (ExteriorChart s q o) :=
  ((spectatorMeasure V s q).prod (volume : Measure (Shell (o+1)))).prod volume

private def exteriorChart (c : Constants) (s q o : ℕ) :
    ExteriorChart s q o ≃ᵐ RowOutput s q o :=
  ((MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.refl (Spectator s q)).prodCongr
      ((trialShellSnoc (o+1)).trans (trialShellPerm (finRotate (o+2)).symm)))).trans
    (spectatorOutgoing c (S := Spectator s q) (m := o+1)).symm)

private theorem exteriorChart_preserving (c : Constants) (V : Set Space3) (s q o : ℕ) :
    MeasurePreserving (exteriorChart c s q o) (exteriorChartMeasure V s q o) (rowMeasure c V s q o) := by
  let τ := spectatorMeasure V s q
  let E := spectatorOutgoing c (S := Spectator s q) (m := o+1)
  exact ((spectatorOutgoing_preserving c τ (m := o+1)).symm E).comp
    (((MeasurePreserving.id τ).prod ((trialShellPerm_measurePreserving
      (finRotate (o+2)).symm).comp (shell_snoc_volume_preserving (o+1)))).comp
        (measurePreserving_prodAssoc _ _ _))

private theorem exteriorChart_out (c : Constants) {s q o : ℕ} (y : ExteriorChart s q o) :
    rowOut c (exteriorChart c s q o y) = (y.1.1, Fin.cons y.2 y.1.2) := by
  let E := spectatorOutgoing c (S := Spectator s q) (m := o+1)
  change E (E.symm (_, trialShellPerm (finRotate (o+2)).symm (Fin.snoc y.1.2 y.2))) = _
  rw [E.apply_symm_apply, shellRotate_snoc]

private theorem exteriorChart_total (c : Constants) {s q o : ℕ} (y : ExteriorChart s q o) :
    c.hbar⁻¹ • (exteriorChart c s q o y).1.2 = y.2 + ∑ t, y.1.2 t := by
  have h : (∑ t, (rowOut c (exteriorChart c s q o y)).2 t) =
      c.hbar⁻¹ • (exteriorChart c s q o y).1.2 := by
    change (∑ t, atSpatial c _ _ t) = _
    rw [atSpatial_eq_snoc, Fin.sum_univ_castSucc]
    simp
  rw [exteriorChart_out] at h
  rw [← h, Fin.sum_univ_succ]
  rfl

/-- Each exterior component is an L² representative on the exact
annular carrier with both spectator counts. -/
theorem inputWave_cons_memLp {H : Hilbert} {hbar : ℝ} (F : Fock H hbar) (c : Constants)
    {V : Set Space3} (hV : MeasurableSet V) (s q o : ℕ) (w : H.E) (a : Spins (o+2)) :
    MemLp (fun y : ExteriorChart s q o => inputWave F V w (y.1.1, Fin.cons y.2 y.1.2) a)
      2 (exteriorChartMeasure V s q o) := by
  let μ := (spectatorMeasure V s q).prod (volume : Measure (Shell (o+2)))
  let U := trialAnnularFockChangedLegInput F hV s q (o+2) w
  let u := trialSpinComponentEquiv μ U a
  have hu : MemLp (fun z => inputWave F V w z a) 2 μ :=
    (Lp.memLp u).ae_eq ((trialSpinComponentEquiv_ae_eq μ U a).trans
      ((changedLegInput_ae F hV s q (o+2) w).mono (fun _ h => h a)))
  have hE := (spectatorOutgoing_preserving c (spectatorMeasure V s q) (m := o+1)).comp
    (exteriorChart_preserving c V s q o)
  exact (hu.comp_measurePreserving hE).ae_eq (ae_of_all _ fun y => by
    change inputWave F V w (rowOut c (exteriorChart c s q o y)) a = _
    rw [exteriorChart_out])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- Reindex the literal scattering conserving row to eliminate the outside incoming
momentum. The shift is precisely the incoming sum of the remaining legs minus their
outgoing sum. -/
theorem BandKernel.slice_outsideChart {c : Constants} (x : Realized c) {j : ℕ}
    (P : BandKernel c j) (d s q : ℕ) (v w : x.H.E) :
    ⟪w, P.slice x d (s,q) v⟫_ℂ =
      (trialDividedLadderFactor (2^d) (P.o+2) (P.i+2) s : ℂ) *
      ∫ y : ExteriorChart s q P.o, (∑ a : Spins (P.o+2),
        conj (inputWave x.F (unitBand j) w (y.1.1, Fin.cons y.2 y.1.2) a) *
          ∑ b : Spins (P.i+2), ∫ z : Shell (P.i+1),
            let u := Fin.cons y.2 y.1.2
            let t := Fin.cons (y.2 - ((∑ t, z t) - ∑ t, y.1.2 t)) z
            P.K a b (u,t) * inputWave x.F (unitBand j) v (y.1.1,t) b)
        ∂exteriorChartMeasure (unitBand j) s q P.o := by
  rw [P.slice_cartesianMatrix]
  congr 1
  let E := exteriorChart c s q P.o
  have he := exteriorChart_preserving c (unitBand j) s q P.o
  rw [← he.integral_comp E.measurableEmbedding]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  have ho : rowOut c (E y) = (y.1.1, Fin.cons y.2 y.1.2) := exteriorChart_out c y
  have hSpect : (E y).1.1 = y.1.1 := congrArg Prod.fst ho
  change (∑ a, conj (inputWave x.F (unitBand j) w (rowOut c (E y)) a) *
      ∑ b, ∫ z, P.K a b ((rowOut c (E y)).2, (rowIn c (E y) z).2) *
        inputWave x.F (unitBand j) v (rowIn c (E y) z) b ∂incomingMeasure P.i) = _
  simp_rw [ho]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  let F (t : Shell (P.i+2)) := P.K a b (Fin.cons y.2 y.1.2,t) *
    inputWave x.F (unitBand j) v (y.1.1,t) b
  calc
    _ = ∫ z : Shell (P.i+1),
        F (Fin.cons (c.hbar⁻¹ • (E y).1.2 - ∑ t, z t) z) := by
      rw [← incomingOutside_integral c P.i (E y).1.2 F]
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        have hp : atSpatial c (E y).1.2 (E y).2 = Fin.cons y.2 y.1.2 := congrArg Prod.snd ho
        simp only [F, rowIn, hSpect, hp]
    _ = _ := by
      rw [exteriorChart_total]
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        dsimp only [F]
        rw [show y.2 + (∑ t, y.1.2 t) - (∑ t, z t) =
          y.2 - ((∑ t, z t) - ∑ t, y.1.2 t) by abel]

end QG.Scalar.Scattering.ParticleCalibration
