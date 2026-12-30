import QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpectatorSchur
import QG.Scalar.Scattering.Collision.Mixed.MixedSpectatorFibre

/-! The quartic measure used in the profile estimate is the (2,2) member of
the common-total family used by all the collision blocks. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

open private replacePair_boosted from QG.Scalar.Scattering.Collision.Mixed.MixedSpectatorFibre

private theorem lintegral_pairReplacement_eq (n : ℕ) (P : Four)
    {F : SpectatorShells 0 0 n → ℝ≥0∞} (hF : Measurable F) :
    occupationFibreIntegral (0+n) P (fun u => ∫⁻ v, F (u, replacePair u v) ∂phaseTwo) =
      fixedTotalSpectatorIntegral 0 0 n P F := by
  induction n generalizing P with
  | zero =>
    by_cases hP : P ∈ futureCone
    · rw [fixedTotalSpectatorIntegral]
      have hr := measurable_boostedRestPair.comp (measurable_prodMk_left (x := P))
      have hH : Measurable (fun z : Shell 2 × Angle => F (z.1, boostedRestPair P z.2)) :=
        hF.comp (measurable_fst.prodMk (hr.comp measurable_snd))
      have hinner (u : Shell 2) :
          (∫⁻ v, F (u,v) ∂occupationFibreMeasure 0 P) =
            ∫⁻ v, F (u, boostedRestPair P v) ∂phaseTwo := by
        rw [occupationFibreMeasure, ite_eq_left hP]
        have hFu : Measurable (fun v => F (u,v)) := hF.comp (measurable_prodMk_left (x := u))
        exact lintegral_map hFu hr
      simp_rw [hinner]
      rw [lintegral_occupationFibreMeasure 0 P hH.lintegral_prod_right']
      simp only [occupationFibreIntegral, hP, ite_true, replacePair_boosted hP]
    · simp [fixedTotalSpectatorIntegral, occupationFibreIntegral, occupationFibreMeasure, hP]
  | succ n ih =>
    simp only [occupationFibreIntegral, fixedTotalSpectatorIntegral, replacePair_snoc]
    refine lintegral_congr fun k => ?_
    have hFk : Measurable (fun z => F (snocSharedSpectator 0 0 n z k)) :=
      hF.comp ((measurable_snocSharedSpectator 0 0 n).comp (measurable_id.prodMk measurable_const))
    exact ih (P - nullVec k) hFk

theorem fixedTotalSpectatorMeasure_quartic_eq (n : ℕ) (P : Four) :
    fixedTotalSpectatorMeasure 0 0 n P = pairSpectatorFibreMeasure (0+n) P := by
  ext B hB
  let F : SpectatorShells 0 0 n → ℝ≥0∞ := B.indicator 1
  have hF : Measurable F := measurable_one.indicator hB
  rw [← lintegral_indicator_one hB, ← lintegral_indicator_one hB]
  change (∫⁻ z, F z ∂fixedTotalSpectatorMeasure 0 0 n P) = ∫⁻ z, F z ∂pairSpectatorFibreMeasure (0+n) P
  rw [lintegral_fixedTotalSpectatorMeasure 0 0 n P hF]
  unfold pairSpectatorFibreMeasure
  have hZ : Measurable (fun z : Shell (2+(0+n)) × Angle => (z.1, replacePair z.1 z.2)) :=
    measurable_fst.prodMk (measurable_replacePair (0+n))
  rw [lintegral_map hF hZ]
  have hw : Measurable (fun z : Shell (2+(0+n)) × Angle => F (z.1, replacePair z.1 z.2)) := hF.comp hZ
  rw [lintegral_prod _ hw.aemeasurable,
    lintegral_occupationFibreMeasure (0+n) P hw.lintegral_prod_right']
  exact (lintegral_pairReplacement_eq n P hF).symm

theorem spectatorActiveShell_quartic_eq (n : ℕ) :
    spectatorActiveShell 0 n = activePair (n := 0+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext q
    rw [← Fin.snoc_init_self q, spectatorActiveShell_snoc, activePair_snoc, ih]

end QG.Scalar.Scattering
