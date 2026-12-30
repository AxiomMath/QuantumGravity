import QG.Scalar.Fields.Transfers.MovingDistinguishedPhysicalTransfer
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianRow

/-! Fixed-total dispersion with one genuine incoming soft coordinate
and the exact translated distinguished hard coordinate. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering Canonical.LogMass
open private trialShellSnoc from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianRow

private abbrev DistinguishedResidual (l : ℕ) := Spins 1 × (Spins (l+1) × Shell l)

private def distinguishedResidualMeasure (l : ℕ) : Measure (DistinguishedResidual l) :=
  Measure.count.prod (Measure.count.prod volume)

private instance distinguishedResidual_sFinite (l : ℕ) :
    SigmaFinite (distinguishedResidualMeasure l) := by
  unfold distinguishedResidualMeasure
  infer_instance

private def distinguishedSplitSoft (l : ℕ) :
    DistinguishedResidual l × Space3 ≃ᵐ MovingDistinguishedActive (l+1) :=
  (MeasurableEquiv.prodAssoc).trans <|
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Spins 1))
      ((MeasurableEquiv.prodAssoc).trans <|
        MeasurableEquiv.prodComm.trans
          ((trialShellSnoc l).prodCongr (MeasurableEquiv.refl (Spins (l+1))))))

private theorem distinguishedSplitSoft_preserving (l : ℕ) :
    MeasurePreserving (distinguishedSplitSoft l) ((distinguishedResidualMeasure l).prod volume)
      (movingDistinguishedActiveMeasure (l+1)) := by
  let H : Measure (Spins 1) := Measure.count
  let S : Measure (Spins (l+1)) := Measure.count
  let A : Measure (Shell l) := volume
  let P : Measure Space3 := volume
  let : SigmaFinite H := inferInstanceAs (SigmaFinite (Measure.count : Measure (Spins 1)))
  let : SigmaFinite S := inferInstanceAs (SigmaFinite (Measure.count : Measure (Spins (l+1))))
  let : SigmaFinite A := inferInstanceAs (SigmaFinite (volume : Measure (Shell l)))
  let : SigmaFinite P := inferInstanceAs (SigmaFinite (volume : Measure Space3))
  exact (MeasurePreserving.id H).prod
    (((shell_snoc_volume_preserving l).prod (MeasurePreserving.id S)).comp
      (Measure.measurePreserving_swap.comp (measurePreserving_prodAssoc S A P))) |>.comp
        (measurePreserving_prodAssoc H (S.prod A) P)

private theorem distinguishedSplitSoft_apply (l : ℕ)
    (z : DistinguishedResidual l × Space3) :
    distinguishedSplitSoft l z = (z.1.1,(Fin.snoc z.1.2.2 z.2,z.1.2.1)) := rfl

/-- On one exact outgoing midpoint fibre, an integrable incoming
amplitude disperses for both signs. The additional soft coordinates
and the full spectator energy only add a fixed frequency on each
two-leg fibre. -/
theorem movingDistinguished_fibreDecay {d l n : ℕ} (ϑ : Cutoff)
    (p : MovingDistinguishedActive d × (Space3 × Modes n))
    {f : MovingDistinguishedActive (l+1) → ℂ}
    (hf : Integrable f (movingDistinguishedActiveMeasure (l+1))) :
    Tendsto (fun t : ℝ => ∫ a, cis (-(t * movingDistinguishedEndEnergy 1
        (movingDistinguishedIncoming (p,a)))) * f a ∂movingDistinguishedActiveMeasure (l+1))
      (cocompact ℝ) (𝓝 0) := by
  let J := distinguishedSplitSoft l
  have hJ := distinguishedSplitSoft_preserving l
  let μ := distinguishedResidualMeasure l
  let g := f ∘ J
  have hg : Integrable g (μ.prod volume) := hJ.integrable_comp_of_integrable hf
  let P (_z : DistinguishedResidual l) := p.2.1 + ∑ i : Fin d, p.1.2.1 i
  let P' (z : DistinguishedResidual l) := P z - ∑ i : Fin l, z.2.2 i
  let ω (z : DistinguishedResidual l) := (∑ i : Fin l, ‖z.2.2 i‖) + ∑ j : Fin n, ‖p.2.2.1 j‖
  have hmP : Measurable P' := measurable_const.sub (Finset.measurable_sum _ fun i _ =>
    (measurable_pi_apply i).comp measurable_snd.snd)
  have hmω : Measurable ω := (Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp measurable_snd.snd).norm).add measurable_const
  let g₀ := hg.aestronglyMeasurable.mk g
  have hg₀ : Integrable g₀ (μ.prod volume) := hg.congr hg.aestronglyMeasurable.ae_eq_mk
  refine (tendsto_spatialFibre_oscillation ϑ μ hmP hmω
    hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable hg₀).congr fun t => ?_
  rw [← hJ.integral_comp' (fun a => cis (-(t * movingDistinguishedEndEnergy 1
    (movingDistinguishedIncoming (p,a)))) * f a)]
  apply integral_congr_ae
  filter_upwards [hg.aestronglyMeasurable.ae_eq_mk] with z hz
  change g z = g₀ z at hz
  change _ * g₀ z = _
  rw [← hz]
  change cis (-(t * (ω z.1 + (‖z.2‖ + ‖P' z.1 - z.2‖)))) * f (J z) =
    cis (-(t * movingDistinguishedEndEnergy 1 (movingDistinguishedIncoming (p,J z)))) * f (J z)
  congr 3
  rw [show J z = _ from distinguishedSplitSoft_apply l z]
  simp only [movingDistinguishedEndEnergy, movingDistinguishedIncoming,
    movingDistinguishedPhysicalTransfer, div_one, one_smul, one_mul, movingDistinguishedSoftRadius,
    Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, ω, P', P]
  rw [show p.2.1 + ((∑ i : Fin d, p.1.2.1 i) - ((∑ i : Fin l, z.1.2.2 i) + z.2)) =
    p.2.1 + (∑ i : Fin d, p.1.2.1 i) - (∑ i : Fin l, z.1.2.2 i) - z.2 by abel]
  ring

end QG.Scalar.Fields
