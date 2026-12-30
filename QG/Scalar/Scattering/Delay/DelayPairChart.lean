import QG.Scalar.Scattering.Radial.OccupationSpectralDisintegration
import QG.Scalar.Scattering.LateTime.Groups.LogMassOscillation
import QG.Scalar.Scattering.PhaseSpace.PairTripleConservation
import Mathlib

/-! At almost every spatial total, the boosted log-mass coordinates cover
Cartesian first momenta with the exact pair Jacobian. -/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Canonical.LogMass

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

open private lintegral_pairPolar_cut from QG.Scalar.Scattering.PhaseSpace.PairDisintegration
open private pairTimelike_massShell from QG.Scalar.Scattering.PhaseSpace.PairTripleConservation

local instance delayPairChartPhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- Ordered Cartesian pair as a function of its total and first momentum. -/
def delayCartesianPair (P k : Space3) : Shell 2 := ![k, P - k]

private theorem measurable_delayCartesianPair :
    Measurable (Function.uncurry delayCartesianPair) := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact measurable_snd
  · exact measurable_fst.sub measurable_snd

/-- For almost every spatial total the timelike pair chart is conull in the
first Cartesian momentum. -/
theorem ae_delayCartesianPair_timelike : ∀ᵐ P : Space3 ∂volume,
    ∀ᵐ k : Space3 ∂volume, delayCartesianPair P k ∈ pairTimelike := by
  have hF : Measurable (pairTimelikeᶜ.indicator (fun _ : Shell 2 => (1 : ℝ≥0∞))) :=
    measurable_const.indicator measurableSet_pairTimelike.compl
  have hzero := lintegral_pair_spatial_total hF
  rw [lintegral_indicator measurableSet_pairTimelike.compl, lintegral_const] at hzero
  have hnull : volume (pairTimelikeᶜ : Set (Shell 2)) = 0 := by
    exact ae_iff.mp (by simpa only [occupationFirstPairTimelike_zero] using
      (ae_occupationFirstPairTimelike 0))
  rw [Measure.restrict_apply_univ, hnull, mul_zero] at hzero
  have hint : Measurable (fun P : Space3 => ∫⁻ k : Space3,
      pairTimelikeᶜ.indicator (fun _ : Shell 2 => (1 : ℝ≥0∞)) (delayCartesianPair P k)) :=
    (hF.comp measurable_delayCartesianPair).lintegral_prod_right'
  have hz := (lintegral_eq_zero_iff hint).mp hzero.symm
  filter_upwards [hz] with P hP
  let U := (delayCartesianPair P) ⁻¹' pairTimelikeᶜ
  have hU : MeasurableSet U := measurableSet_pairTimelike.compl.preimage
    (show Measurable (delayCartesianPair P) from
      measurable_delayCartesianPair.comp (measurable_const.prodMk measurable_id))
  change (∫⁻ k : Space3, U.indicator (fun _ => (1 : ℝ≥0∞)) k) = 0 at hP
  rw [lintegral_indicator hU, lintegral_const, one_mul, Measure.restrict_apply_univ] at hP
  exact ae_iff.mpr hP

private theorem lintegral_delayPair_timelike (P : Space3) {F : Shell 2 → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ k in {k | delayCartesianPair P k ∈ pairTimelike},
      ENNReal.ofReal ((2 * Real.pi)^4 * onShell (delayCartesianPair P k)) *
        F (delayCartesianPair P k)) =
      ∫⁻ E in Ioi ‖P‖, ∫⁻ a : Angle, F (boostedRestPair (E, P) a) ∂phaseTwo := by
  let G := fun p : Shell 2 => ENNReal.ofReal ((2 * Real.pi)^4 * onShell p) * F p
  have hG : Measurable G := by
    refine (ENNReal.measurable_ofReal.comp ?_).mul hF
    unfold onShell legMeasure
    fun_prop
  let k (a : Angle) (E : ℝ) :=
    ENNReal.ofReal ((32 * Real.pi ^ 2)⁻¹ * pairAngularDensity (E, P) a) *
      F (pairAtTotal (E, P) a)
  have hP : Measurable (delayCartesianPair P) :=
    measurable_delayCartesianPair.comp (measurable_const.prodMk measurable_id)
  have hk : Measurable (Function.uncurry k) := by
    have hargs : Measurable (fun z : Angle × ℝ => ((z.2, P), z.1)) :=
      (measurable_snd.prodMk measurable_const).prodMk measurable_fst
    have hD : Measurable (fun z : Angle × ℝ => pairAngularDensity (z.2, P) z.1) :=
      measurable_pairAngularDensity.comp hargs
    have hW : Measurable (fun z : Angle × ℝ =>
        ENNReal.ofReal ((32 * Real.pi ^ 2)⁻¹ * pairAngularDensity (z.2, P) z.1)) :=
      ENNReal.measurable_ofReal.comp (hD.const_mul (32 * Real.pi ^ 2)⁻¹)
    have hQ : Measurable (fun z : Angle × ℝ => pairAtTotal (z.2, P) z.1) :=
      @Measurable.comp (Angle × ℝ) (Four × Angle) (Shell 2) _ _ _
        (fun z : Four × Angle => pairAtTotal z.1 z.2) (fun z : Angle × ℝ => ((z.2, P), z.1))
        measurable_pairAtTotal hargs
    exact hW.mul (hF.comp hQ)
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  change (∫⁻ k in (delayCartesianPair P) ⁻¹' pairTimelike, G (delayCartesianPair P k)) = _
  rw [← lintegral_indicator (hP measurableSet_pairTimelike)]
  change (∫⁻ k : Space3, ((pairTimelike.indicator G) ∘ delayCartesianPair P) k) = _
  rw [lintegral_momentum_polar ((hG.indicator measurableSet_pairTimelike).comp hP)]
  calc
    _ = ∫⁻ a : Angle, ∫⁻ E in Ioi ‖P‖, k a E ∂volume ∂solid := by
      refine lintegral_congr fun a => ?_
      exact (lintegral_pairPolar_cut F P a).trans (lintegral_pair_radial P a F)
    _ = ∫⁻ E in Ioi ‖P‖, ∫⁻ a : Angle, k a E ∂solid :=
      lintegral_lintegral_swap (μ := solid) (ν := volume.restrict (Ioi ‖P‖)) hk.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := ‖P‖))] with E hE
      rw [← lintegral_pairAtTotal_eq_boostedRestPair (E, P) hE hF, phaseTwo,
        lintegral_smul_measure]
      change _ = ENNReal.ofReal (32 * Real.pi ^ 2)⁻¹ * _
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun a => ?_
      unfold k boostAngleDensity pairAngularDensity
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity)), mul_assoc]

/-- Cartesian first-leg density in the fixed-total boosted log-mass chart. -/
def delayPairJacobian (ϑ : Cutoff) (P : Space3) (z : Angle × ℝ) : ℝ :=
  energyJacobian ϑ P z.2 /
    ((2 * Real.pi)^4 * onShell (boostedRestPair (momentumAt ϑ P z.2) z.1))

/-- First momentum on a boosted pair fibre. -/
def delayFirstMomentum (ϑ : Cutoff) (P : Space3) (z : Angle × ℝ) : Space3 :=
  boostedRestPair (momentumAt ϑ P z.2) z.1 0

private theorem measurable_delayMomentumAt (ϑ : Cutoff) :
    Measurable (fun z : Space3 × (Angle × ℝ) => momentumAt ϑ z.1 z.2.2) := by
  have hm : Measurable (massAt ϑ) :=
    measurable_const.mul Real.continuous_exp.measurable
  have h1 : Measurable
      (fun z : Space3 × (Angle × ℝ) => ‖z.1‖ ^ 2 + massAt ϑ z.2.2 ^ 2) :=
    (measurable_fst.norm.pow_const 2).add ((hm.comp measurable_snd.snd).pow_const 2)
  exact (Real.continuous_sqrt.measurable.comp h1).prodMk measurable_fst

private theorem measurable_delayRestPair (ϑ : Cutoff) :
    Measurable (fun z : Space3 × (Angle × ℝ) =>
      boostedRestPair (momentumAt ϑ z.1 z.2.2) z.2.1) :=
  @Measurable.comp (Space3 × (Angle × ℝ)) (Four × Angle) (Shell 2) _ _ _
    (fun z : Four × Angle => boostedRestPair z.1 z.2)
    (fun z : Space3 × (Angle × ℝ) => (momentumAt ϑ z.1 z.2.2, z.2.1))
    measurable_boostedRestPair ((measurable_delayMomentumAt ϑ).prodMk measurable_snd.fst)

theorem measurable_delayFirstMomentum (ϑ : Cutoff) :
    Measurable (fun z : Space3 × (Angle × ℝ) => delayFirstMomentum ϑ z.1 z.2) :=
  (measurable_pi_apply (0 : Fin 2)).comp (measurable_delayRestPair ϑ)

theorem delayPairJacobian_pos (ϑ : Cutoff) (P : Space3) (z : Angle × ℝ) :
    0 < delayPairJacobian ϑ P z := by
  unfold delayPairJacobian
  exact div_pos (energyJacobian_pos ϑ P z.2)
    (mul_pos (pow_pos (mul_pos (by norm_num) Real.pi_pos) 4)
      (onShell_pos (massShell_boostedRestPair (momentumAt ϑ P z.2)
        (momentumAt_future ϑ P z.2) z.1)))

theorem measurable_delayPairJacobian (ϑ : Cutoff) :
    Measurable (fun z : Space3 × (Angle × ℝ) => delayPairJacobian ϑ z.1 z.2) := by
  have h := measurable_delayMomentumAt ϑ
  have hm : Measurable (massAt ϑ) :=
    measurable_const.mul Real.continuous_exp.measurable
  have hj : Measurable (fun z : Space3 × (Angle × ℝ) => energyJacobian ϑ z.1 z.2.2) :=
    ((hm.comp measurable_snd.snd).pow_const 2).div h.fst
  have hw : Measurable (onShell (n := 2)) := by
    unfold onShell legMeasure
    fun_prop
  exact hj.div (measurable_const.mul (hw.comp (measurable_delayRestPair ϑ)))

theorem delayPairChart_measurable (ϑ : Cutoff) (P : Space3) :
    Measurable (delayFirstMomentum ϑ P) ∧
      Measurable (fun z : Angle × ℝ => ENNReal.ofReal (delayPairJacobian ϑ P z)) := by
  let T : Angle × ℝ → Space3 × (Angle × ℝ) := fun z => (P, z)
  have hT : Measurable T := measurable_const.prodMk measurable_id
  constructor
  · change Measurable ((fun z : Space3 × (Angle × ℝ) =>
      delayFirstMomentum ϑ z.1 z.2) ∘ T)
    exact (measurable_delayFirstMomentum ϑ).comp hT
  · apply ENNReal.measurable_ofReal.comp
    change Measurable ((fun z : Space3 × (Angle × ℝ) =>
      delayPairJacobian ϑ z.1 z.2) ∘ T)
    exact (measurable_delayPairJacobian ϑ).comp hT

private def delayShellWeight (p : Shell 2) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * Real.pi)^4 * onShell p)

private theorem measurable_delayShellWeight : Measurable delayShellWeight := by
  unfold delayShellWeight onShell legMeasure
  fun_prop

private theorem delayShellWeight_pos {p : Shell 2} (hp : massShell p) :
    0 < (2 * Real.pi)^4 * onShell p :=
  mul_pos (by positivity) (onShell_pos hp)

private theorem lintegral_delayFirstMomentum (ϑ : Cutoff) (P : Space3)
    (hP : ∀ᵐ k : Space3 ∂volume, delayCartesianPair P k ∈ pairTimelike)
    {F : Space3 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ k : Space3, F k) =
      ∫⁻ z : Angle × ℝ, ENNReal.ofReal (delayPairJacobian ϑ P z) * F (delayFirstMomentum ϑ P z)
        ∂phaseTwo.prod volume := by
  obtain ⟨hp, hJ⟩ := delayPairChart_measurable ϑ P
  let U := (delayCartesianPair P) ⁻¹' pairTimelike
  have hU : volume.restrict U = (volume : Measure Space3) :=
    Measure.restrict_eq_self_of_ae_mem hP
  let G (p : Shell 2) := (delayShellWeight p)⁻¹ * F (p 0)
  have hF0 : Measurable (fun p : Shell 2 => F (p 0)) := hF.comp (measurable_pi_apply (0 : Fin 2))
  have hG : Measurable G := measurable_delayShellWeight.inv.mul hF0
  let K (E : ℝ) := ∫⁻ a : Angle, G (boostedRestPair (E, P) a) ∂phaseTwo
  have hM : Measurable (fun z : Angle × ℝ =>
      ENNReal.ofReal (delayPairJacobian ϑ P z) * F (delayFirstMomentum ϑ P z)) := hJ.mul (hF.comp hp)
  calc
    _ = ∫⁻ k in U, delayShellWeight (delayCartesianPair P k) * G (delayCartesianPair P k) := by
      rw [hU]
      apply lintegral_congr_ae
      filter_upwards [hP] with k hk
      have hw : delayShellWeight (delayCartesianPair P k) ≠ 0 :=
        ENNReal.ofReal_ne_zero_iff.mpr (delayShellWeight_pos (pairTimelike_massShell hk))
      have htop : delayShellWeight (delayCartesianPair P k) ≠ ∞ := ENNReal.ofReal_ne_top
      change F k = delayShellWeight (delayCartesianPair P k) *
        ((delayShellWeight (delayCartesianPair P k))⁻¹ * F k)
      rw [← mul_assoc, ENNReal.mul_inv_cancel hw htop, one_mul]
    _ = ∫⁻ E in Ioi ‖P‖, K E := lintegral_delayPair_timelike P hG
    _ = ∫⁻ y : ℝ, ENNReal.ofReal (energyJacobian ϑ P y) * K (momentumAt ϑ P y).1 :=
      lintegral_momentumAt_energy ϑ P K
    _ = _ := by
      rw [lintegral_prod_symm' _ hM]
      refine lintegral_congr fun y => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun a => ?_
      let q := boostedRestPair (momentumAt ϑ P y) a
      have hq : massShell q :=
        massShell_boostedRestPair (momentumAt ϑ P y) (momentumAt_future ϑ P y) a
      have hw : 0 < (2 * Real.pi)^4 * onShell q := delayShellWeight_pos hq
      change ENNReal.ofReal (energyJacobian ϑ P y) * ((delayShellWeight q)⁻¹ * F (q 0)) =
        ENNReal.ofReal (energyJacobian ϑ P y / ((2 * Real.pi)^4 * onShell q)) * F (q 0)
      unfold delayShellWeight
      rw [ENNReal.ofReal_div_of_pos hw, div_eq_mul_inv, mul_assoc]

theorem delayFirstMomentum_preserving (ϑ : Cutoff) (P : Space3)
    (hP : ∀ᵐ k : Space3 ∂volume, delayCartesianPair P k ∈ pairTimelike) :
    MeasurePreserving (delayFirstMomentum ϑ P)
      ((phaseTwo.prod (volume : Measure ℝ)).withDensity
        (fun z : Angle × ℝ => ENNReal.ofReal (delayPairJacobian ϑ P z)))
      (volume : Measure Space3) := by
  obtain ⟨hp, hJ⟩ := delayPairChart_measurable ϑ P
  refine ⟨hp, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  rw [lintegral_map hF hp]
  exact (lintegral_withDensity_eq_lintegral_mul (phaseTwo.prod (volume : Measure ℝ))
    hJ (hF.comp hp)).trans (lintegral_delayFirstMomentum ϑ P hP hF).symm


end QG.Scalar.Scattering
