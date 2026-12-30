import QG.Canonical.BlackHoles.IncidentCalibration
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! The age and centre cutoffs in the canonical released transfer. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.ReleasedColumn
open QG.ScalarModel.BH (Barrier)
open scoped ENNReal Topology

namespace QG.Scalar.Barriers

def transferCut (N : ℕ) : Set ReleaseIndex :=
  {p | |p.2.1| ≤ (N : ℝ) ∧ ‖p.2.2‖ ≤ (N : ℝ)}

theorem measurableSet_transferCut (N : ℕ) : MeasurableSet (transferCut N) := by
  have hNorm : Measurable (fun p : ReleaseIndex => ‖p.2.2‖) :=
    continuous_norm.measurable.comp (measurable_snd.comp measurable_snd)
  exact (measurableSet_le (measurable_fst.comp measurable_snd).abs measurable_const).inter
    (measurableSet_le hNorm measurable_const)

theorem tendsto_eLpNorm_transferCut_sub {H : Hilbert} {ν : Measure ReleaseIndex}
    {g : ReleaseIndex → H.E} (hg : MemLp g 2 ν) :
    Tendsto (fun N => eLpNorm ((transferCut N).indicator g - g) 2 ν) atTop (𝓝 0) := by
  let d (N : ℕ) := (transferCut N).indicator g - g
  have hd (N : ℕ) : MemLp (d N) 2 ν :=
    (hg.indicator (measurableSet_transferCut N).nullMeasurableSet).sub hg
  have hs : (∫⁻ p, ‖g p‖ₑ ^ (2 : ℝ) ∂ν) ≠ ∞ := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hg.aestronglyMeasurable
    change eLpNorm g 2 ν ^ (2 : ℝ) = (∫⁻ p, ‖g p‖ₑ ^ (2 : ℝ) ∂ν) at h
    rw [← h]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hg.ne
  have hInt : Tendsto (fun N => ∫⁻ p, ‖d N p‖ₑ ^ (2 : ℝ) ∂ν) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := ν)]
    refine tendsto_lintegral_of_dominated_convergence' (F := fun N p => ‖d N p‖ₑ ^ (2 : ℝ))
      (‖g ·‖ₑ ^ (2 : ℝ)) ?_ ?_ hs ?_
    · intro N
      exact (hd N).aestronglyMeasurable.enorm.pow_const _
    · intro N
      exact ae_of_all _ fun (p : ReleaseIndex) => by
        by_cases hp : p ∈ transferCut N
        · simp [d, indicator_of_mem hp]
        · simp [d, indicator_of_notMem hp]
    · exact ae_of_all _ fun (p : ReleaseIndex) => by
        obtain ⟨M, hM⟩ := exists_nat_ge (max |p.2.1| ‖p.2.2‖)
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop M] with N hN
        have hMN : (M : ℝ) ≤ N := by exact_mod_cast hN
        have hp : p ∈ transferCut N :=
          ⟨(le_max_left ..).trans (hM.trans hMN), (le_max_right ..).trans (hM.trans hMN)⟩
        simp [d, indicator_of_mem hp]
  have hForm (N : ℕ) :
      eLpNorm (d N) 2 ν = (∫⁻ p, ‖d N p‖ₑ ^ (2 : ℝ) ∂ν) ^ (1/2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
      (hd N).aestronglyMeasurable]
    norm_num
  change Tendsto (fun N => eLpNorm (d N) 2 ν) atTop (𝓝 0)
  simp_rw [hForm]
  have hcomp := (ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).continuousAt.tendsto.comp hInt
  change Tendsto (fun N => (∫⁻ p, ‖d N p‖ₑ ^ (2 : ℝ) ∂ν) ^ (1/2 : ℝ)) atTop
    (𝓝 ((0 : ℝ≥0∞) ^ (1/2 : ℝ))) at hcomp
  rwa [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1/2)] at hcomp

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
variable {F : Barrier} {B : QG.Canonical.BH.System w f J F}

/-- The prescribed pointwise transforms of the compact sections converge
in L² to the value of the installed Fourier isometry on the whole section. -/
theorem releasedFourier_transferCut_limit (a : QG.Canonical.BH.Inputs B) (R : ℝ)
    {g : ReleaseIndex → x.H.E}
    (hg : MemLp g 2 ((a.released.placement R).labelMeasure.prod volume)) :
    let P := a.released.placement R
    let out := a.released.fourier R true (hg.toLp g)
    let tr := fun N => releaseFourier a.released.bump P.shear ((transferCut N).indicator g)
    (∀ N, MemLp (tr N) 2 (P.labelMeasure.prod volume) ∧
      MemLp ((transferCut N).indicator g) 2 (P.labelMeasure.prod volume)) ∧
    Tendsto (fun N => eLpNorm (tr N - ⇑out) 2 (P.labelMeasure.prod volume)) atTop (𝓝 0) := by
  dsimp only
  let P := a.released.placement R
  let gN (N : ℕ) := (transferCut N).indicator g
  let tr (N : ℕ) := releaseFourier a.released.bump P.shear (gN N)
  let out := a.released.fourier R true (hg.toLp g)
  have hN (N : ℕ) : MemLp (gN N) 2 (P.labelMeasure.prod volume) :=
    hg.indicator (measurableSet_transferCut N).nullMeasurableSet
  have hRep (N : ℕ) :
      a.released.fourier R true ((hN N).toLp (gN N)) =ᵐ[P.labelMeasure.prod volume] tr N := by
    apply a.released.fourierCompact
    intro q u X hOutside
    apply indicator_of_notMem
    exact fun hInside => hOutside.elim (not_lt_of_ge hInside.1) (not_lt_of_ge hInside.2)
  have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' gN hN g hg).2
    (tendsto_eLpNorm_transferCut_sub hg)
  have hF := (a.released.fourier R true).continuous.continuousAt.tendsto.comp hLp
  have hT := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
    (fun N => a.released.fourier R true ((hN N).toLp (gN N))) out).1 hF
  refine ⟨fun N => ⟨(Lp.memLp _).ae_eq (hRep N), hN N⟩, ?_⟩
  have hEq (N : ℕ) : eLpNorm (⇑(a.released.fourier R true ((hN N).toLp (gN N))) - ⇑out) 2
      (P.labelMeasure.prod volume) = eLpNorm (tr N - ⇑out) 2 (P.labelMeasure.prod volume) :=
    eLpNorm_congr_ae ((hRep N).sub EventuallyEq.rfl)
  exact hT.congr hEq

end QG.Scalar.Barriers
