import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialPlanckReading
import QG.Scalar.Fields.Newton.Activation.NewtonExteriorValue

/-! Both physical exterior factors, with the strong guard and
the original measured taper, on all affine finite-energy lines. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open private softLambda softGamma softAngle softDenominator softDenominator_spec
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier

private theorem physicalProfile_smooth (c : Constants) (a : ℝ) (n : ℕ) :
    ContDiff ℝ n (movingOrderedWaitTaylorMassProfile c a) := by
  refine contDiff_iff_contDiffAt.mpr fun e => ?_
  by_cases he : e / c.mass = 0
  · have hlim : Continuous (fun t : ℝ => t/c.mass/a) := by fun_prop
    have hz : movingOrderedWaitTaylorMassProfile c a =ᶠ[𝓝 e] fun _ => 0 := by
      filter_upwards [hlim.continuousAt.eventually (gt_mem_nhds
        (show e/c.mass/a < 1/2 by rw [he,zero_div]; norm_num))] with t ht
      have hcut : AnnularFrame.chi (t/c.mass/a) = 0 := by
        by_contra h
        exact lt_asymm ht (AnnularFrame.chi_support (subset_tsupport _ h)).1
      rw [movingOrderedWaitTaylorMassProfile,hcut,zero_div]
    exact contDiffAt_const.congr_of_eventuallyEq hz
  · exact ((AnnularFrame.chi_smooth n).comp
      ((contDiff_id.div_const c.mass).div_const a)).contDiffAt.div
        (contDiff_id.div_const c.mass).contDiffAt he

private theorem trialPlanckActivation {a : ℝ} (ha : 0 < a) (ε : ℝ)
    {x : ℝ → Fin 7 → ℝ} {n : ℕ} (hx : ∀ i, ContDiff ℝ n (fun t => x t i))
    (hpos : ∀ t, 0 ≤ x t 2) :
    ContDiff ℝ n (fun t => newtonActivationSymbol a ε (x t)) := by
  have hstrong : ContDiff ℝ n (fun t => movingOrderedWait_strongProfile (x t 0 / a)) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((((hx 0).div_const a).sub contDiff_const).div_const 39))
  have hlambda : ContDiff ℝ n (fun t => softLambda a (x t 1)) :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul (hx 1)).div_const a).sub contDiff_const)
  have hdef := ((hx 2).pow 2).sub ((((hx 4).pow 2).add ((hx 5).pow 2)).add ((hx 6).pow 2))
  have hgamma : ContDiff ℝ n (fun t =>
        softGamma ((x t 2 ^ 2 - (x t 4 ^ 2 + x t 5 ^ 2 + x t 6 ^ 2))/ε)) :=
    Real.smoothTransition.contDiff.comp (((hdef.div_const ε).div_const 2).sub contDiff_const)
  have hden : ContDiff ℝ n (fun t => softDenominator a (x t 2)) :=
    (hx 2).add (contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul (hx 2)).div_const a).sub contDiff_const))))
  have hfrac := (hx 3).div hden (fun t =>
    ((show 0 < a/32 by positivity).trans_le
      ((le_max_right _ _).trans (softDenominator_spec ha (hpos t)).1)).ne')
  have hsin : ContDiff ℝ n (fun t => Real.sin (softAngle (x t 3 / softDenominator a (x t 2)))) :=
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul hfrac).sub contDiff_const))).sin
  exact ((hstrong.mul hlambda).mul hgamma).mul hsin

set_option maxHeartbeats 900000 in
/-- The exterior is smooth across the edge of the mass support and
across both angular cutoffs. The full power-four taper is present. -/
theorem trialPlanckExterior {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a : ℝ} {m : ℕ} (d : Design c M) (A : CellRegion.Data x d.windows a m)
    (i n : ℕ) {L : ℝ} (hL : 0 < L) {f g : Amp}
    (hf : Amplitude (toEnergy c f)) (hg : Amplitude (toEnergy c g)) :
    ContDiff ℝ n (fun t : ℝ => newtonGramValue d A (f + t • g) L i) := by
  let r := scale i
  let j := d.windows.stage r
  let ζ := trialOrderedExteriorTaper d.windows i
  let w := newtonActivationLeg c A.profiles j r ζ
  have hr : 0 < r := pow_pos (by norm_num : (0:ℝ) < 2) i
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have ht (t : ℝ) : Amplitude (toEnergy c (f + t • g)) := by
    rw [trialPlanckEnergyLine]
    exact amplitude_add hf (line_valid hg t)
  have hE : ContDiff ℝ n (fun t : ℝ => L/r * normAmp (toEnergy c (f + t • g))^2) := by
    simp_rw [← newton_reading_energy (ht _) hL r]
    exact trialPlanckReading n hf hg hL hr zero_le_one (by fun_prop)
      (fun k => by rw [one_mul, abs_of_nonneg (mul_nonneg c.quantum.le (norm_nonneg k))])
  have hζ := newton_taper_price j
  have hv (l : Fin 7) :
      ContDiff ℝ n (fun t : ℝ => newtonReading (f + t • g) L r (w l)) :=
    trialPlanckReading n hf hg hL hr (div_nonneg (zero_le_one.trans hζ.1) hm.le)
      (newtonActivationLeg_measurable c A.profiles j r
        (trialOrderedExteriorTaper_measurable d.windows i) l)
      (abs_newtonActivationLeg_le c A.profiles j r hζ.1 hζ.2 l)
  refine ((physicalProfile_smooth c a n).comp hE).mul
    (trialPlanckActivation A.a_pos (A.profiles.epsilon j)
      (x := fun t l => newtonReading (f + t • g) L r (w l)) hv ?_)
  exact fun t => newton_reading_nonneg _ _ hr (newtonActivationLeg_two_nonneg c A.profiles j r ζ)

end QG.Scalar.Scattering
