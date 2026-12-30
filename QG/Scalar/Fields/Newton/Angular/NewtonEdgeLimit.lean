import QG.Scalar.Fields.Newton.Angular.NewtonDensityLimit
import QG.Scalar.Fields.Newton.Angular.NewtonEdgeDensity
import QG.Scalar.Fields.Newton.Activation.NewtonIntensityLimit
import QG.Scalar.Fields.Newton.Angular.NewtonStrongScreen

/-! Removing both Fourier tapers, the translated window, the bias and the Taylor cutoff
on one convergent sequence of incident strong phases. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakHilbert from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private positionBump_abs_le_one edgeTaper_measurable edgePrimeTaper_measurable
  edgeTaper_zero from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8192

private theorem edge_parameters (a : ℝ) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) :
    Tendsto (fun n => j n ^ 4 - 2) atTop atTop ∧
    Tendsto (fun n => trialOrderedStageBeta a (j n)) atTop (𝓝 0) := by
  constructor
  · apply tendsto_atTop.2
    intro k
    filter_upwards [hj.eventually_ge_atTop (k+2)] with n hn
    have h := Nat.le_self_pow (by decide : 4 ≠ 0) (j n)
    omega
  · have h : Tendsto (fun n => (j n : ℝ) / 2) atTop atTop :=
      (tendsto_div_const_atTop_of_pos (by norm_num : (0:ℝ) < 2)).mpr
        (tendsto_natCast_atTop_atTop.comp hj)
    have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)
    simpa only [trialOrderedStageBeta, Function.comp_apply, neg_div, mul_zero] using
      he.const_mul (Real.sqrt a)

private theorem free_eq_norm (x : ↥freeSpace) : ‖weakHilbert x‖ ^ 2 = strongFree x := by
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

set_option maxHeartbeats 1900000 in
/-- The leading center mass is the physical remainder times the square of the
physical free energy. The radius is independent of the edge and the sequence. -/
theorem newton_edge_limit (c : Constants) :
    ∃ r > (0:ℝ), ∀ (F : Profiles) (a : ℝ) {q : ℝ} (hq : 1 ≤ q)
      (j : ℕ → ℕ) (hj : ∀ n, 3 ≤ j n) (A : ℕ → ℝ) (hA : ∀ n, 1 ≤ A n),
      Tendsto j atTop atTop → Tendsto A atTop atTop →
      ∀ {u : ℕ → ↥freeSpace} {x : ↥freeSpace}, ‖x‖ < r → Tendsto u atTop (𝓝 x) →
      Tendsto (fun n => trialEinsteinCenterMass
        (newtonEdgeOperators c F (j n) (hj n) hq (A n) (zero_lt_one.trans_le (hA n)))
        c (j n ^ 4 - 2) (trialOrderedStageBeta a (j n)) (u n)) atTop
          (𝓝 (strongFree x ^ 2 * trialEinsteinPhysicalRemainder c x)) := by
  obtain ⟨s,hs,hLimit⟩ := newton_density_limit c
  obtain ⟨r,C,hr,_,hBound⟩ := newton_edge_density c
  obtain ⟨B,_,hB⟩ := newton_bump_bound
  refine ⟨min s r, lt_min hs hr, ?_⟩
  intro F a q hq j hj A hA hjt hAt u x hx hu
  let L n := newtonEdgeOperators c F (j n) (hj n) hq (A n) (zero_lt_one.trans_le (hA n))
  let θ (n : ℕ) (k : Space3) := trialThetaAtLowerEdge F (j n) q (omega c 1 k)
  let θ' (n : ℕ) (k : Space3) := trialPrimeThetaAtLowerEdge (j n) q (omega c 1 k)
  have hθ (n : ℕ) : Measurable (θ n) := edgeTaper_measurable c F (j n)
  have hθ' (n : ℕ) : Measurable (θ' n) := edgePrimeTaper_measurable c (j n)
  have hθ₁ (n : ℕ) (k : Space3) := trialThetaAtLowerEdge_range F (j n) q (omega c 1 k)
  have hθ'₁ (n : ℕ) (k : Space3) := trialPrimeThetaAtLowerEdge_range (j n) q (omega c 1 k)
  have hθt : ∀ᵐ k ∂(volume : Measure Space3), Tendsto (fun n => θ n k) atTop (𝓝 1) := by
    filter_upwards [Measure.ae_ne volume (0 : Space3)] with k hk
    exact (newton_lower_edge_taper_tendsto c F hq hk).comp hjt
  have hθ't : ∀ᵐ k ∂(volume : Measure Space3), Tendsto (fun n => θ' n k) atTop (𝓝 1) := by
    filter_upwards [Measure.ae_ne volume (0 : Space3)] with k hk
    exact (newton_prime_lower_edge_taper_tendsto c hq hk).comp hjt
  have hLoc (b : Space3) : Tendsto (fun n => (L n).localize b (u n)) atTop (𝓝 x) := by
    apply newton_strong_screen A hA hAt b θ θ' hθ (fun n => taper_abs (hθ₁ n))
      hθ' (fun n => taper_abs (hθ'₁ n)) hθt hθ't hu
    intro n
    exact trialEinsteinInstalledLocalizer_eq (L n)
      (((trialPositionBump_contDiff 0).continuous.comp (continuous_id.const_smul (A n)⁻¹)).measurable)
      (fun k => positionBump_abs_le_one ((A n)⁻¹ • k))
      (trialPositionBump_scaled_integrable _ (zero_lt_one.trans_le (hA n)))
      (hθ n) (hθ₁ n) (edgeTaper_zero c F _ (hj n) hq) (hθ' n) (hθ'₁ n)
      b (hB _ (hA n) b) (u n)
  let w n := trialEinsteinTaperedPosition (hθ n) (taper_abs (hθ₁ n)) (weakHilbert (u n))
  obtain ⟨w₀,hwt,hw₀⟩ := newton_tapered_position_tendsto θ hθ (fun n => taper_abs (hθ₁ n))
    hθt ((weakHilbert.continuous.tendsto _).comp hu)
  let d (n : ℕ) (b : Space3) := trialEinsteinDensity c (j n ^ 4 - 2)
    (trialOrderedStageBeta a (j n)) ((L n).localize b (u n))
  obtain ⟨hN,hβ⟩ := edge_parameters a hjt
  have hd : ∀ᶠ n in atTop, Continuous (d n) ∧ ∀ b, |d n b| ≤ C := by
    filter_upwards [hu.norm.eventually_lt_const (lt_min_iff.mp hx).2,
      hβ.eventually_lt_const hr] with n hn hb
    exact hBound F (j n) (hj n) hq _ (zero_lt_one.trans_le (hA n)) (hA n)
      _ _ (u n) (by unfold trialOrderedStageBeta; positivity) hb.le hn.le
  have hI := newton_intensity_limit w w₀ d hwt
    (hd.mono fun _ h => h.1.aestronglyMeasurable)
    (hd.mono fun _ h => ae_of_all _ h.2)
    (ae_of_all _ fun b => hLimit _ _ _ (lt_min_iff.mp hx).1 (hLoc b) hN hβ)
  rw [hw₀, free_eq_norm, ← mul_assoc, ← pow_two] at hI
  refine hI.congr fun n => integral_congr_ae ?_
  filter_upwards [trialEinsteinTaperedPosition_ae (L n) (hθ n)
    (taper_abs (hθ₁ n)) (edgeTaper_zero c F _ (hj n) hq) (u n)] with b hb
  change ‖w n b‖ ^ 2 * d n b = ‖(L n).wave b (u n)‖ ^ 2 * d n b
  exact congrArg (fun v => ‖v‖ ^ 2 * d n b) hb

end QG.Scalar.Fields
