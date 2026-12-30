import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalHilbert
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLowerEdgeProfiles
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Strong convergence of the lower-edge taper multipliers on fixed inputs. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open private trialLocalInputTaper from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalHilbert
open private toLp_norm_sq from QG.Scalar.Geometry.Dirichlet.Plancherel
open private trialLength_pos trialOmega_continuous from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor

set_option autoImplicit false
set_option synthInstance.maxSize 2048

/-- Uniformly bounded symbols that tend to one almost everywhere converge
strongly as multipliers on physical Lebesgue L². -/
theorem newton_waveL2Multiplier_tendsto_one {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {m : ι → Space3 → ℂ} (hm : ∀ i, Measurable (m i))
    (hb : ∀ i k, ‖m i k‖ ≤ 1)
    (hlim : ∀ᵐ k ∂(volume : Measure Space3), Tendsto (fun i => m i k) l (𝓝 1))
    (p : Lp ℂ 2 (volume : Measure Space3)) :
    Tendsto (fun i => waveL2Multiplier (hm i) (hb i) p) l (𝓝 p) := by
  let d (i : ι) (k : Space3) := (m i k - 1) * p k
  let A (i : ι) := waveL2Multiplier (hm i) (hb i) p
  have hRep (i : ι) : ⇑(A i - p) =ᵐ[volume] d i := by
    filter_upwards [Lp.coeFn_sub (A i) p, waveL2Multiplier_ae (hm i) (hb i) p] with k hk hA
    rw [hk]
    change A i k - p k = _
    dsimp only [d]
    rw [hA, sub_mul, one_mul]
  have hSq (i : ι) : ‖A i - p‖ ^ 2 = ∫ k, ‖d i k‖ ^ 2 := by
    have hd : MemLp (d i) 2 volume := (memLp_congr_ae (hRep i)).mp (Lp.memLp (A i - p))
    have he : A i - p = hd.toLp (d i) := Lp.ext ((hRep i).trans hd.coeFn_toLp.symm)
    rw [he, toLp_norm_sq]
  have hI : Tendsto (fun i => ∫ k, ‖d i k‖ ^ 2) l (𝓝 0) := by
    have hp := Lp.aestronglyMeasurable p
    have hSqInt : Integrable (fun k => 4 * ‖p k‖ ^ 2) volume :=
      ((Lp.memLp p).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul 4
    have hMeas (i : ι) : AEStronglyMeasurable (fun k => ‖d i k‖ ^ 2) volume :=
      (((hm i).aestronglyMeasurable.sub aestronglyMeasurable_const).mul hp).norm.pow 2
    have hBound (i : ι) (k : Space3) : ‖‖d i k‖ ^ 2‖ ≤ 4 * ‖p k‖ ^ 2 := by
      have hm₁ : ‖m i k - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hb i k])
      dsimp only [d]
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) hm₁ 2).trans_eq (by norm_num))
        (sq_nonneg _)
    have hZero : ∀ᵐ k ∂volume, Tendsto (fun i => ‖d i k‖ ^ 2) l (𝓝 ((fun _ => (0 : ℝ)) k)) := by
      filter_upwards [hlim] with k hk
      simpa only [d, sub_self, zero_mul, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (((hk.sub (tendsto_const_nhds (x := (1 : ℂ)))).mul
          (tendsto_const_nhds (x := p k))).norm.pow 2)
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall hMeas) (Eventually.of_forall fun i => ae_of_all _ (hBound i)) hSqInt hZero
  have hNorm := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hI
  change Tendsto (fun i => Real.sqrt (∫ k, ‖d i k‖ ^ 2)) l (𝓝 (Real.sqrt 0)) at hNorm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [← hSq, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using hNorm

/-- The real cutoff used at the incoming leg is a special case of bounded
multiplication on L². -/
theorem newton_input_taper_tendsto_one {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {θ : ι → Space3 → ℝ} (hθ : ∀ i, Measurable (θ i)) (hθ₁ : ∀ i k, θ i k ∈ Icc 0 1)
    (hlim : ∀ᵐ k ∂(volume : Measure Space3), Tendsto (fun i => θ i k) l (𝓝 1))
    (p : Lp ℂ 2 (volume : Measure Space3)) :
    Tendsto (fun i => trialLocalInputTaper (hθ i) (hθ₁ i) p) l (𝓝 p) := by
  apply newton_waveL2Multiplier_tendsto_one
  filter_upwards [hlim] with k hk
  change Tendsto (Complex.ofReal ∘ fun i => θ i k) l (𝓝 (1 : ℂ))
  rw [← Complex.ofReal_one]
  exact (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hk

private theorem omega_one_pos (c : Constants) {k : Space3} (hk : k ≠ 0) : 0 < omega c 1 k := by
  rw [omega, one_mul]
  exact mul_pos (trialLength_pos (c := c)) (norm_pos_iff.mpr hk)

private theorem stagePower_tendsto_atTop : Tendsto (fun j : ℕ => (j : ℝ) ^ 4) atTop atTop :=
  (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop

private theorem bandPower_tendsto_atTop :
    Tendsto (fun j : ℕ => (j : ℝ) ^ (3 / 4 : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : 0 < (3 / 4 : ℝ))).comp tendsto_natCast_atTop_atTop

/-- At any nonzero momentum the incoming lower-edge profile is eventually
on its unit plateau. -/
theorem newton_lower_edge_taper_tendsto (c : Constants) (F : Profiles) {q : ℝ}
    (hq : 1 ≤ q) {k : Space3} (hk : k ≠ 0) :
    Tendsto (fun j : ℕ => trialThetaAtLowerEdge F j q (omega c 1 k)) atTop (𝓝 1) := by
  let w := omega c 1 k
  have hw : 0 < w := omega_one_pos c hk
  have hq₀ := zero_lt_one.trans_le hq
  have hLower : Tendsto (fun j : ℕ => w * Real.exp ((j : ℝ) ^ 4) / q) atTop atTop :=
    (tendsto_div_const_atTop_of_pos hq₀).mpr ((Real.tendsto_exp_atTop.comp stagePower_tendsto_atTop).const_mul_atTop hw)
  have hUpper : Tendsto (fun j : ℕ => 8 * (j : ℝ) ^ (3 / 4 : ℝ)) atTop atTop :=
    bandPower_tendsto_atTop.const_mul_atTop (by norm_num)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hLower.eventually_ge_atTop (2 : ℝ), hUpper.eventually_ge_atTop (max 1 (Real.log (max 1 w)))]
    with j hLo hHi
  have hb : 0 < 8 * (j : ℝ) ^ (3 / 4 : ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans hHi)
  have hu : (Real.log (max 1 w) - 8 * (j : ℝ) ^ (3 / 4 : ℝ)) /
      (8 * (j : ℝ) ^ (3 / 4 : ℝ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((le_max_right _ _).trans hHi)) hb.le
  change 1 = trialThetaAtLowerEdge F j q w
  rw [trialThetaAtLowerEdge, F.stepUpper _ hLo, one_mul, trialUpperEdge, bandScale, Real.log_exp,
    F.turnLower _ hu, Real.cos_zero]

/-- At any nonzero momentum the outgoing lower-edge profile is eventually
on its unit plateau. -/
theorem newton_prime_lower_edge_taper_tendsto (c : Constants) {q : ℝ}
    (hq : 1 ≤ q) {k : Space3} (hk : k ≠ 0) :
    Tendsto (fun j : ℕ => trialPrimeThetaAtLowerEdge j q (omega c 1 k)) atTop (𝓝 1) := by
  let w := omega c 1 k
  have hw : 0 < w := omega_one_pos c hk
  have hq₀ := zero_lt_one.trans_le hq
  have hLower : Tendsto (fun j : ℕ => q * Real.exp (-((j : ℝ) ^ 4))) atTop (𝓝 0) := by
    have hExp : Tendsto (fun j : ℕ => Real.exp (-((j : ℝ) ^ 4))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp stagePower_tendsto_atTop)
    simpa only [mul_zero] using hExp.const_mul q
  have hUpper : Tendsto (fun j : ℕ => bandScale j ^ 16) atTop atTop :=
    (tendsto_pow_atTop (by decide : 16 ≠ 0)).comp (Real.tendsto_exp_atTop.comp bandPower_tendsto_atTop)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hLower.eventually (eventually_lt_nhds hw), hUpper.eventually_ge_atTop w] with j hLo hHi
  exact (trialPrimeThetaAtLowerEdge_core j hq₀ ⟨hLo.le, hHi⟩).symm

/-- The incoming lower-edge multiplier converges on each fixed L² input. -/
theorem newton_lower_edge_input_taper_tendsto (c : Constants) (F : Profiles) {q : ℝ}
    (hq : 1 ≤ q) (p : Lp ℂ 2 (volume : Measure Space3)) :
    Tendsto (fun j : ℕ => trialLocalInputTaper
      (((trialThetaAtLowerEdge_continuous F j q).comp (trialOmega_continuous (c := c))).measurable)
      (fun k => trialThetaAtLowerEdge_range F j q (omega c 1 k)) p) atTop (𝓝 p) := by
  apply newton_input_taper_tendsto_one
  filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
  exact newton_lower_edge_taper_tendsto c F hq hk

/-- The outgoing lower-edge multiplier converges on each fixed L² input. -/
theorem newton_prime_lower_edge_input_taper_tendsto (c : Constants) {q : ℝ}
    (hq : 1 ≤ q) (p : Lp ℂ 2 (volume : Measure Space3)) :
    Tendsto (fun j : ℕ => trialLocalInputTaper
      (((trialPrimeThetaAtLowerEdge_continuous j q).comp (trialOmega_continuous (c := c))).measurable)
      (fun k => trialPrimeThetaAtLowerEdge_range j q (omega c 1 k)) p) atTop (𝓝 p) := by
  apply newton_input_taper_tendsto_one
  filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
  exact newton_prime_lower_edge_taper_tendsto c hq hk

end QG.Scalar.Fields
