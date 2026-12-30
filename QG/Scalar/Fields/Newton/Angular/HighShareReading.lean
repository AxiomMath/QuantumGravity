import QG.Scalar.Fields.Newton.Readings.HighPhaseLegs
import QG.Scalar.Fields.Newton.Activation.NewtonSoftReadings
import QG.Scalar.Laboratory.Newton.Flow.NewtonFirstLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! First variation limits for the six normalized soft readings. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open Canonical.CellRegion (Profiles scale omega)
open Canonical.RadialDelay
open Canonical.BH.RegularFlow (Phase)
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakHilbert weakPair_self from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private realMultiplier realMultiplier_norm_le realSymbol_measurable realSymbol_bound
  from QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier
open private toLp_norm_sq from QG.Scalar.Geometry.Dirichlet.Plancherel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private abbrev E := ↥freeSpace

private theorem soft_reading_symbol {c : Constants} {M : UpperMesh} (d : Design c M)
    (F : Profiles) (i : ℕ) {L : ℝ} (hL : 0 < L) (t : Fin 6) {k : Space3} (hk : k ≠ 0) :
    newtonEnergyReadingSymbol c L (scale i) (highExteriorReadLeg d F i t.succ.succ) k =
      (L / scale i / c.mass) *
        newtonSoftWeights F (d.windows.stage (scale i)) ((L / scale i)⁻¹ * (c.length * ‖k‖)) k t := by
  let r := scale i
  let j := d.windows.stage r
  have hLeg (ζ : ℝ → ℝ) (l : Space3) :
      newtonActivationLeg c F j r ζ t.succ l =
        legEnergy c l * newtonSoftWeights F j (omega c r l) l t := by
    fin_cases t <;> rfl
  have hω : omega c r (L⁻¹ • k) = (L / r)⁻¹ * (c.length * ‖k‖) := by
    rw [omega, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le, inv_div, div_eq_mul_inv]
    ring
  have hDir : unitDirection (L⁻¹ • k) = unitDirection k := by
    unfold unitDirection
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le, mul_inv, smul_smul]
    congr 1
    rw [mul_comm _ ‖k‖⁻¹, mul_assoc, inv_inv, mul_inv_cancel₀ hL.ne', mul_one]
  have hw (ω : ℝ) : newtonSoftWeights F j ω (L⁻¹ • k) t = newtonSoftWeights F j ω k t := by
    simp only [newtonSoftWeights, hDir]
  rw [newtonEnergyReadingSymbol, newtonPulledWeight, highExteriorReadLeg, Fin.cases_succ, hLeg]
  change L ^ 2 * (legEnergy c (L⁻¹ • k) *
    newtonSoftWeights F j (omega c r (L⁻¹ • k)) (L⁻¹ • k) t / r) / (c.hbar * ‖k‖) = _
  rw [hω, hw, legEnergy, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le]
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hk₀ := norm_pos_iff.mpr hk
  have hħ := c.quantum
  change _ = (L / r / c.mass) * newtonSoftWeights F j ((L / r)⁻¹ * (c.length * ‖k‖)) k t
  generalize newtonSoftWeights F j ((L / r)⁻¹ * (c.length * ‖k‖)) k t = s
  field_simp

private theorem soft_multiplier_fixed {w : ℕ → Space3 → ℝ} {p : ℝ}
    (hw : ∀ n, Measurable (w n)) (hb : ∀ n k, |w n k| ≤ 1)
    (hLim : ∀ᵐ k ∂(volume : Measure Space3), Tendsto (fun n => w n k) atTop (𝓝 p))
    (x : E) : Tendsto (fun n => realMultiplier (hw n) (hb n) x) atTop (𝓝 (p • x)) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  let q := (x : Phase) i
  let y (n : ℕ) := mulPhase (realSymbol_measurable (hw n)) (realSymbol_bound (hb n)) (x : Phase) i
  change Tendsto y atTop (𝓝 (p • q))
  let e (n : ℕ) (k : Space3) := ((w n k : ℂ) - (p : ℂ)) * q k
  have hRep (n : ℕ) : ⇑(y n - p • q) =ᵐ[volume] e n := by
    filter_upwards [Lp.coeFn_sub (y n) (p • q), Lp.coeFn_smul p q,
      mulPhase_ae (realSymbol_measurable (hw n)) (realSymbol_bound (hb n)) (x : Phase) i]
      with k hSub hSmul hM
    rw [hSub, Pi.sub_apply, hM, hSmul, Pi.smul_apply, Complex.real_smul]
    dsimp only [e]
    rw [sub_mul]
  have hSq (n : ℕ) : ‖y n - p • q‖ ^ 2 = ∫ k, ‖e n k‖ ^ 2 := by
    have he : MemLp (e n) 2 volume := (memLp_congr_ae (hRep n)).mp (Lp.memLp (y n - p • q))
    have hEq : y n - p • q = he.toLp (e n) := Lp.ext ((hRep n).trans he.coeFn_toLp.symm)
    rw [hEq, toLp_norm_sq]
  have hInt : Tendsto (fun n => ∫ k, ‖e n k‖ ^ 2) atTop (𝓝 0) := by
    have hDom : Integrable (fun k => (1 + |p|)^2 * ‖q k‖ ^ 2) volume :=
      ((Lp.memLp q).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul _
    have hMeas (n : ℕ) : AEStronglyMeasurable (fun k => ‖e n k‖ ^ 2) volume :=
      ((((realSymbol_measurable (hw n)).aestronglyMeasurable.sub aestronglyMeasurable_const).mul
        (Lp.aestronglyMeasurable q))).norm.pow 2
    have hBound (n : ℕ) (k : Space3) : ‖‖e n k‖ ^ 2‖ ≤ (1 + |p|)^2 * ‖q k‖ ^ 2 := by
      have h₁ : ‖(w n k : ℂ) - (p : ℂ)‖ ≤ 1 + |p| := (norm_sub_le _ _).trans (by
        rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        exact add_le_add (hb n k) le_rfl)
      dsimp only [e]
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) (sq_nonneg _)
    have hZero : ∀ᵐ k ∂volume, Tendsto (fun n => ‖e n k‖ ^ 2) atTop (𝓝 ((fun _ => (0 : ℝ)) k)) := by
      filter_upwards [hLim] with k hk
      have hCast := (Complex.continuous_ofReal.tendsto p).comp hk
      simpa only [e, Function.comp_apply, sub_self, zero_mul, norm_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (((hCast.sub (tendsto_const_nhds (x := (p : ℂ)))).mul
          (tendsto_const_nhds (x := q k))).norm.pow 2)
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall hMeas) (Eventually.of_forall fun n => ae_of_all _ (hBound n)) hDom hZero
  have hNorm := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hInt
  change Tendsto (fun n => Real.sqrt (∫ k, ‖e n k‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) at hNorm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [← hSq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using hNorm

/-- Under the scaled energy and symbol limits, each soft reading and its
physical first derivative have the same scalar multiplier in the limit. -/
theorem high_share_reading {c : Constants} {M : UpperMesh} (d : Design c M) (F : Profiles)
    (i : ℕ → ℕ) {L ρ : ℕ → ℝ} (hL : ∀ n, 0 < L n) (t : Fin 6) {σ p : ℝ}
    (hσ : Tendsto (fun n => L n / scale (i n) * (ρ n)^2) atTop (𝓝 σ))
    (hWeight : ∀ k : Space3, k ≠ 0 → Tendsto (fun n =>
      newtonSoftWeights F (d.windows.stage (scale (i n)))
        ((L n / scale (i n))⁻¹ * (c.length * ‖k‖)) k t) atTop (𝓝 p))
    {u : ℕ → E} {x : E} (hu : Tendsto u atTop (𝓝 x)) :
    NewtonFirstLimit u (fun n z => highPhaseActivation d F (i n) (hL n) t.succ (ρ n • z))
      (σ / c.mass * p * strongFree x) ((σ / c.mass * p) • x) := by
  let r (n : ℕ) := scale (i n)
  let j (n : ℕ) := d.windows.stage (r n)
  let w (n : ℕ) (k : Space3) := newtonSoftWeights F (j n) ((L n / r n)⁻¹ * (c.length * ‖k‖)) k t
  have hw (n : ℕ) := newton_soft_weights_measurable_bound c F (j n) (L n / r n) t
  let B (n : ℕ) := realMultiplier (hw n).1 (hw n).2
  let a (n : ℕ) := L n / r n / c.mass
  let A (n : ℕ) := a n * (ρ n)^2
  let f (n : ℕ) (z : E) := highPhaseActivation d F (i n) (hL n) t.succ (ρ n • z)
  have hr (n : ℕ) : 0 < r n := by unfold r scale; positivity
  let κ (n : ℕ) := max 1 (newtonTaperPrice (j n) / c.mass)
  have hκ (n : ℕ) : 0 ≤ κ n := zero_le_one.trans (le_max_left _ _)
  have hLeg (n : ℕ) := high_exterior_read_legs d F (i n)
  let T (n : ℕ) := newtonEnergyMultiplier (hL n) (hr n) (hκ n)
    ((hLeg n).1 t.succ.succ) ((hLeg n).2 t.succ.succ)
  have hT (n : ℕ) (z : E) : T n z = a n • B n z := by
    apply Subtype.ext
    funext l
    apply Lp.ext
    change ⇑((T n z : Phase) l) =ᵐ[volume] ⇑(a n • ((B n z : Phase) l))
    filter_upwards [newtonEnergyMultiplier_ae (hL n) (hr n) (hκ n)
      ((hLeg n).1 t.succ.succ) ((hLeg n).2 t.succ.succ) z l,
      mulPhase_ae (realSymbol_measurable (hw n).1) (realSymbol_bound (hw n).2) (z : Phase) l,
      Lp.coeFn_smul (a n) ((B n z : Phase) l), Measure.ae_ne (volume : Measure Space3) (0 : Space3)]
      with k hTₖ hBₖ hSmul hk
    rw [hTₖ, hSmul, Pi.smul_apply, Complex.real_smul]
    change ((B n z : Phase) l) k = (w n k : ℂ) * (z : Phase) l k at hBₖ
    rw [hBₖ, soft_reading_symbol d F (i n) (hL n) t hk]
    change ((a n * w n k : ℝ) : ℂ) * (z : Phase) l k = _
    rw [Complex.ofReal_mul, mul_assoc]
  have hF (n : ℕ) (z : E) : f n z = (2 : ℝ)⁻¹ * trialWeakPhasePair (A n • B n z) z := by
    change (2 : ℝ)⁻¹ * trialWeakPhasePair (T n (ρ n • z)) (ρ n • z) = _
    rw [hT, map_smul]
    simp only [map_smul, smul_apply, smul_eq_mul, A]
    ring
  have hDerivative (n : ℕ) : HasFDerivAt (f n) (trialWeakPhasePair (A n • B n (u n))) (u n) := by
    let R := (ρ n) • ContinuousLinearMap.id ℝ E
    have hD := (newtonStrongReading_hasFDerivAt (hL n) (hr n) (hκ n)
      ((hLeg n).1 t.succ.succ) ((hLeg n).2 t.succ.succ) (R (u n))).comp (u n) R.hasFDerivAt
    change HasFDerivAt (f n) ((trialWeakPhasePair (T n (R (u n)))) ∘L R) (u n) at hD
    convert hD using 1
    ext z
    change trialWeakPhasePair (A n • B n (u n)) z =
      trialWeakPhasePair (T n (ρ n • u n)) (ρ n • z)
    rw [hT, map_smul]
    simp only [map_smul, smul_apply, smul_eq_mul, A]
    ring
  have hPoint : ∀ᵐ k ∂(volume : Measure Space3), Tendsto (fun n => w n k) atTop (𝓝 p) :=
    (Measure.ae_ne (volume : Measure Space3) (0 : Space3)).mono hWeight
  have hFixed : Tendsto (fun n => B n x) atTop (𝓝 (p • x)) :=
    soft_multiplier_fixed (fun n => (hw n).1) (fun n => (hw n).2) hPoint x
  have hErr : Tendsto (fun n => B n (u n - x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (tendsto_iff_norm_sub_tendsto_zero.mp hu)
    exact ((B n).le_opNorm _).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (realMultiplier_norm_le (hw n).1 (hw n).2) (norm_nonneg (u n - x)))
  have hMove : Tendsto (fun n => B n (u n)) atTop (𝓝 (p • x)) := by
    simpa only [← map_add, sub_add_cancel, zero_add] using hErr.add hFixed
  have hA : Tendsto A atTop (𝓝 (σ / c.mass)) := by
    simpa only [A, a, r, div_mul_eq_mul_div] using hσ.div_const c.mass
  have hStrong : Tendsto (fun n => A n • B n (u n)) atTop (𝓝 ((σ / c.mass * p) • x)) := by
    simpa only [smul_smul] using hA.smul hMove
  refine ⟨?_, ?_, ?_⟩
  · have hCont : Continuous (fun z : E × E => (2 : ℝ)⁻¹ * trialWeakPhasePair z.1 z.2) :=
      continuous_const.mul ((trialWeakPhasePair.continuous.comp continuous_fst).clm_apply continuous_snd)
    have hLimit := (hCont.tendsto (((σ / c.mass * p) • x), x)).comp (hStrong.prodMk_nhds hu)
    change Tendsto (fun n => (2 : ℝ)⁻¹ * trialWeakPhasePair (A n • B n (u n)) (u n)) atTop
      (𝓝 ((2 : ℝ)⁻¹ * trialWeakPhasePair ((σ / c.mass * p) • x) x)) at hLimit
    have hValue : (2 : ℝ)⁻¹ * trialWeakPhasePair ((σ / c.mass * p) • x) x =
        σ / c.mass * p * strongFree x := by
      simp only [map_smul, smul_apply, smul_eq_mul, weakPair_self, strongFree_weakNorm]
      ring
    rw [hValue] at hLimit
    exact hLimit.congr fun n => (hF n (u n)).symm
  · refine ((weakHilbert.continuous.tendsto _).comp hStrong).congr fun n => ?_
    exact congrArg weakHilbert (newton_gradient_eq (hDerivative n)).symm
  · exact .of_forall fun n => by
      rw [newton_gradient_eq (hDerivative n)]
      exact hDerivative n

end QG.Scalar.Fields
