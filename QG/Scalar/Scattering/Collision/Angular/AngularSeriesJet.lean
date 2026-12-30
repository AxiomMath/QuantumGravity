import QG.Scalar.Scattering.Collision.Angular.AngularPowerJetDerivative
import QG.Scalar.Scattering.Collision.Generators.DuhamelSmoothStrongLimit
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornL2
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Logarithmic jets of the literal weighted angular series in the measured product space. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private bornWeighted_memLp from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornL2
open private norm_physicalMixedDeflectionWeight_le
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedDeflectionWeight
open private norm_duhamel_taylor_sub_le from QG.Scalar.Scattering.Collision.Generators.DuhamelJetStrongLimit
open private angularSeries_majorant_hasSum from QG.Scalar.Scattering.Collision.Angular.Series

local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

local instance : IsFiniteMeasure angularPhase := by
  unfold angularPhase
  infer_instance

/-- Entry jets, common weighted bounds, and the actual weighted-series representative. -/
structure AngularSeriesJet (s : Set ℝ) (J : ℕ → ℝ → AngularKernel)
    (F : ℝ → Lp ℂ 2 (angularPhase.prod angularPhase)) : Prop where
  hDeriv : ∀ k x, x ∈ s → ∀ v u i j,
    HasDerivAt (fun y => J k y v u i j) (J (k+1) x v u i j) x
  hMeas : ∀ k x, x ∈ s → ∀ i j, Measurable (fun z : Angle × Angle => J k x z.1 z.2 i j)
  hSup : ∀ k, ∃ E : ℝ → ℝ, Continuous E ∧ ∀ x ∈ s, ∀ v u i j, ‖J k x v u i j‖ ≤ E x
  hUniform : ∀ k, ∃ S ≥ (0 : ℝ), ∀ x ∈ s, ∀ i ≤ k, ∃ R, AngularEntryControl (J i x) R S S
  value : ∀ x ∈ s, ⇑(F x) =ᵐ[angularPhase.prod angularPhase]
    fun z => physicalMixedDeflectionWeight z * angularSeries (J 0 x) z.1.1 z.2.1 z.1.2 z.2.2

private abbrev angularSeriesMeasure := angularPhase.prod angularPhase
private abbrev AngularSeriesL2 := Lp ℂ 2 angularSeriesMeasure

variable {s : Set ℝ} {J K : ℕ → ℝ → AngularKernel}
  {F G : ℝ → Lp ℂ 2 (angularPhase.prod angularPhase)}

private def weightedJetValue (A : AngularKernel) (z : AngularIndex × AngularIndex) : ℂ :=
  physicalMixedDeflectionWeight z * (Complex.I * A z.1.1 z.2.1 z.1.2 z.2.2)

private theorem norm_weightedJetValue (A : AngularKernel) (z : AngularIndex × AngularIndex) :
    ‖weightedJetValue A z‖ = (1 - ⟪z.1.1.val, z.2.1.val⟫_ℝ) *
      ‖A z.1.1 z.2.1 z.1.2 z.2.2‖ := by
  simp only [weightedJetValue, physicalMixedDeflectionWeight, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (angularWeight_bounds z.1.1 z.2.1).1, Complex.norm_I, one_mul]

private theorem powerJet_memLp (h : AngularSeriesJet s J F)
    (n k : ℕ) (x : ℝ) (hx : x ∈ s) :
    MemLp (weightedJetValue (angularPowerJet (fun l => J l x) n k)) 2 angularSeriesMeasure := by
  obtain ⟨S, hS, hJ⟩ := h.hUniform k
  exact bornWeighted_memLp _ (measurable_angularPowerJet _ n k (fun l _ => h.hMeas l x hx))
    (angularPowerJet_control hS (hJ x hx) n).2

private def powerJetLp (h : AngularSeriesJet s J F) (n k : ℕ) (x : ℝ) : AngularSeriesL2 := by
  classical
  exact if hx : x ∈ s then (powerJet_memLp h n k x hx).toLp _ else 0

private theorem coe_powerJetLp (h : AngularSeriesJet s J F) (n k : ℕ) {x : ℝ} (hx : x ∈ s) :
    ⇑(powerJetLp h n k x) =ᵐ[angularSeriesMeasure]
      weightedJetValue (angularPowerJet (fun l => J l x) n k) := by
  rw [powerJetLp, dite_eq_left hx]
  exact MemLp.coeFn_toLp _

private theorem hasDerivAt_powerJetLp (h : AngularSeriesJet s J F) (hs : IsOpen s)
    (n k : ℕ) (x : ℝ) (hx : x ∈ s) :
    HasDerivAt (powerJetLp h n k) (powerJetLp h n (k+1) x) x := by
  obtain ⟨hDeriv, _, hSup⟩ := angularPowerJet_family hs J h.hDeriv h.hMeas h.hSup n
  obtain ⟨E, hEc, hE⟩ := hSup (k+1+1)
  let C := max 0 (E x + 1)
  have hC : 0 ≤ C := le_max_left _ _
  have hNear : ∀ᶠ y in 𝓝 x, E y < E x + 1 :=
    hEc.continuousAt.eventually_lt continuousAt_const (lt_add_one _)
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (inter_mem (hs.mem_nhds hx) hNear)
  let f (j : ℕ) (y : ℝ) (z : AngularIndex × AngularIndex) :=
    weightedJetValue (angularPowerJet (fun l => J l y) n j) z
  have hEntry (j : ℕ) (y : ℝ) (hy : y ∈ s) (z : AngularIndex × AngularIndex) :
      HasDerivAt (fun t => f j t z) (f (j+1) y z) y := by
    exact ((hDeriv j y hy z.1.1 z.2.1 z.1.2 z.2.2).const_mul Complex.I).const_mul _
  have hTaylor (y : ℝ) (hy : y ∈ Metric.ball x r) :
      ‖powerJetLp h n k y - powerJetLp h n k x - (y-x) • powerJetLp h n (k+1) x‖ ≤
        mixedAngularNormFactor * (2 * C * ‖y-x‖^2) := by
    have hSeg : uIcc x y ⊆ Metric.ball x r := by
      intro t ht
      rw [Metric.mem_ball, Real.dist_eq] at hy ⊢
      exact (abs_sub_left_of_mem_uIcc ht).trans_lt hy
    unfold mixedAngularNormFactor
    apply Lp.norm_le_of_ae_bound (by positivity : 0 ≤ 2 * C * ‖y-x‖^2)
    filter_upwards [Lp.coeFn_sub (powerJetLp h n k y - powerJetLp h n k x)
        ((y-x) • powerJetLp h n (k+1) x),
      Lp.coeFn_sub (powerJetLp h n k y) (powerJetLp h n k x),
      Lp.coeFn_smul (y-x) (powerJetLp h n (k+1) x),
      coe_powerJetLp h n k (hBall hy).1, coe_powerJetLp h n k hx,
      coe_powerJetLp h n (k+1) hx] with z h₁ h₂ h₃ hyz hxz hdz
    simp only [h₁, h₂, h₃, Pi.sub_apply, Pi.smul_apply, hyz, hxz, hdz]
    apply norm_duhamel_taylor_sub_le (show 0 ≤ 2 * C by positivity)
      (fun t ht => hEntry k t (hBall (hSeg ht)).1 z)
      (fun t ht => hEntry (k+1) t (hBall (hSeg ht)).1 z)
    intro t ht
    have htz := hBall (hSeg ht)
    simp only [f, weightedJetValue, norm_mul, Complex.norm_I, one_mul]
    exact mul_le_mul (norm_physicalMixedDeflectionWeight_le z)
      ((hE t htz.1 _ _ _ _).trans (htz.2.le.trans (le_max_right _ _)))
      (norm_nonneg _) (by norm_num)
  have hLim : Tendsto (fun y : ℝ => mixedAngularNormFactor * (2 * C * ‖y-x‖)) (𝓝 x) (𝓝 0) := by
    have hc : ContinuousAt (fun y : ℝ => mixedAngularNormFactor * (2 * C * ‖y-x‖)) x := by
      fun_prop
    simpa only [sub_self, norm_zero, mul_zero] using hc.tendsto
  rw [hasDerivAt_iff_tendsto]
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ hLim
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  refine (mul_le_mul_of_nonneg_left (hTaylor y hy) (inv_nonneg.mpr (norm_nonneg _))).trans_eq ?_
  by_cases hzero : ‖y-x‖ = 0
  · simp [hzero]
  · field_simp

private def seriesCoefficient (n : ℕ) : ℂ := Complex.I ^ n / (n+1).factorial

private theorem norm_seriesCoefficient (n : ℕ) :
    ‖seriesCoefficient n‖ = ((n+1).factorial : ℝ)⁻¹ := by
  simp [seriesCoefficient, norm_pow, one_div]

private def angularSeriesTerm (h : AngularSeriesJet s J F) (n k : ℕ) (x : ℝ) : AngularSeriesL2 :=
  seriesCoefficient n • powerJetLp h n k x

private theorem coe_angularSeriesTerm (h : AngularSeriesJet s J F) (n k : ℕ)
    {x : ℝ} (hx : x ∈ s) :
    ⇑(angularSeriesTerm h n k x) =ᵐ[angularSeriesMeasure]
      fun z => seriesCoefficient n * weightedJetValue (angularPowerJet (fun l => J l x) n k) z := by
  filter_upwards [Lp.coeFn_smul (seriesCoefficient n) (powerJetLp h n k x),
    coe_powerJetLp h n k hx] with z hz hw
  simp [angularSeriesTerm, hz, hw]

private def angularSeriesPrice (k : ℕ) (S D : ℝ) (n : ℕ) : ℝ :=
  (mixedAngularNormFactor * D) * ((72 * (2:ℝ)^k * S)^n / n.factorial)

private theorem angularSeriesPrice_hasSum (k : ℕ) (S D : ℝ) :
    HasSum (angularSeriesPrice k S D)
      ((mixedAngularNormFactor * D) * Real.exp (72 * (2:ℝ)^k * S)) :=
  angularSeries_majorant_hasSum _ _

private theorem seriesCoefficient_mul_bound (n k : ℕ) {S D B : ℝ}
    (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hB : B ≤ mixedAngularNormFactor * (D * (72 * (2:ℝ)^k * S)^n)) :
    ‖seriesCoefficient n‖ * B ≤ angularSeriesPrice k S D n := by
  rw [norm_seriesCoefficient, inv_mul_eq_div]
  unfold angularSeriesPrice
  rw [← mul_div_assoc, mul_assoc]
  have hFactor := mixedAngularNormFactor_nonneg
  exact div_le_div₀ (by positivity) hB (by positivity)
    (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))

private theorem norm_angularSeriesTerm_le (h : AngularSeriesJet s J F)
    (n : ℕ) {k : ℕ} {x S : ℝ} (hx : x ∈ s) (hS : 0 ≤ S)
    (hJ : ∀ i ≤ k, ∃ R, AngularEntryControl (J i x) R S S) :
    ‖angularSeriesTerm h n k x‖ ≤ angularSeriesPrice k S S n := by
  rw [angularSeriesTerm, norm_smul]
  apply seriesCoefficient_mul_bound n k hS hS
  unfold mixedAngularNormFactor
  apply Lp.norm_le_of_ae_bound (by positivity : 0 ≤ S * (72 * (2:ℝ)^k * S)^n)
  filter_upwards [coe_powerJetLp h n k hx] with z hz
  rw [hz, norm_weightedJetValue]
  exact (angularPowerJet_control hS hJ n).2 _ _ _ _

private theorem norm_angularSeriesTerm_sub_le (h : AngularSeriesJet s J F)
    (hK : AngularSeriesJet s K G) (n : ℕ) {k : ℕ} {x S D : ℝ} (hx : x ∈ s)
    (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hJ : ∀ i ≤ k, ∃ R, AngularEntryControl (J i x) R S S)
    (hKbound : ∀ i ≤ k, ∃ R, AngularEntryControl (K i x) R S S)
    (hSub : ∀ i ≤ k, ∃ R, AngularEntryControl (angularSub (J i x) (K i x)) R D D) :
    ‖angularSeriesTerm h n k x - angularSeriesTerm hK n k x‖ ≤ angularSeriesPrice k S D n := by
  rw [angularSeriesTerm, angularSeriesTerm, ← smul_sub, norm_smul]
  apply seriesCoefficient_mul_bound n k hS hD
  unfold mixedAngularNormFactor
  apply Lp.norm_le_of_ae_bound (by positivity : 0 ≤ D * (72 * (2:ℝ)^k * S)^n)
  filter_upwards [Lp.coeFn_sub (powerJetLp h n k x) (powerJetLp hK n k x),
    coe_powerJetLp h n k hx, coe_powerJetLp hK n k hx] with z hz hj hk
  simp only [hz, Pi.sub_apply, hj, hk]
  have hval (A B : AngularKernel) :
      weightedJetValue (angularSub A B) z = weightedJetValue A z - weightedJetValue B z := by
    simp only [weightedJetValue, angularSub, mul_sub]
  rw [← hval, norm_weightedJetValue]
  exact (angularPowerJet_sub_control hS hD hJ hKbound hSub n).2 _ _ _ _

private theorem summable_norm_angularSeriesTerm (h : AngularSeriesJet s J F)
    (k : ℕ) {x : ℝ} (hx : x ∈ s) :
    Summable (fun n => ‖angularSeriesTerm h n k x‖) := by
  obtain ⟨S, hS, hJ⟩ := h.hUniform k
  exact (angularSeriesPrice_hasSum k S S).summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => norm_angularSeriesTerm_le h n hx hS (hJ x hx))

private def angularSeriesCut (h : AngularSeriesJet s J F) (N k : ℕ) (x : ℝ) : AngularSeriesL2 :=
  ∑ n ∈ Finset.range N, angularSeriesTerm h n k x

private theorem hasDerivAt_angularSeriesCut (h : AngularSeriesJet s J F) (hs : IsOpen s)
    (N k : ℕ) (x : ℝ) (hx : x ∈ s) :
    HasDerivAt (angularSeriesCut h N k) (angularSeriesCut h N (k+1) x) x := by
  exact HasDerivAt.fun_sum fun n _ =>
    (hasDerivAt_powerJetLp h hs n k x hx).const_smul (seriesCoefficient n)

private theorem iteratedDeriv_angularSeriesCut (h : AngularSeriesJet s J F) (hs : IsOpen s)
    (N k : ℕ) (x : ℝ) (hx : x ∈ s) :
    iteratedDeriv k (angularSeriesCut h N 0) x = angularSeriesCut h N k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ((hasDerivAt_angularSeriesCut h hs N k x hx).congr_of_eventuallyEq
      ((show ∀ᶠ y in 𝓝 x, y ∈ s from hs.mem_nhds hx).mono fun y hy => ih y hy)).deriv

private theorem angularSeries_zero_tsum (h : AngularSeriesJet s J F)
    {x : ℝ} (hx : x ∈ s) : (∑' n, angularSeriesTerm h n 0 x) = F x := by
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hsum := summable_norm_angularSeriesTerm h 0 hx
  have hcoe := Lp.coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hsum)
  apply Lp.ext
  filter_upwards [hcoe, h.value x hx, ae_all_iff.mpr (fun n => coe_angularSeriesTerm h n 0 hx)] with
    z hz hf hterm
  rw [hz, hf, angularSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [hterm n, weightedJetValue, angularPowerJet_zero_order, seriesCoefficient, pow_succ]
  ring

private theorem angularSeriesJet_limit (h : AngularSeriesJet s J F) (hs : IsOpen s) :
    ContDiffOn ℝ ∞ F s ∧ ∀ k x, x ∈ s →
      iteratedDeriv k F x = ∑' n, angularSeriesTerm h n k x := by
  choose S hS hJ using h.hUniform
  let B (k : ℕ) (_ : ℝ) := (mixedAngularNormFactor * S k) * Real.exp (72 * (2:ℝ)^k * S k)
  have hCut (N : ℕ) : ContDiffOn ℝ ∞ (angularSeriesCut h N 0) s := by
    apply contDiffOn_infty.mpr
    intro m
    exact contDiffOn_of_prescribed_logJets hs (angularSeriesCut h N) m
      (fun k _ x hx => (hasDerivAt_angularSeriesCut h hs N k x hx).continuousAt.continuousWithinAt)
      (fun k _ x hx => hasDerivAt_angularSeriesCut h hs N k x hx)
  have hBound (N k : ℕ) (x : ℝ) (hx : x ∈ s) :
      ‖iteratedDeriv k (angularSeriesCut h N 0) x‖ ≤ B k x := by
    rw [iteratedDeriv_angularSeriesCut h hs N k x hx, angularSeriesCut]
    calc
      _ ≤ ∑ n ∈ Finset.range N, ‖angularSeriesTerm h n k x‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, angularSeriesPrice k (S k) (S k) n :=
        Finset.sum_le_sum fun n _ => norm_angularSeriesTerm_le h n hx (hS k) (hJ k x hx)
      _ ≤ B k x := by
        dsimp only [B]
        rw [← (angularSeriesPrice_hasSum k (S k) (S k)).tsum_eq]
        exact (angularSeriesPrice_hasSum k (S k) (S k)).summable.sum_le_tsum _
          (fun n _ => by
            have hSk := hS k
            have hFactor := mixedAngularNormFactor_nonneg
            unfold angularSeriesPrice
            positivity)
  have hTsum (k : ℕ) (x : ℝ) (hx : x ∈ s) :
      Tendsto (fun N => angularSeriesCut h N k x) atTop (𝓝 (∑' n, angularSeriesTerm h n k x)) :=
    (summable_norm_angularSeriesTerm h k hx).of_norm.tendsto_sum_tsum_nat
  have hZero (x : ℝ) (hx : x ∈ s) :
      Tendsto (fun N => angularSeriesCut h N 0 x) atTop (𝓝 (F x)) :=
    angularSeries_zero_tsum h hx ▸ hTsum 0 x hx
  obtain ⟨hSmooth, hLimit⟩ := contDiffOn_duhamelJetStrongLimit hs
    (fun N => angularSeriesCut h N 0) F B hCut (fun _ => continuousOn_const) hBound hZero
  refine ⟨hSmooth, fun k x hx => tendsto_nhds_unique ?_ (hTsum k x hx)⟩
  exact ((hLimit k x hx).1).congr (fun N => iteratedDeriv_angularSeriesCut h hs N k x hx)

/-- The weighted nonconstant angular exponential is smooth on the open parameter chart. -/
theorem AngularSeriesJet.contDiffOn (h : AngularSeriesJet s J F) (hs : IsOpen s) :
    ContDiffOn ℝ ∞ F s :=
  (angularSeriesJet_limit h hs).1

/-- A jet is bounded by its measured first-order term and the exponential remainder. -/
theorem AngularSeriesJet.norm_iteratedDeriv_le (h : AngularSeriesJet s J F)
    (hs : IsOpen s) {k : ℕ} {x S : ℝ} {V : Lp ℂ 2 (angularPhase.prod angularPhase)} (hx : x ∈ s)
    (hS : 0 ≤ S) (hJ : ∀ i ≤ k, ∃ R, AngularEntryControl (J i x) R S S)
    (hV : ⇑V =ᵐ[angularPhase.prod angularPhase] fun z => physicalMixedDeflectionWeight z *
      (Complex.I * J k x z.1.1 z.2.1 z.1.2 z.2.2)) :
    ‖iteratedDeriv k F x‖ ≤
      ‖V‖ + mixedAngularNormFactor * S * (Real.exp (72 * (2:ℝ)^k * S) - 1) := by
  have h0 : angularSeriesTerm h 0 k x = V := by
    apply Lp.ext
    filter_upwards [coe_angularSeriesTerm h 0 k hx, hV] with z hz hv
    rw [hz, hv]
    simp [seriesCoefficient, weightedJetValue, angularPowerJet]
  have hsum := summable_norm_angularSeriesTerm h k hx
  have hPrice := (angularSeriesPrice_hasSum k S S).summable
  rw [(angularSeriesJet_limit h hs).2 k x hx, hsum.of_norm.tsum_eq_zero_add, h0]
  have hTail : (∑' n : ℕ, angularSeriesPrice k S S (n+1)) =
      mixedAngularNormFactor * S * (Real.exp (72 * (2:ℝ)^k * S) - 1) := by
    have h := (angularSeriesPrice_hasSum k S S).tsum_eq
    rw [hPrice.tsum_eq_zero_add] at h
    have hp : angularSeriesPrice k S S 0 = mixedAngularNormFactor * S := by
      simp [angularSeriesPrice]
    rw [hp] at h
    linarith
  apply (norm_add_le _ _).trans
  apply add_le_add_right
  rw [← hTail]
  have hsumTail := (summable_nat_add_iff 1).2 hsum
  exact (norm_tsum_le_tsum_norm hsumTail).trans
    (hsumTail.tsum_le_tsum (fun n => norm_angularSeriesTerm_le h (n+1) hx hS hJ)
      ((summable_nat_add_iff 1).2 hPrice))

/-- The difference uses one weighted difference budget through order `k`. -/
theorem AngularSeriesJet.norm_iteratedDeriv_sub_le (h : AngularSeriesJet s J F)
    (hK : AngularSeriesJet s K G) (hs : IsOpen s) {k : ℕ} {x S D : ℝ}
    (hx : x ∈ s) (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hJ : ∀ i ≤ k, ∃ R, AngularEntryControl (J i x) R S S)
    (hKbound : ∀ i ≤ k, ∃ R, AngularEntryControl (K i x) R S S)
    (hSub : ∀ i ≤ k, ∃ R, AngularEntryControl (angularSub (J i x) (K i x)) R D D) :
    ‖iteratedDeriv k (F-G) x‖ ≤
      mixedAngularNormFactor * D * Real.exp (72 * (2:ℝ)^k * S) := by
  obtain ⟨hF, hlF⟩ := angularSeriesJet_limit h hs
  obtain ⟨hG, hlG⟩ := angularSeriesJet_limit hK hs
  have hFA : ContDiffAt ℝ k F x := (hF.of_le (by simp)).contDiffAt (hs.mem_nhds hx)
  have hGA : ContDiffAt ℝ k G x := (hG.of_le (by simp)).contDiffAt (hs.mem_nhds hx)
  have hsumF := (summable_norm_angularSeriesTerm h k hx).of_norm
  have hsumG := (summable_norm_angularSeriesTerm hK k hx).of_norm
  have hPrice := angularSeriesPrice_hasSum k S D
  have hLe (n : ℕ) :
      ‖angularSeriesTerm h n k x - angularSeriesTerm hK n k x‖ ≤ angularSeriesPrice k S D n :=
    norm_angularSeriesTerm_sub_le h hK n hx hS hD hJ hKbound hSub
  have hsum := hPrice.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hLe
  rw [iteratedDeriv_sub hFA hGA, hlF k x hx, hlG k x hx, ← hsumF.tsum_sub hsumG, ← hPrice.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hLe hPrice.summable)

end QG.Scalar.Scattering
