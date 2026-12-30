import QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockSpectralMoments
import QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockOrdinaryEntropy

/-! Ordinary scalar resolvent tails in the original log-resolvent coordinate. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null
open scoped Topology

namespace QG.Scalar.Laboratory

open private multiplier_bounds multiplier_continuous from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockDualValue
open private spectralWeight_total from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockOrdinaryEntropy
open private physicalEquiv_apply from QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitPhysicalTomita

private theorem resolventLogDate_eq (u q : ℝ) :
    areaMonopoleFockResolventMultiplier (Real.exp u) q = (1 + Real.exp (u-q))⁻¹ := by
  rw [areaMonopoleFockResolventMultiplier, ← Real.exp_add, sub_eq_add_neg]

private theorem logTail_deriv (q u : ℝ) :
    HasDerivAt (fun u => Real.log (1+Real.exp (q-u)))
      (-areaMonopoleFockResolventMultiplier (Real.exp u) q) u := by
  have hE : HasDerivAt (fun u => Real.exp (q-u)) (-Real.exp (q-u)) u := by
    have h := (hasDerivAt_const u q).sub (hasDerivAt_id u)
    change HasDerivAt (fun z => q-z) (0-1) u at h
    have he : HasDerivAt (fun z => q-z) (-1) u := by simpa only [zero_sub] using h
    simpa only [mul_neg, mul_one] using he.exp
  have hn : HasDerivAt (fun z => 1+Real.exp (q-z)) (-Real.exp (q-u)) u := by
    have h := (hasDerivAt_const u (1 : ℝ)).add hE
    change HasDerivAt (fun z => 1+Real.exp (q-z)) (0 + -Real.exp (q-u)) u at h
    simpa only [zero_add] using h
  have hL := hn.log (by positivity)
  rw [resolventLogDate_eq]
  convert hL using 1
  rw [Real.exp_sub, Real.exp_sub]
  have hq := (Real.exp_pos q).ne'
  have hu := (Real.exp_pos u).ne'
  have hh : 0 < Real.exp q + Real.exp u := by positivity
  field_simp [hq,hu,hh.ne']
  ring

/-- A single ordinary occupied spectral value has the exact resolvent
tail integral in log coordinates. -/
theorem areaResolvent_integral_tail (q U : ℝ) :
    IntegrableOn (fun u => areaMonopoleFockResolventMultiplier (Real.exp u) q) (Ioi U) ∧
      (∫ u in Ioi U, areaMonopoleFockResolventMultiplier (Real.exp u) q) =
        Real.log (1+Real.exp (q-U)) := by
  have hNeg (u : ℝ) (_ : u ∈ Ioi U) :
      -areaMonopoleFockResolventMultiplier (Real.exp u) q ≤ 0 :=
    neg_nonpos.mpr (multiplier_bounds (Real.exp_pos u) q).1
  have hLim : Tendsto (fun u => Real.log (1+Real.exp (q-u))) atTop (𝓝 0) := by
    have he : Tendsto (fun u : ℝ => Real.exp (q-u)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_atBot.2 fun b =>
        (eventually_ge_atTop (q-b)).mono fun u hu => by linarith)
    have hl := (Real.continuousAt_log (show 1 + (0 : ℝ) ≠ 0 by norm_num)).tendsto.comp
      (tendsto_const_nhds.add he)
    simpa only [Function.comp_def, add_zero, Real.log_one] using hl
  have hi := integrableOn_Ioi_deriv_of_nonpos' (a := U) (fun u _ => logTail_deriv q u) hNeg hLim
  have hv := integral_Ioi_of_hasDerivAt_of_nonpos' (a := U) (fun u _ => logTail_deriv q u) hNeg hLim
  exact ⟨by exact integrable_neg_iff.mp hi, by simpa [integral_neg] using hv⟩

private theorem exp_neg_le_invpow {U : ℝ} (hU : 0 < U) (k : ℕ) :
    Real.exp (-(U/2)) ≤ (k.factorial : ℝ)*(2/U)^k := by
  have hP : 0 < (U/2)^k := pow_pos (half_pos hU) _
  have hf : (0 : ℝ) < k.factorial := by positivity
  have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (x := U/2) (half_pos hU).le k)
  rw [Real.exp_neg, show 2/U = (U/2)⁻¹ by field_simp [hU.ne'], inv_pow,
    ← div_eq_mul_inv]
  apply (le_div_iff₀ hP).mpr
  calc
    _ = (U/2)^k / Real.exp (U/2) := by ring
    _ ≤ _ := (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith only [h])

/-- Pointwise bounds used in the manuscript's split at half the
logarithmic resolvent parameter. The second bound uses one extra moment. -/
theorem areaResolvent_logTail_power {U : ℝ} (hU : 1 ≤ U) (q : ℝ) (k : ℕ) :
    areaMonopoleFockResolventMultiplier (Real.exp U) q ≤
        (2/U)^k * ((k.factorial : ℝ)+|q|^k) ∧
      Real.log (1+Real.exp (q-U)) ≤
        (2/U)^k * ((k.factorial : ℝ)+3*|q|^(k+1)) := by
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hC : 0 ≤ (2/U)^k := by positivity
  by_cases hq : q ≤ U/2
  · have hExp : Real.exp (q-U) ≤ Real.exp (-(U/2)) := Real.exp_le_exp.mpr (by linarith)
    have hM : areaMonopoleFockResolventMultiplier (Real.exp U) q ≤ Real.exp (q-U) := by
      rw [resolventLogDate_eq, show q-U = -(U-q) by ring, Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) (le_add_of_nonneg_left zero_le_one)
    have hL : Real.log (1+Real.exp (q-U)) ≤ Real.exp (q-U) := by
      have hl := Real.log_le_sub_one_of_pos (x := 1+Real.exp (q-U)) (by positivity)
      linarith only [hl]
    have hb := exp_neg_le_invpow hU0 k
    exact ⟨(hM.trans (hExp.trans hb)).trans (by
      rw [mul_comm (k.factorial : ℝ), mul_add]
      exact le_add_of_nonneg_right (by positivity)), (hL.trans (hExp.trans hb)).trans (by
      rw [mul_comm (k.factorial : ℝ), mul_add]
      exact le_add_of_nonneg_right (by positivity))⟩
  · have hQ : U/2 < q := lt_of_not_ge hq
    have hq0 : 0 < q := (half_pos hU0).trans hQ
    have hScale : 1 ≤ (2/U)*|q| := by
      rw [abs_of_pos hq0, div_mul_eq_mul_div, le_div_iff₀ hU0]
      linarith only [hQ]
    have hPow : 1 ≤ (2/U)^k*|q|^k := by
      rw [← mul_pow, ← one_pow k]
      exact pow_le_pow_left₀ zero_le_one hScale k
    have hM := (multiplier_bounds (Real.exp_pos U) q).2
    have hL : Real.log (1+Real.exp (q-U)) ≤ 3*|q| := by
      have he : 1+Real.exp (q-U) ≤ 2*Real.exp q := by
        have h1 : 1 ≤ Real.exp q := Real.one_le_exp hq0.le
        have h2 := Real.exp_le_exp.mpr (show q-U ≤ q by linarith)
        linarith only [h1,h2]
      have hl := Real.log_le_log (by positivity) he
      rw [Real.log_mul two_ne_zero (Real.exp_pos q).ne', Real.log_exp] at hl
      have h2 := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
      rw [abs_of_pos hq0]
      linarith only [hl,h2,hQ,hU]
    refine ⟨hM.trans (hPow.trans ?_), hL.trans ?_⟩
    · rw [mul_add]
      exact le_add_of_nonneg_left (by positivity)
    · calc
        _ ≤ ((2/U)^k*|q|^k) * (3*|q|) := le_mul_of_one_le_left (by positivity) hPow
        _ = (2/U)^k * (3*|q|^(k+1)) := by ring
        _ ≤ _ := by rw [mul_add]; exact le_add_of_nonneg_left (by positivity)

private theorem weighted_resolvent_tail {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {ρ q : X → ℝ} (hρ : Integrable ρ μ)
    (hPos : ∀ p, 0 ≤ ρ p) (hq : Measurable q) {U : ℝ} (hU : 1 ≤ U) (k : ℕ)
    (hM : Integrable (fun p => ρ p * |q p|^(k+1)) μ) :
    let v := fun u => ∫ p, ρ p *
      areaMonopoleFockResolventMultiplier (Real.exp u) (q p) ∂μ
    IntegrableOn v (Ioi U) ∧
      (∫ u in Ioi U, v u) ≤ (2/U)^k *
        ((k.factorial : ℝ)*(∫ p, ρ p ∂μ)+3*∫ p, ρ p * |q p|^(k+1) ∂μ) := by
  intro v
  let ν := (volume : Measure ℝ).restrict (Ioi U)
  let F := fun p : X × ℝ => ρ p.1 * areaMonopoleFockResolventMultiplier (Real.exp p.2) (q p.1)
  let G := fun p => ρ p * Real.log (1+Real.exp (q p-U))
  let D := fun p => (2/U)^k * ((k.factorial : ℝ)*ρ p + 3*(ρ p * |q p|^(k+1)))
  have hF0 (p : X × ℝ) : 0 ≤ F p :=
    mul_nonneg (hPos _) (multiplier_bounds (Real.exp_pos _) _).1
  have hD : Integrable D μ := ((hρ.const_mul _).add (hM.const_mul _)).const_mul _
  have hDg (p : X) : G p ≤ D p := by
    exact (mul_le_mul_of_nonneg_left (areaResolvent_logTail_power hU (q p) k).2 (hPos p)).trans_eq
      (by dsimp only [D]; ring)
  have hG0 (p : X) : 0 ≤ G p :=
    mul_nonneg (hPos _) (Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos _).le))
  have hG : Integrable G μ := hD.mono' (hρ.aestronglyMeasurable.mul
    (by have hn : Measurable (fun p => Real.log (1+Real.exp (q p-U))) := by fun_prop
        exact hn.aestronglyMeasurable)) (ae_of_all _ fun p => by
          rw [Real.norm_of_nonneg (hG0 p)]; exact hDg p)
  have hRow (p : X) : (∫ u, F (p,u) ∂ν) = G p := by
    rw [show (fun u => F (p,u)) = fun u => ρ p *
      areaMonopoleFockResolventMultiplier (Real.exp u) (q p) from rfl, integral_const_mul]
    rw [(areaResolvent_integral_tail (q p) U).2]
  have hA : AEStronglyMeasurable F (μ.prod ν) := by
    have hMeas : Measurable (fun p : X × ℝ =>
        areaMonopoleFockResolventMultiplier (Real.exp p.2) (q p.1)) := by
      simp_rw [resolventLogDate_eq]
      fun_prop
    exact hρ.aestronglyMeasurable.comp_fst.mul hMeas.aestronglyMeasurable
  have hF : Integrable F (μ.prod ν) := by
    refine (integrable_prod_iff hA).mpr ⟨ae_of_all _ fun p =>
      (areaResolvent_integral_tail (q p) U).1.const_mul (ρ p), ?_⟩
    refine hG.congr (ae_of_all _ fun p => ?_)
    simp_rw [Real.norm_of_nonneg (hF0 _)]
    exact (hRow p).symm
  refine ⟨hF.integral_prod_right, ?_⟩
  calc
    (∫ u, v u ∂ν) = ∫ p, G p ∂μ := by
      rw [show v = (fun u => ∫ p, F (p,u) ∂μ) from rfl, ← integral_integral_swap hF]
      exact integral_congr_ae (ae_of_all _ hRow)
    _ ≤ ∫ p, D p ∂μ := integral_mono hG hD hDg
    _ = _ := by
      dsimp only [D]
      rw [integral_const_mul, integral_add (hρ.const_mul _) (hM.const_mul _),
        integral_const_mul, integral_const_mul]

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

/-- The original scalar ordinary primal value has an integrable,
rapidly decreasing positive upper tail, uniformly for log resolvent
parameter (U \ge 1) on the selected compact real profile. -/
theorem areaMonopoleFockOrdinaryPrimal_tail (B : FlatInverse e H I) (t : ℝ)
    (f : AreaMonopoleLogitTest) (k : ℕ) :
    let u : areaMonopolePhysicalLogitRealSpan B t := ⟨areaMonopolePhysicalLogitTest B t f,
      subset_closure (Submodule.subset_span (mem_range_self f))⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : ℝ, 1 ≤ U →
      IntegrableOn (fun r => areaMonopoleFockPrimalSupremum B t u (Real.exp r)) (Ioi U) ∧
      (∫ r in Ioi U, areaMonopoleFockPrimalSupremum B t u (Real.exp r)) ≤ C*(2/U)^k := by
  intro u
  let a : AreaMonopoleOneBody B t := u
  let ρ := fun n (p : Fin n → ℝ) => areaMonopoleFockSpectralDensity B t a p
  let q := fun n (p : Fin n → ℝ) => areaMonopoleFockFrequency p
  let μ := areaMonopoleFockFrequencyMeasure c
  let W := fun n => areaMonopoleFockSpectralMass B t n a
  let M (n : ℕ) := ∫ p, ρ n p * |q n p|^(k+1) ∂μ n
  have ha : (areaMonopoleLogitPhysicalEquiv B t).symm a = areaMonopoleLogitTestFrequency c f :=
    (LinearIsometryEquiv.symm_apply_eq _).mpr (physicalEquiv_apply B t f).symm
  obtain ⟨hM,hS⟩ : (∀ n, Integrable (fun p => ρ n p * |q n p|^(k+1)) (μ n)) ∧
      Summable (fun n => W n * M n) :=
    areaMonopoleFockSpectral_summable_moment B t a k (by
      rw [ha]; exact areaMonopoleLogitTest_integrable_moment c f (k+1))
  have hρ (n : ℕ) := areaMonopoleFockSpectralDensity_integrable B t n a
  have hρ0 (n : ℕ) (p : Fin n → ℝ) : 0 ≤ ρ n p := Finset.prod_nonneg fun i _ => sq_nonneg _
  have hW (n : ℕ) : 0 ≤ W n := by dsimp only [W,areaMonopoleFockSpectralMass]; positivity
  have hq (n : ℕ) : Measurable (q n) := by unfold q areaMonopoleFockFrequency; fun_prop
  let A (n : ℕ) := W n * ((k.factorial : ℝ)*(∫ p, ρ n p ∂μ n)+3*M n)
  have hSumA : Summable A := by
    have h := ((spectralWeight_total B t a).summable.mul_left (k.factorial : ℝ)).add
      (hS.mul_left 3)
    exact h.congr fun n => by dsimp only [A]; ring
  have hA0 (n : ℕ) : 0 ≤ A n :=
    mul_nonneg (hW n) (add_nonneg
      (mul_nonneg (by positivity) (integral_nonneg (hρ0 n)))
      (mul_nonneg (by norm_num) (integral_nonneg fun p => mul_nonneg (hρ0 n p)
        (pow_nonneg (abs_nonneg _) _))))
  refine ⟨∑' n, A n, tsum_nonneg hA0, fun U hU => ?_⟩
  let ν := (volume : Measure ℝ).restrict (Ioi U)
  let F (n : ℕ) (u : ℝ) := W n * ∫ p, ρ n p *
    areaMonopoleFockResolventMultiplier (Real.exp u) (q n p) ∂μ n
  have hF0 (n : ℕ) (r : ℝ) : 0 ≤ F n r :=
    mul_nonneg (hW n) (integral_nonneg fun p => mul_nonneg (hρ0 n p)
      (multiplier_bounds (Real.exp_pos r) _).1)
  have hF (n : ℕ) : Integrable (F n) ν ∧ (∫ r, F n r ∂ν) ≤ (2/U)^k * A n := by
    obtain ⟨hI,hB⟩ := weighted_resolvent_tail (μ n) (hρ n) (hρ0 n) (hq n) hU k (hM n)
    refine ⟨hI.const_mul _, ?_⟩
    change (∫ r, W n * ∫ p, ρ n p *
      areaMonopoleFockResolventMultiplier (Real.exp r) (q n p) ∂μ n ∂ν) ≤ _
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hB (hW n)).trans_eq (by dsimp only [A,M]; ring)
  have hFS : Summable (fun n => ∫ r, ‖F n r‖ ∂ν) := by
    simp_rw [Real.norm_of_nonneg (hF0 _ _)]
    exact Summable.of_nonneg_of_le (fun n => integral_nonneg (hF0 n)) (fun n => (hF n).2)
      (hSumA.mul_left _)
  have hValue (r : ℝ) : HasSum (fun n => F n r) (areaMonopoleFockPrimalSupremum B t u (Real.exp r)) :=
    areaMonopoleFockPrimalSupremum_hasSum B t u (Real.exp_pos r)
  have hEq (r : ℝ) := (hValue r).tsum_eq
  simp_rw [← hEq]
  refine ⟨?_, ?_⟩
  · change Integrable (fun r => ∑' n, F n r) ν
    have hFM (n : ℕ) : AEStronglyMeasurable (F n) ν := (hF n).1.aestronglyMeasurable
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (f := fun n r => ∑ i ∈ Finset.range n, F i r)
      (fun n => by
        have h := Finset.aestronglyMeasurable_sum (Finset.range n) fun i _ => hFM i
        convert h using 1
        ext r
        simp)
      (ae_of_all _ fun r => (hValue r).summable.tendsto_sum_tsum_nat), ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have he (r : ℝ) : ‖∑' n, F n r‖ₑ = ∑' n, ‖F n r‖ₑ := by
      rw [Real.enorm_of_nonneg (tsum_nonneg fun n => hF0 n r),
        ENNReal.ofReal_tsum_of_nonneg (fun n => hF0 n r) (hValue r).summable]
      simp_rw [Real.enorm_of_nonneg (hF0 _ r)]
    simp_rw [he]
    rw [lintegral_tsum fun n => (hFM n).enorm]
    have hNorm (n : ℕ) : ∫⁻ r, ‖F n r‖ₑ ∂ν = ENNReal.ofReal (∫ r, ‖F n r‖ ∂ν) := by
      simp_rw [← ofReal_norm]
      exact (ofReal_integral_eq_lintegral_ofReal (hF n).1.norm (ae_of_all _ fun r => norm_nonneg _)).symm
    simp_rw [hNorm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hFS]
    exact ENNReal.ofReal_lt_top
  · change (∫ r, ∑' n, F n r ∂ν) ≤ _
    rw [← integral_tsum_of_summable_integral_norm (fun n => (hF n).1) hFS, mul_comm,
      ← tsum_mul_left]
    exact ((hasSum_integral_of_summable_integral_norm (fun n => (hF n).1) hFS).summable).tsum_le_tsum
      (fun n => (hF n).2) (hSumA.mul_left _)

private theorem primal_exp_nonneg (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (r : ℝ) :
    0 ≤ areaMonopoleFockPrimalSupremum B t u (Real.exp r) := by
  rw [areaMonopoleFockPrimalSupremum_eq B t u (Real.exp_pos r)]
  positivity

private theorem primal_exp_antitone (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) :
    Antitone (fun r => areaMonopoleFockPrimalSupremum B t u (Real.exp r)) := by
  intro r s hrs
  have hR := areaMonopoleFockPrimalSupremum_hasSum B t u (Real.exp_pos r)
  have hS := areaMonopoleFockPrimalSupremum_hasSum B t u (Real.exp_pos s)
  change areaMonopoleFockPrimalSupremum B t u (Real.exp s) ≤
    areaMonopoleFockPrimalSupremum B t u (Real.exp r)
  rw [← hR.tsum_eq, ← hS.tsum_eq]
  refine hS.summable.tsum_le_tsum (fun n => ?_) hR.summable
  let ρ := areaMonopoleFockSpectralDensity B t (u : AreaMonopoleOneBody B t) (n := n)
  let q := areaMonopoleFockFrequency (n := n)
  let μ := areaMonopoleFockFrequencyMeasure c n
  have hρ := areaMonopoleFockSpectralDensity_integrable B t n (u : AreaMonopoleOneBody B t)
  have hq : Measurable q := by unfold q areaMonopoleFockFrequency; fun_prop
  have hI (v : ℝ) : Integrable (fun p => ρ p *
      areaMonopoleFockResolventMultiplier (Real.exp v) (q p)) μ := by
    refine hρ.norm.mono' (hρ.aestronglyMeasurable.mul
      (((multiplier_continuous (Real.exp_pos v)).measurable.comp hq).aestronglyMeasurable)) ?_
    exact ae_of_all _ fun p => by
      rw [norm_mul, Real.norm_of_nonneg (multiplier_bounds (Real.exp_pos v) _).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (multiplier_bounds (Real.exp_pos v) _).2
  refine mul_le_mul_of_nonneg_left (integral_mono (hI s) (hI r) fun p => ?_) (by
    unfold areaMonopoleFockSpectralMass; positivity)
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => sq_nonneg _)
  simp only [resolventLogDate_eq]
  exact inv_anti₀ (by positivity) (add_le_add_right (Real.exp_le_exp.mpr (sub_le_sub_right hrs _)) _)

/-- The ordinary dual trial approximates the complete original coherently
occupied vector at every fixed inverse power of the log parameter. -/
theorem areaMonopoleFockOrdinaryDual_column_tail (B : FlatInverse e H I) (t : ℝ)
    (f : AreaMonopoleLogitTest) (k : ℕ) :
    let u : areaMonopolePhysicalLogitRealSpan B t := ⟨areaMonopolePhysicalLogitTest B t f,
      subset_closure (Submodule.subset_span (mem_range_self f))⟩
    let v := x.F.D (frameRep (u : AreaMonopoleOneBody B t)) x.F.o
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : ℝ, 2 ≤ U →
      ‖v - areaMonopoleFockDualTrial B t u (Real.exp U) x.F.o‖ ≤ C*(2/(U-1))^k := by
  intro u v
  obtain ⟨C,hC,hPr⟩ := areaMonopoleFockOrdinaryPrimal_tail B t f (2*k)
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun U hU => ?_⟩
  obtain ⟨hI,hB⟩ := hPr (U-1) (by linarith)
  let Q := fun r => areaMonopoleFockPrimalSupremum B t u (Real.exp r)
  have hQ : Q U ≤ ∫ r in Ioc (U-1) U, Q r := by
    have hb : IntegrableOn Q (Ioc (U-1) U) :=
      hI.mono_set fun _ h => h.1
    have hc : IntegrableOn (fun _ : ℝ => Q U) (Ioc (U-1) U) :=
      integrableOn_const (by simp)
    have h := setIntegral_mono_on hc hb measurableSet_Ioc
      (fun r hr => primal_exp_antitone B t u hr.2)
    have hVol : (volume : Measure ℝ).real (Ioc (U-1) U) = 1 := by
      rw [Measure.real, Real.volume_Ioc]
      ring_nf
      simp
    rw [setIntegral_const, hVol, one_smul] at h
    exact h
  have hQ' := hQ.trans ((setIntegral_mono_set hI
    (ae_of_all _ fun r => primal_exp_nonneg B t u r)
    (ae_of_all _ (show Ioc (U-1) U ⊆ Ioi (U-1) from fun _ h => h.1))).trans hB)
  have hsq : ‖v - areaMonopoleFockDualTrial B t u (Real.exp U) x.F.o‖^2 ≤
      C*(2/(U-1))^(2*k) := by
    have hId := areaMonopoleFockPrimalSupremum_eq B t u (Real.exp_pos U)
    exact (show _ ≤ Q U by
      unfold Q
      rw [hId]
      exact le_add_of_nonneg_right (by positivity)).trans hQ'
  have hU1 : 0 < U-1 := by linarith
  refine le_of_sq_le_sq ?_ (by positivity : 0 ≤ Real.sqrt C * (2/(U-1))^k)
  rw [mul_pow, Real.sq_sqrt hC, ← pow_mul, mul_comm k 2]
  exact hsq

/-- The ordinary subtracted relative tail in the manuscript's measure
`ds/s` is absolutely integrable and rapid in the original log parameter. -/
theorem areaMonopoleFockOrdinaryEntropy_relative_tail (B : FlatInverse e H I) (t : ℝ)
    (f : AreaMonopoleLogitTest) (k : ℕ) :
    let u : areaMonopolePhysicalLogitRealSpan B t := ⟨areaMonopolePhysicalLogitTest B t f,
      subset_closure (Submodule.subset_span (mem_range_self f))⟩
    let D := fun s => |(areaMonopoleFockPrimalSupremum B t u s - 1/(1+s))/s|
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : ℝ, 1 ≤ U →
      IntegrableOn D (Ioi (Real.exp U)) ∧ (∫ s in Ioi (Real.exp U), D s) ≤ C*(2/U)^k := by
  intro u D
  obtain ⟨C,hC,hPr⟩ := areaMonopoleFockOrdinaryPrimal_tail B t f k
  refine ⟨C + k.factorial, add_nonneg hC (by positivity), fun U hU => ?_⟩
  obtain ⟨hI,hQ⟩ := hPr U hU
  let Q := fun r => areaMonopoleFockPrimalSupremum B t u (Real.exp r)
  let J := fun r => 1/(1+Real.exp r)
  change IntegrableOn Q (Ioi U) at hI
  change (∫ r in Ioi U, Q r) ≤ _ at hQ
  have hJ (r : ℝ) : J r = areaMonopoleFockResolventMultiplier (Real.exp r) 0 := by
    change 1/(1+Real.exp r) = _
    rw [resolventLogDate_eq, sub_zero, one_div]
  have hJ0 (r : ℝ) : 0 ≤ J r := by unfold J; positivity
  have hJI : IntegrableOn J (Ioi U) :=
    (areaResolvent_integral_tail 0 U).1.congr (ae_of_all _ fun r => (hJ r).symm)
  have hJT : (∫ r in Ioi U, J r) ≤ (k.factorial : ℝ)*(2/U)^k := by
    rw [show J = fun r => areaMonopoleFockResolventMultiplier (Real.exp r) 0 from funext hJ,
      (areaResolvent_integral_tail 0 U).2]
    have h := Real.log_le_sub_one_of_pos (x := 1+Real.exp (0-U)) (by positivity)
    simp only [zero_sub, add_sub_cancel_left] at h
    rw [zero_sub]
    exact h.trans ((Real.exp_le_exp.mpr (by linarith)).trans
      (exp_neg_le_invpow (zero_lt_one.trans_le hU) k))
  have hComp (r : ℝ) : Real.exp r • D (Real.exp r) = |Q r-J r| := by
    rw [smul_eq_mul]
    change Real.exp r * |(Q r-J r)/Real.exp r| = _
    rw [abs_div, abs_of_pos (Real.exp_pos r), mul_div_left_comm, div_self (Real.exp_pos r).ne', mul_one]
  refine ⟨(integrableOn_comp_exp_Ioi D U).mp ?_, ?_⟩
  · simpa only [IntegrableOn, hComp, Real.norm_eq_abs, Pi.sub_apply] using (hI.sub hJI).norm
  · rw [← integral_comp_exp_Ioi D U]
    simp_rw [hComp]
    have hM : (∫ r in Ioi U, |Q r-J r|) ≤ ∫ r in Ioi U, Q r+J r := by
      refine integral_mono ?_ (hI.add hJI) fun r => ?_
      · simpa only [IntegrableOn, Real.norm_eq_abs, Pi.sub_apply] using (hI.sub hJI).norm
      · have hQ0 : 0 ≤ Q r := primal_exp_nonneg B t u r
        simpa only [abs_of_nonneg hQ0, abs_of_nonneg (hJ0 r), Pi.add_apply] using abs_sub (Q r) (J r)
    refine hM.trans ?_
    rw [integral_add hI hJI, add_mul]
    exact add_le_add hQ hJT

end QG.Scalar.Laboratory
