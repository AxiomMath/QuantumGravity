import QG.Scalar.Dynamics.Radiation.Counting.LargeChargeDyadic

/-! The vacuum charge graph follows from the centered second moments of the exit law. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition QG.Spectral Fields
open private chargeCoord chargeCoord_apply from QG.Scalar.Fields.Returns.Laws.Recentre

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c}

/-- The bounded centered second moments control all four physical charge graphs on the
vacuum, and convergence of the normalized centre gives the mean-charge RMS limit. -/
theorem closingList_vacuum_charge (w : Field x) (d : History) (r : Amp) {L b : ℕ → ℝ}
    (hs : SmallSignal L b) (ht : Tendsto (countScale L b) atTop atTop)
    {C : ℕ → Four}
    (hC : Tendsto (fun n => (L n*b n^4)⁻¹ • C n) atTop (𝓝 (meanCharge c r)))
    {ν : Measure Four}
    (hm : ChargeMomentConvergence (fun n => (exitLaw w d (L n) (b n)).map
      (fun p => (b n ^ 2)⁻¹ • (p - C n))) ν) :
    LargeCharge w d r L b x.o := by
  classical
  let v (n : ℕ) := exitRun w d (L n) (b n) x.o
  let T (n : ℕ) (p : Four) := (b n ^ 2)⁻¹ • (p - C n)
  let μ (n : ℕ) := (x.C.charge.law (v n)).map (T n)
  let M (i : Index) := ∫ p, at4 p i ^ 2 ∂ν
  let D := ∑ i : Index, Real.sqrt (M i + 1)
  have hT (n : ℕ) : Measurable (T n) := by unfold T; fun_prop
  have hCoord (i : Index) : Continuous (fun p : Four => at4 p i) := by
    rw [show (fun p : Four => at4 p i) = chargeCoord i from
      funext fun p => (chargeCoord_apply i p).symm]
    exact (chargeCoord i).continuous
  have hSecond (i : Index) : ∀ᶠ n in atTop,
      Integrable (fun p => at4 p i ^ 2) (μ n) ∧
      (∫ p, at4 p i ^ 2 ∂μ n) < M i + 1 := by
    have hMonomial (p : Four) : (∏ j, at4 p j ^ (if j = i then 2 else 0 : ℕ)) = at4 p i ^ 2 := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    change ChargeMomentConvergence μ ν at hm
    have hi := hm (fun j => if j = i then 2 else 0)
    dsimp only at hi
    simp only [hMonomial] at hi
    exact hi.2.1.and (hi.2.2.eventually_lt_const (lt_add_one (M i)))
  have hCount := ht.eventually_gt_atTop (0 : ℝ)
  have hNonzero {n : ℕ} (hn : 0 < countScale L b n) : b n ≠ 0 := by
    intro hb
    simp [countScale, hb] at hn
  have hComponent (i : Index) :
      chargeComponent x i = x.C.charge.mult (fun p => (at4 p i : ℂ)) := by
    refine Fin.cases ?_ (fun _ => rfl) i
    exact jointEnergy x.C
  have hCentred : ∀ᶠ n in atTop, CenteredChargeBound x (C n) (v n) (D * b n ^ 2) := by
    filter_upwards [eventually_all.mpr hSecond, hCount] with n hn hCount
    intro i
    let f (p : Four) : ℂ := chargeCoord i (T n p)
    have hf : Measurable f :=
      (Complex.continuous_ofReal.measurable.comp (chargeCoord i).continuous.measurable).comp (hT n)
    have hSquare : (fun p => ‖f p‖ ^ 2) = (fun p => at4 p i ^ 2) ∘ T n := by
      funext p
      simp only [f, Complex.norm_real, Real.norm_eq_abs, sq_abs, Function.comp_apply,
        chargeCoord_apply]
    obtain ⟨u, hu⟩ := graphExists.mp ((x.C.charge.domain f hf (v n)).mpr (by
      rw [hSquare]
      exact (hn i).1.comp_aemeasurable (hT n).aemeasurable))
    have huN : ‖u‖ ≤ Real.sqrt (M i + 1) := by
      apply Real.le_sqrt_of_sq_le
      rw [graphNorm x.C.charge hf hu, hSquare]
      change (∫ p, at4 (T n p) i ^ 2 ∂x.C.charge.law (v n)) ≤ M i + 1
      rw [← integral_map (f := fun p : Four => at4 p i ^ 2)
        (hT n).aemeasurable ((hCoord i).pow 2).aestronglyMeasurable]
      exact (hn i).2.le
    have hSymbol : ((b n ^ 2 : ℝ) : ℂ) • f + (fun _ => (at4 (C n) i : ℂ)) =
        fun p => (at4 p i : ℂ) := by
      funext p
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, f, ← Complex.ofReal_mul,
        ← Complex.ofReal_add, Complex.ofReal_inj, ← chargeCoord_apply]
      change b n ^ 2 • chargeCoord i (T n p) + chargeCoord i (C n) = chargeCoord i p
      rw [← map_smul, show b n ^ 2 • T n p = p - C n from
        smul_inv_smul₀ (pow_ne_zero 2 (hNonzero hCount)) _, map_sub, sub_add_cancel]
    have hGraph := graphAdd (hf.const_smul ((b n ^ 2 : ℝ) : ℂ)) measurable_const
      (graphSmul hf hu ((b n ^ 2 : ℝ) : ℂ)) (graphConst x.C.charge (v n) (at4 (C n) i))
    refine ⟨b n ^ 2 • u + at4 (C n) i • v n, ?_, ?_⟩
    · rw [hComponent i]
      simpa only [hSymbol, ← Complex.coe_smul] using hGraph
    · rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_comm D]
      exact mul_le_mul_of_nonneg_left (huN.trans
        (Finset.single_le_sum (fun j _ => Real.sqrt_nonneg (M j + 1)) (Finset.mem_univ i)))
        (sq_nonneg _)
  let a (n : ℕ) := L n * b n ^ 4
  let price (n : ℕ) := D * (countScale L b n)⁻¹ + ‖(a n)⁻¹ • C n - meanCharge c r‖
  have hCentreError : Tendsto (fun n => ‖(a n)⁻¹ • C n - meanCharge c r‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hC.sub (tendsto_const_nhds (x := meanCharge c r))).norm
  have hPrice : Tendsto price atTop (𝓝 0) := by
    simpa only [price, Function.comp_apply, mul_zero, zero_add] using
      (((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp ht).const_mul D).add hCentreError
  intro ε hε
  filter_upwards [hCentred, hCount, hs.1.eventually_gt_atTop (0 : ℝ),
    hPrice.eventually_lt_const hε] with n hn hCount hL hPrice
  have hFactor : a n = countScale L b n * b n ^ 2 := by
    dsimp only [a, countScale]
    ring
  have ha : 0 < a n := hFactor ▸ mul_pos hCount (sq_pos_of_ne_zero (hNonzero hCount))
  have hCentre : C n - a n • meanCharge c r = a n • ((a n)⁻¹ • C n - meanCharge c r) := by
    rw [smul_sub, smul_inv_smul₀ ha.ne']
  have hvNorm : ‖v n‖ = 1 := by
    dsimp only [v]
    rw [LinearIsometryEquiv.norm_map, vacuum_norm]
  have hRadius : D * b n ^ 2 = a n * (D * (countScale L b n)⁻¹) := by
    rw [hFactor]
    calc
      _ = (countScale L b n * (countScale L b n)⁻¹) * (D * b n ^ 2) := by
        rw [mul_inv_cancel₀ hCount.ne', one_mul]
      _ = _ := by ring
  have hRecentered := hn.recenter (C' := a n • meanCharge c r)
  rw [hCentre, hvNorm, mul_one, norm_smul, Real.norm_of_nonneg ha.le, hRadius, ← mul_add] at hRecentered
  change chargeRms x (exitRun w d (L n) (b n) (x.F.scaling (L n) x.o)) (a n • meanCharge c r) (a n * ε)
  rw [scaling_vacuum x hL]
  exact hRecentered.rms (mul_lt_mul_of_pos_left hPrice ha)

end QG.Scalar.Dynamics.Radiation
