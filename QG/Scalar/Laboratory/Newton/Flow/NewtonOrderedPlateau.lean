import QG.Scalar.Laboratory.Newton.Flow.NewtonOrderedLimit

/-! Both ordered copies reach the same sine and subtraction plateaux. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Scattering Canonical.CellRegion

open private energy_annuli_density_norm from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
open private orderedVector from QG.Scalar.Fields.Newton.Activation.NewtonOrderedLeg
open private trialOrderedMeasuredAngle from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasurements
open private softLambda from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier

set_option autoImplicit false

private theorem flux_component {y : Amp} (hy : Amplitude y) (i : Fin 3) :
    flux y i = ∫ k : Space3, unitDirection k i * ScalarModel.sq y k := by
  let ρ := ScalarModel.sq y
  let f (k : Space3) := ρ k • unitDirection k
  have hρ : Integrable ρ volume :=
    integrable_finsetSum _ fun j _ => (hy.1 j).integrable_norm_pow (by decide)
  have hdir : Measurable unitDirection := by unfold unitDirection; fun_prop
  have hf : Integrable f volume := by
    refine hρ.mono (hρ.aestronglyMeasurable.smul hdir.aestronglyMeasurable) ?_
    exact ae_of_all _ fun k => by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_unitDirection_le_one k)
  have he : flux y = ∫ k, f k := by
    simp only [flux, f, ρ, unitDirection, smul_smul, div_eq_mul_inv]
  let e : Space3 →L[ℝ] ℝ := EuclideanSpace.proj i
  calc
    flux y i = e (flux y) := rfl
    _ = ∫ k, e (f k) := by rw [he, e.integral_comp_comm hf]
    _ = _ := integral_congr_ae (ae_of_all _ fun k => mul_comm (ρ k) (unitDirection k i))

/-- The assembled centre converges for either lower edge and for any
fixed positive factor on that edge. -/
theorem newton_ordered_center_limit (c : Constants) (F : Profiles)
    {j : ℕ → ℕ} {L r h : ℕ → ℝ} {s q : ℝ} (hj : Tendsto j atTop atTop)
    (hh : Tendsto h atTop atTop) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hs : 0 < s) (hq : 0 < q) (hRatio : Tendsto (fun n => L n / r n) atTop (𝓝 s))
    {f : ℕ → Amp} {y : Amp} (hE : ∀ n, Amplitude (toEnergy c (f n))) (hy : Amplitude y)
    (hY : Tendsto (fun n => normAmp (toEnergy c (f n) - y)) atTop (𝓝 0)) :
    let u := s / c.mass * normAmp y ^ 2
    Tendsto (fun n => newtonOrderedCenter c F (j n) q (r n) (h n) (f n) (L n)) atTop
      (𝓝 (u, s / c.mass * ‖flux y‖, u)) := by
  let u := s / c.mass * normAmp y ^ 2
  let v (k : Fin 3) := s / c.mass * flux y k
  let p : Fin 5 → ℝ := ![u, v 0, v 1, v 2, u]
  let pₙ (n : ℕ) (i : Fin 5) :=
    newtonReading (f n) (L n) (r n) (newtonOrderedLeg c F (j n) q (r n) (h n) i)
  have hp : Tendsto pₙ atTop (𝓝 p) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have hI := newton_ordered_reading_limit c F hj hh hL hr hs hq hRatio hE hy hY i
    have he (k : Fin 3) : (∫ b : Space3, unitDirection b k * ScalarModel.sq y b) = flux y k :=
      (flux_component hy k).symm
    fin_cases i
    · change Tendsto (fun n => pₙ n 0) atTop (𝓝 (s / c.mass * ∫ k : Space3, 1 * ScalarModel.sq y k)) at hI
      change Tendsto (fun n => pₙ n 0) atTop (𝓝 u)
      simpa only [u, one_mul, energy_annuli_density_norm y hy] using hI
    · change Tendsto (fun n => pₙ n 1) atTop
        (𝓝 (s / c.mass * ∫ k : Space3, unitDirection k 0 * ScalarModel.sq y k)) at hI
      rw [he 0] at hI
      exact hI
    · change Tendsto (fun n => pₙ n 2) atTop
        (𝓝 (s / c.mass * ∫ k : Space3, unitDirection k 1 * ScalarModel.sq y k)) at hI
      rw [he 1] at hI
      exact hI
    · change Tendsto (fun n => pₙ n 3) atTop
        (𝓝 (s / c.mass * ∫ k : Space3, unitDirection k 2 * ScalarModel.sq y k)) at hI
      rw [he 2] at hI
      exact hI
    · change Tendsto (fun n => pₙ n 4) atTop (𝓝 (s / c.mass * ∫ k : Space3, 1 * ScalarModel.sq y k)) at hI
      rw [show (fun k : Space3 => 1 * ScalarModel.sq y k) = ScalarModel.sq y by funext k; exact one_mul _,
        energy_annuli_density_norm y hy] at hI
      exact hI
  have hLip : LipschitzWith 3 newtonOrderedPoint :=
    LipschitzWith.of_dist_le_mul fun x z => by
      simpa only [dist_eq_norm, NNReal.coe_ofNat] using newtonOrderedPoint_lipschitz x z
  have hV : orderedVector p = (s / c.mass) • flux y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hPoint : newtonOrderedPoint p = (u, s / c.mass * ‖flux y‖, u) := by
    change (u, ‖orderedVector p‖, u) = _
    rw [hV, norm_smul, Real.norm_of_nonneg (div_nonneg hs.le hm.le)]
  have hResult := (hLip.continuous.tendsto p).comp hp
  rwa [hPoint] at hResult

/-- The mass lower bound and quarter-flux bound put both labels in
the strict interior of their unit plateaux. -/
theorem newton_ordered_plateau (c : Constants) (F : Profiles)
    {j : ℕ → ℕ} {L r h : ℕ → ℝ} {s q a : ℝ} (hj : Tendsto j atTop atTop)
    (hh : Tendsto h atTop atTop) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hs : 0 < s) (hq : 0 < q) (hRatio : Tendsto (fun n => L n / r n) atTop (𝓝 s))
    (ha : 0 < a) {f : ℕ → Amp} {y : Amp} (hE : ∀ n, Amplitude (toEnergy c (f n)))
    (hy : Amplitude y) (hY : Tendsto (fun n => normAmp (toEnergy c (f n) - y)) atTop (𝓝 0))
    (hMass : (5 / 8 : ℝ) * (c.mass * a) ≤ s * normAmp y ^ 2)
    (hFlux : ‖flux y‖ ≤ normAmp y ^ 2 / 4) :
    ∀ᶠ n in atTop,
      let z := newtonOrderedCenter c F (j n) q (r n) (h n) (f n) (L n)
      a / 4 < z.2.2 ∧ a ^ 2 / 8 < z.1 ^ 2 - z.2.1 ^ 2 := by
  let u := s / c.mass * normAmp y ^ 2
  let v := s / c.mass * ‖flux y‖
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hu : (5 / 8 : ℝ) * a ≤ u := by
    unfold u
    rw [div_mul_eq_mul_div s c.mass (normAmp y ^ 2)]
    apply (le_div_iff₀ hm).mpr
    convert hMass using 1
    ring
  have hv : v ≤ u / 4 := by
    simpa only [v, u, mul_div_assoc] using mul_le_mul_of_nonneg_left hFlux (div_nonneg hs.le hm.le)
  have hv₀ : 0 ≤ v := mul_nonneg (div_nonneg hs.le hm.le) (norm_nonneg _)
  have hu₁ : a / 4 < u := (show a / 4 < (5 / 8 : ℝ) * a by linarith).trans_le hu
  have hu₂ : a ^ 2 / 8 < u ^ 2 - v ^ 2 := by
    have huSq : (a / 2) ^ 2 ≤ u ^ 2 := by
      apply (sq_le_sq₀ (div_nonneg ha.le (by norm_num)) (by linarith only [hu, ha])).mpr
      linarith only [hu, ha]
    have hvSq : v ^ 2 ≤ (u / 4) ^ 2 :=
      (sq_le_sq₀ hv₀ (hv₀.trans hv)).mpr hv
    nlinarith only [huSq, hvSq, sq_pos_of_pos ha]
  have h := newton_ordered_center_limit c F hj hh hL hr hs hq hRatio hE hy hY
  have hDefect := (h.fst_nhds.pow 2).sub (h.snd_nhds.fst_nhds.pow 2)
  exact (h.snd_nhds.snd_nhds.eventually (eventually_gt_nhds hu₁)).and
    (hDefect.eventually (eventually_gt_nhds hu₂))

/-- The two strict plateau inequalities evaluate all three ordered symbols exactly. -/
theorem newton_ordered_plateau_symbols {a : ℝ} (ha : 0 < a) {z : ℝ × ℝ × ℝ}
    (hReserve : a / 4 < z.2.2) (hDefect : a ^ 2 / 8 < z.1 ^ 2 - z.2.1 ^ 2) :
    trialOrderedSineSymbol a z = 1 ∧ trialOrderedCosineSymbol a z = 0 ∧
      trialOrderedSubtractionSymbol a z = 1 := by
  have hA : 0 < a ^ 2 := sq_pos_of_pos ha
  have ht : 1 ≤ 16 * ((z.1^2 - z.2.1^2)/a^2) - 1 := by
    have h := (lt_div_iff₀ hA).mpr (show (1 / 8 : ℝ) * a ^ 2 < z.1 ^ 2 - z.2.1 ^ 2 by
      linarith only [hDefect])
    linarith only [h]
  have hAngle : trialOrderedMeasuredAngle a z = Real.pi / 2 := by
    rw [trialOrderedMeasuredAngle, Real.smoothTransition.one_of_one_le ht, mul_one]
  have hSub : 1 ≤ 8 * z.2.2 / a - 1 := by
    have h := (le_div_iff₀ ha).mpr (show (2 : ℝ) * a ≤ 8 * z.2.2 by linarith)
    linarith only [h]
  rw [trialOrderedSineSymbol, trialOrderedCosineSymbol, hAngle, Real.sin_pi_div_two,
    Real.cos_pi_div_two, trialOrderedSubtractionSymbol, softLambda,
    Real.smoothTransition.one_of_one_le hSub]
  exact ⟨rfl, rfl, rfl⟩

end QG.Scalar.Laboratory
