import QG.Scalar.Laboratory.Controls.LabJointPilots
import QG.Scalar.Laboratory.Controls.LabAngleFailure

/-! Uniform opening confidence from the original coherent pilot law. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Boson Witness

theorem labPilotCoherentLaw_coord {n : ℕ} {F : Fin n → Amp} (hF : ∀ i, Amplitude (F i))
    (g : Amp) (i : Fin n) :
    (labPilotCoherentLaw F g).map (fun y => y i) =
      gaussianReal (2 * (pairAmp g (F i)).im) (labPilotCovariance F i i).toNNReal := by
  rw [labPilotCoherentLaw, Measure.map_map (measurable_pi_apply i)
    (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).measurable]
  exact (measurePreserving_eval_multivariateGaussian (labPilotCovariance_posSemidef hF)).map_eq

private theorem labGaussian_abs_tail (m b : ℝ) (v : NNReal) :
    (gaussianReal m v).real {y | b < |y - m|} ≤ 2 * Real.exp ((v : ℝ) / 2 - b) := by
  have hUpper := measure_ge_le_exp_mul_mgf
    (μ := gaussianReal m v) (X := fun y => y) (t := 1) (m + b)
    zero_le_one (integrable_exp_mul_gaussianReal 1)
  have hLower := measure_le_le_exp_mul_mgf
    (μ := gaussianReal m v) (X := fun y => y) (t := -1) (m - b)
    (by norm_num) (integrable_exp_mul_gaussianReal (-1))
  have hU : (gaussianReal m v).real {y | m + b ≤ y} ≤ Real.exp ((v : ℝ) / 2 - b) := by
    exact hUpper.trans_eq (by rw [mgf_fun_id_gaussianReal, ← Real.exp_add]; congr 1; ring)
  have hL : (gaussianReal m v).real {y | y ≤ m - b} ≤ Real.exp ((v : ℝ) / 2 - b) := by
    exact hLower.trans_eq (by rw [mgf_fun_id_gaussianReal, ← Real.exp_add]; congr 1; ring)
  calc
    _ ≤ (gaussianReal m v).real ({y | m + b ≤ y} ∪ {y | y ≤ m - b}) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro y hy
      change b < |y - m| at hy
      rcases lt_abs.mp hy with h | h
      · exact Or.inl (by change m + b ≤ y; linarith)
      · exact Or.inr (by change y ≤ m - b; linarith)
    _ ≤ (gaussianReal m v).real {y | m + b ≤ y} +
        (gaussianReal m v).real {y | y ≤ m - b} := measureReal_union_le _ _
    _ ≤ _ := by linarith

private theorem labPilot_gain_resolution_lower {n : ℕ} (hn : 0 < n) (i : Fin 10) :
    (n : ℝ)^7 / 5 ≤ gain n * resolution n i := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hOne : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  by_cases hi : i.val ≤ 7
  · simp only [gain, resolution, ite_eq_left hi, zpow_neg, zpow_ofNat]
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos 5), div_mul_eq_mul_div, ← pow_add]
    exact div_le_self (pow_nonneg hpos.le _) (by norm_num)
  · simp only [gain, resolution, ite_eq_right hi]
    have hPow : (n : ℝ)^7 ≤ (n : ℝ)^12 := pow_le_pow_right₀ hOne (by norm_num)
    linarith

/-- The ten-coordinate rejection event has a uniform Gaussian bound
when each mean is within half the original read window. No independence
of the printed coordinates is needed. -/
theorem labPilotCoherentLaw_passes_compl_le {F : Fin 10 → Amp} (hF : ∀ i, Amplitude (F i))
    (g : Amp) {n : ℕ} (hn : 0 < n) (z : Values) (V : ℝ)
    (hV : ∀ i, ((labPilotCovariance F i i).toNNReal : ℝ) ≤ V)
    (hClose : ∀ i, |2 * (pairAmp g (F i)).im - gain n * z i| ≤ gain n * resolution n i / 2) :
    (labPilotCoherentLaw F g).real {y | passes n y z 1}ᶜ ≤
      20 * Real.exp (V / 2 - (n : ℝ)^7 / 10) := by
  let μ := labPilotCoherentLaw F g
  let _ : IsProbabilityMeasure μ := by
    dsimp [μ, labPilotCoherentLaw]
    exact (Measure.isProbabilityMeasure_map_iff
      (PiLp.continuous_ofLp 2 (fun _ : Fin 10 => ℝ)).measurable.aemeasurable).2 inferInstance
  let m (i : Fin 10) := 2 * (pairAmp g (F i)).im
  let b := (n : ℝ)^7 / 10
  let E (i : Fin 10) := {y : Values | b < |y i - m i|}
  have hg : 0 < gain n := pow_pos (by exact_mod_cast hn) _
  have he (i : Fin 10) : μ.real (E i) ≤ 2 * Real.exp (V / 2 - b) := by
    let B := {y : ℝ | b < |y - m i|}
    have hB : MeasurableSet B := measurableSet_lt measurable_const (by fun_prop)
    have heq : μ.real (E i) = (gaussianReal (m i) (labPilotCovariance F i i).toNNReal).real B := by
      unfold Measure.real
      rw [← labPilotCoherentLaw_coord hF g i, Measure.map_apply (measurable_pi_apply i) hB]
      rfl
    rw [heq]
    exact (labGaussian_abs_tail (m i) b _).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hV i])) (by norm_num))
  calc
    _ ≤ μ.real (⋃ i, E i) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro y hy
      by_contra he'
      apply hy
      intro i
      have hcut : |y i - m i| ≤ b := le_of_not_gt fun h => he' (mem_iUnion.mpr ⟨i, h⟩)
      have hb : b ≤ gain n * resolution n i / 2 := by
        dsimp [b]
        linarith [labPilot_gain_resolution_lower hn i]
      have hdist : |y i - gain n * z i| ≤ gain n * resolution n i :=
        (abs_sub_le _ (m i) _).trans (by linarith [hcut.trans hb, hClose i])
      rw [one_mul, ← show (y i - gain n * z i) / gain n = y i / gain n - z i by
        field_simp]
      rw [abs_div, abs_of_pos hg, div_le_iff₀ hg]
      exact hdist.trans_eq (mul_comm _ _)
    _ ≤ ∑ i, μ.real (E i) := measureReal_iUnion_fintype_le _
    _ ≤ _ := by
      calc
        _ ≤ ∑ _i : Fin 10, 2 * Real.exp (V / 2 - b) := Finset.sum_le_sum fun i _ => he i
        _ = _ := by simp [b]; ring

/-- The Gaussian failure bound meets the original confidence allowance
at all sufficiently large sizes, uniformly at a fixed variance bound. -/
theorem labPilotConfidence_eventually (V : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      20 * Real.exp (V / 2 - (n : ℝ)^7 / 10) ≤ (δ / ((n : ℝ) + 1)^8)^2 := by
  have hAt : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hDecay : Tendsto (fun n : ℕ => (20 * Real.exp (V / 2)) *
      (((n : ℝ) + 1)^16 * Real.exp (-(1 / 20 : ℝ) * ((n : ℝ) + 1)))) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 16 (1 / 20)
      (by norm_num)).comp hAt).const_mul (20 * Real.exp (V / 2))
    simpa only [Function.comp_apply, ← Real.rpow_natCast, Nat.cast_ofNat, mul_zero] using h
  have hEventually : ∀ᶠ n : ℕ in atTop,
      (20 * Real.exp (V / 2)) * (((n : ℝ) + 1)^16 *
        Real.exp (-(1 / 20 : ℝ) * ((n : ℝ) + 1))) < δ^2 := (tendsto_order.mp hDecay).2 (δ^2) (sq_pos_of_pos hδ)
  filter_upwards [hEventually, eventually_ge_atTop (1 : ℕ)] with n hSmall hn
  have hOne : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hPow : (n : ℝ) ≤ (n : ℝ)^7 := by
    simpa only [pow_one] using pow_le_pow_right₀ hOne (show 1 ≤ 7 by norm_num)
  have hExp : Real.exp (V / 2 - (n : ℝ)^7 / 10) ≤
      Real.exp (V / 2) * Real.exp (-(1 / 20 : ℝ) * ((n : ℝ) + 1)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  rw [div_pow, ← pow_mul, show 8 * 2 = 16 by decide]
  apply (le_div_iff₀ (by positivity)).2
  calc
    _ ≤ (20 * Real.exp (V / 2)) *
        (((n : ℝ) + 1)^16 * Real.exp (-(1 / 20 : ℝ) * ((n : ℝ) + 1))) := by
      calc
        _ ≤ 20 * (Real.exp (V / 2) *
          Real.exp (-(1 / 20 : ℝ) * ((n : ℝ) + 1))) * ((n : ℝ) + 1)^16 := by
          gcongr
        _ = _ := by ring
    _ ≤ _ := le_of_lt hSmall

private theorem labPilot_stateLaw_pure {H : Hilbert} (M : Spectral H Values)
    (v : H.E) (hv : ‖v‖ = 1) : stateLaw (Density.pure v hv) M = M.law v := by
  let _ := M.finite v
  apply Recognition.finiteMeasureExt
  intro B hB
  rw [Measure.real, Measure.real, stateLaw, Measure.sum_apply _ hB, tsum_eq_single 0]
  · simp [Density.pure]
  · intro i hi
    simp only [Density.pure, ite_eq_right hi]
    exact (Recognition.lawZero M hB 0).2 (map_zero _)

open scoped InnerProductSpace in
/-- The full physical pilot meter sees the exact coherent law after
the same gauge, on the transported normalized coherent stock. -/
theorem labPilotPhysicalCoherent_cover {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} {A : OscFrame w ι} {L : Pilot ι} (P : LabJointPilotMeters A L)
    (S : Sectors x.H) (g : ValidAmp)
    (hLaw : P.ordinary.law (S.displacement g S.vac) = labPilotCoherentLaw (A.q ∘ L) g)
    {n : ℕ} (hn : 0 < n) (z : Values) (V δ : ℝ)
    (hV : ∀ i, ((labPilotCovariance (A.q ∘ L) i i).toNNReal : ℝ) ≤ V)
    (hClose : ∀ i, |2 * (pairAmp g (A.q (L i))).im - gain n * z i| ≤
      gain n * resolution n i / 2)
    (hBudget : 20 * Real.exp (V / 2 - (n : ℝ)^7 / 10) ≤ (δ / ((n : ℝ) + 1)^8)^2) :
    let v := P.coupling (S.displacement g S.vac)
    let hv : ‖v‖ = 1 := by
      dsimp [v]
      rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, S.vac_norm]
    covers P.physical (Density.pure v hv) n z δ := by
  intro v hv
  have hG := measurableSet_passes n z 1
  have hState : stateLaw (Density.pure v hv) P.physical.joint = labPilotCoherentLaw (A.q ∘ L) g := by
    rw [labPilot_stateLaw_pure]
    exact (QG.Spectral.transportLaw P.transport _).trans hLaw
  have hTotal : (stateLaw (Density.pure v hv) P.physical.joint).real univ = 1 := by
    simp [Measure.real]
  unfold covers probability
  rw [readProjection _ _ hG, Complex.ofReal_re]
  nth_rw 1 [← hTotal]
  rw [← measureReal_compl hG, hState]
  exact (labPilotCoherentLaw_passes_compl_le (fun i => (A.skew.1 (L i)).1)
    g hn z V hV hClose).trans hBudget

end QG.Scalar.Laboratory
