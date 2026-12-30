import QG.Scalar.Scattering.Collision.Angular.MixedChartLift
import QG.Scalar.Scattering.Collision.Mixed.MixedTotalAverage
import QG.Scalar.Scattering.Radial.OccupationRadialReturnNorm
import QG.Scalar.Scattering.Trees.Vertices.FourScalarHardShell

/-! Ordered scalar–tensor sections over the measured common-total chart. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

/-- This is the invariant two-leg packet measure expressed using the
unweighted angular phase space over the physical total. -/
def mixedChartMeasure : Measure (Four × Angle) :=
  ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) • (volume.restrict futureCone).prod phaseTwo

theorem occupationPacketMeasure_two_chart :
    occupationPacketMeasure 0 = Measure.map
      (fun z : Four × Angle => boostedRestPair z.1 z.2) mixedChartMeasure := by
  have hπ : 0 < (2 * Real.pi)^4 := by positivity
  have hW : Measurable (fun p : Shell 2 => ENNReal.ofReal (onShell p)) := by
    unfold onShell legMeasure
    fun_prop
  have hpair : (volume : Measure (Shell 2)).restrict pairTimelike = volume := by
    simpa only [occupationFirstPairTimelike_zero] using restrict_occupationFirstPairTimelike 0
  rw [mixedChartMeasure, Measure.map_smul, ← pairSpectral_eq_map, pairSpectral, hpair,
    occupationPacketMeasure] <;> try exact measurable_boostedRestPair.aemeasurable
  simp_rw [ENNReal.ofReal_mul hπ.le]
  change _ = ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) •
    volume.withDensity (ENNReal.ofReal ((2 * Real.pi)^4) •
      (fun p : Shell 2 => ENNReal.ofReal (onShell p)))
  rw [withDensity_smul _ hW, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hπ.le),
    inv_mul_cancel₀ hπ.ne', ENNReal.ofReal_one, one_smul]

/-- The invariant scalar-first label corresponding to an angular section.
The factor `√2` is the normalization for the two indistinguishable slots. -/
def mixedChartLabel (f : Four → Angular) : Sector 2 := fun p i =>
  match i 0, i 1 with
  | .inr _, .inl a => (Real.sqrt 2 : ℂ) * f (total p) (mixedScalarAngle p) a
  | _, _ => 0

theorem mixedChartLabel_boosted (f : Four → Angular) {P : Four} (hP : P ∈ futureCone)
    (a : Angle) (j : Hel) :
    mixedChartLabel f (boostedRestPair P a) ![sc, .inl j] = (Real.sqrt 2 : ℂ) * f P a j := by
  have ha := mixedTest_angle_boostedRestPair P hP a
  change mixedScalarAngle (boostedRestPair P a) = a at ha
  simp only [mixedChartLabel, sc, Matrix.cons_val_zero, Matrix.cons_val_one,
    total_boostedRestPair P hP a, ha]

theorem measurable_mixedChartLabel {f : Four → Angular}
    (hf : ∀ j, Measurable (fun z : Four × Angle => f z.1 z.2 j)) (i : Spins 2) :
    Measurable (fun p : Shell 2 => mixedChartLabel f p i) := by
  have htotal : Measurable (total (n := 2)) := by unfold total nullVec; fun_prop
  cases h₀ : i 0 <;> cases h₁ : i 1 <;> simp only [mixedChartLabel, h₀, h₁]
  all_goals first | exact measurable_const | exact
    (measurable_const.mul ((hf _).comp (htotal.prodMk measurable_mixedScalarAngle)))

theorem mixedChartLabel_zero_off_slot (f : Four → Angular) (p : Shell 2) (i : Spins 2)
    (hi : ∀ a : Hel, i ≠ ![sc, .inl a]) : mixedChartLabel f p i = 0 := by
  cases h₀ : i 0 with
  | inl a => simp [mixedChartLabel, h₀]
  | inr a =>
    cases h₁ : i 1 with
    | inr b => simp [mixedChartLabel, h₀, h₁]
    | inl b =>
      exfalso
      apply hi b
      funext j
      fin_cases j
      · cases a
        exact h₀
      · exact h₁

theorem mixedChartLabel_mixedTest {m δ : ℝ} (hδ : δ ≤ m / 2) (u : Angular) :
    mixedChartLabel (fun P a j => (restWeight m δ P : ℂ) * mixedChartSpin u P a j) =
      mixedTest m δ u := by
  let f : Four → Angular := fun P a j => (restWeight m δ P : ℂ) * mixedChartSpin u P a j
  have hchart (P : Four) (hP : P ∈ futureCone) (n : Angle) :
      mixedChartLabel f (boostedRestPair P n) = mixedTest m δ u (boostedRestPair P n) := by
    funext i
    cases h₀ : i 0 <;> cases h₁ : i 1
    case inr.inl b a =>
      have hi : i = ![sc, .inl a] := by
        funext j
        fin_cases j
        · cases b
          exact h₀
        · exact h₁
      rw [hi, mixedChartLabel_boosted f hP, mixedTest_boostedRestPair_slot hP m δ u n a,
        Complex.ofReal_mul, mul_assoc]
    all_goals simp [mixedChartLabel, mixedTest, h₀, h₁]
  funext p
  change mixedChartLabel f p = mixedTest m δ u p
  by_cases hP : total p ∈ futureCone
  · obtain ⟨n, hp⟩ := pair_has_restAngle p hP
    simpa only [← hp] using hchart (total p) hP n
  · have hz : restWeight m δ (total p) = 0 := by
      unfold restWeight
      apply ite_eq_right
      intro h
      exact hP (restBall_subset_futureCone hδ (Metric.mem_ball.mpr (by rwa [dist_eq_norm])))
    funext i
    cases h₀ : i 0 <;> cases h₁ : i 1 <;> simp [mixedChartLabel, mixedTest, h₀, h₁, f, hz]

/-- The unsymmetrized ordered label has twice the chart's squared norm.
This formula keeps the phase-space normalization in `mixedChartMeasure`. -/
theorem lintegral_mixedChartLabel_norm_sq (c : Constants) {f : Four → Angular}
    (hf : ∀ j, Measurable (fun z : Four × Angle => f z.1 z.2 j)) :
    (∫⁻ k, ENNReal.ofReal (∑ i, ‖cartesian c (mixedChartLabel f) k i‖ ^ 2)) =
      2 * ∫⁻ z : Four × Angle, ENNReal.ofReal (∑ j, ‖f z.1 z.2 j‖ ^ 2) ∂mixedChartMeasure := by
  let F (p : Shell 2) := ENNReal.ofReal (∑ i, ‖mixedChartLabel f p i‖ ^ 2)
  have hF : Measurable F :=
    (Finset.measurable_sum _ fun i _ => (measurable_mixedChartLabel hf i).norm.pow_const _).ennreal_ofReal
  have hcone : ∀ᵐ z : Four × Angle ∂mixedChartMeasure, z.1 ∈ futureCone :=
    Measure.ae_smul_measure (Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem isOpen_futureCone.measurableSet)) _
  rw [lintegral_occupationPacketMeasure_cartesian_norm_sq c 0 (measurable_mixedChartLabel hf)]
  change (∫⁻ p, F p ∂occupationPacketMeasure 0) = _
  rw [occupationPacketMeasure_two_chart, lintegral_map hF measurable_boostedRestPair,
    ← lintegral_const_mul' _ _ (by simp)]
  apply lintegral_congr_ae
  filter_upwards [hcone] with z hz
  change ENNReal.ofReal (∑ i, ‖mixedChartLabel f (boostedRestPair z.1 z.2) i‖ ^ 2) = _
  rw [sum_scalarTensor_slots _ (fun i hi => by rw [mixedChartLabel_zero_off_slot f _ i hi]; simp)]
  simp_rw [mixedChartLabel_boosted f hz, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Finset.mul_sum,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

/-- Measurable square-integrable sections with the physical tensor screen
produce admissible ordered packets at arbitrary timelike totals. -/
theorem mixedChartLabel_ordered (c : Constants) {f : Four → Angular}
    (hf : ∀ j, Measurable (fun z : Four × Angle => f z.1 z.2 j))
    (h₂ : (∫⁻ z : Four × Angle, ENNReal.ofReal (∑ j, ‖f z.1 z.2 j‖ ^ 2)
      ∂mixedChartMeasure) < ⊤)
    (hs : ∀ P ∈ futureCone, ∀ a, Screen (boostedRestPair P a 1) (Sum.elim (f P a) 0)) :
    Ordered (cartesian c (mixedChartLabel f)) := by
  refine ⟨fun i => ?_, ?_⟩
  · have hj : Measurable (fun k : Shell 2 => (jac c (c.hbar • k) : ℂ)) := by
      unfold jac
      fun_prop
    have hg : Measurable (fun k : Shell 2 => cartesian c (mixedChartLabel f) k i) :=
      ((measurable_mixedChartLabel hf i).comp (measurable_const_smul _)).div hj
    apply (memLp_two_iff_ofReal_sq hg).mpr
    calc
      _ ≤ ∫⁻ k, ENNReal.ofReal (∑ j, ‖cartesian c (mixedChartLabel f) k j‖ ^ 2) :=
        lintegral_mono fun k => ENNReal.ofReal_le_ofReal
          (Finset.single_le_sum (fun j _ => sq_nonneg ‖cartesian c (mixedChartLabel f) k j‖)
            (Finset.mem_univ i))
      _ < ⊤ := by
        rw [lintegral_mixedChartLabel_norm_sq c hf]
        exact ENNReal.mul_lt_top (by simp) h₂
  · have htimelike : ∀ᵐ p : Shell 2 ∂volume, total p ∈ futureCone :=
      (ae_occupationFirstPairTimelike 0).mono fun p hp => by
        rw [occupationFirstPairTimelike_zero] at hp
        exact hp
    have hscaled := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 2))
      c.quantum.ne').ae htimelike
    filter_upwards [hscaled] with k hk i j
    let p : Shell 2 := c.hbar • k
    have hp : total p ∈ futureCone := hk
    fin_cases j
    · have hz (a b : Axis) : cartesian c (mixedChartLabel f) k
          (Function.update i 0 (tt a b)) = 0 := by
        simp [cartesian, mixedChartLabel, tt]
      simp [Screen, hz]
    · change Screen (k 1) (fun a => cartesian c (mixedChartLabel f) k (Function.update i 1 a))
      cases h₀ : i 0 with
      | inl a =>
        have hz (b d : Axis) : cartesian c (mixedChartLabel f) k
            (Function.update i 1 (tt b d)) = 0 := by
          simp [cartesian, mixedChartLabel, tt, h₀]
        simp [Screen, hz]
      | inr a =>
        cases a
        obtain ⟨n, hn⟩ := pair_has_restAngle p hp
        have ha := mixedTest_angle_boostedRestPair (total p) hp n
        change mixedScalarAngle (boostedRestPair (total p) n) = n at ha
        rw [← hn] at ha
        let R : ℂ := (Real.sqrt 2 : ℂ) / jac c p
        have hentry (b d : Axis) : cartesian c (mixedChartLabel f) k
            (Function.update i 1 (tt b d)) = R * f (total p) n (b,d) := by
          have hi : Function.update i 1 (tt b d) = ![sc, .inl (b,d)] := by
            funext j
            fin_cases j
            · change Function.update i 1 (tt b d) 0 = sc
              rwa [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
            · exact Function.update_self 1 (tt b d) i
          rw [hi]
          change (Real.sqrt 2 : ℂ) * f (total p) (mixedScalarAngle p) (b,d) / jac c p = _
          rw [ha, mul_div_right_comm]
        have hlab : Screen (p 1) (Sum.elim (f (total p) n) 0) := by
          simpa only [← hn] using hs (total p) hp n
        have hw := screen_of_smul c.quantum.ne' (Boson.screen_smul R hlab)
        simp only [Screen, hentry]
        simpa only [Screen, Pi.smul_apply, smul_eq_mul, tt, Sum.elim_inl] using hw

end QG.Scalar.Scattering
