import QG.Scalar.Geometry.Dirichlet.Plancherel
import QG.Canonical.CarrierLabels
import QG.Boson.PlaneSquare

/-! The local position bound for changes of station, in the ordinary amplitude norm. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open ScalarModel QG.Scalar.Geometry
open QG.Boson (amplitude_valid component_sq_le)
open private realInverseAngular realInverseAngular_toLp_ae realInverseAngular_norm toLp_norm_sq
  from QG.Scalar.Geometry.Dirichlet.Plancherel

set_option autoImplicit false

private def unitMomentum : Set Space3 := ball 0 1

private def lowWeight : Space3 → ℝ :=
  unitMomentum.indicator (fun k => (Real.sqrt ‖k‖)⁻¹)

private theorem lowWeight_nonneg (k : Space3) : 0 ≤ lowWeight k :=
  indicator_nonneg (fun _ _ => by positivity) _

private theorem lowWeight_memLp : MemLp lowWeight 2 volume := by
  have hm : Measurable lowWeight := by
    unfold lowWeight
    exact (by fun_prop : Measurable (fun k : Space3 => (Real.sqrt ‖k‖)⁻¹)).indicator
      measurableSet_ball
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  have hball : IntegrableOn (fun k : Space3 => ‖k‖⁻¹) unitMomentum := by
    exact integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by norm_num)
      (Eventually.of_forall fun k => by simp [Real.rpow_neg_one]) (by fun_prop)
  have heq : (fun k => lowWeight k ^ 2) = unitMomentum.indicator (fun k => ‖k‖⁻¹) := by
    funext k
    by_cases hk : k ∈ unitMomentum <;>
      simp [lowWeight, hk, inv_pow, Real.sq_sqrt (norm_nonneg k)]
  rw [heq]
  exact hball.integrable_indicator measurableSet_ball

private theorem ordinaryComponent_bound {a : Amp} (ha : Amplitude a) (j : Component) :
    let g := fun k => ‖a k j‖ + ‖a (-k) j‖
    MemLp g 2 volume ∧ (∫ k, g k ^ 2) ≤ 4 * normAmp a ^ 2 := by
  intro g
  have hneg : MeasurePreserving (fun k : Space3 => -k) volume volume :=
    Measure.measurePreserving_neg volume
  have h₁ := (ha.1 j).norm
  have h₂ : MemLp (fun k => ‖a (-k) j‖) 2 volume := h₁.comp_measurePreserving hneg
  have hg : MemLp g 2 volume := h₁.add h₂
  have hi₁ := (memLp_two_iff_integrable_sq h₁.aestronglyMeasurable).1 h₁
  have hi₂ := (memLp_two_iff_integrable_sq h₂.aestronglyMeasurable).1 h₂
  have hflip : (∫ k, ‖a (-k) j‖ ^ 2) = ∫ k, ‖a k j‖ ^ 2 :=
    hneg.integral_comp (Homeomorph.neg Space3).measurableEmbedding (fun k => ‖a k j‖ ^ 2)
  refine ⟨hg, ?_⟩
  calc
    _ ≤ ∫ k, 2 * ‖a k j‖ ^ 2 + 2 * ‖a (-k) j‖ ^ 2 := by
      apply integral_mono ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).1 hg)
        ((hi₁.const_mul 2).add (hi₂.const_mul 2))
      intro k
      dsimp [g]
      nlinarith [sq_nonneg (‖a k j‖ - ‖a (-k) j‖)]
    _ ≤ 4 * normAmp a ^ 2 := by
      rw [integral_add (hi₁.const_mul 2) (hi₂.const_mul 2), integral_const_mul,
        integral_const_mul, hflip]
      linarith only [component_sq_le j ha]

private def positionSpectrum (y : Amp) (j : Component) (k : Space3) : ℂ :=
  (y k j + realMate y k j) / (Real.sqrt 2 * ‖k‖ : ℝ)

private theorem positionSpectrum_integrable {y : Amp} (hy : SmoothEnergy y) (j : Component) :
    Integrable (positionSpectrum y j) := by
  have h := (positionDerivative_spectrum (a := []) (m := 2) (by simp) hy j).1
  apply (spectrum_integrable (hy 2) h 1 j).congr
  exact .of_forall fun k => by
    simp [positionSpectrum, positionFourierWeight, spatialWeight, div_eq_mul_inv, mul_comm]

private theorem positionSpectrum_norm_le (c : Constants) (w : Label) (j : Component) (k : Space3) :
    ‖positionSpectrum (energyData c w) j k‖ ≤
      Real.sqrt c.hbar * ((Real.sqrt ‖k‖)⁻¹ *
        (‖amplitude c.hbar w k j‖ + ‖amplitude c.hbar w (-k) j‖)) := by
  by_cases hk : k = 0
  · simp [hk, positionSpectrum]
  have hn : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hr : 0 < Real.sqrt ‖k‖ := Real.sqrt_pos.2 hn
  have ht : (1 : ℝ) ≤ Real.sqrt 2 := by norm_num
  have hfactor : Real.sqrt (c.hbar * ‖k‖) / (Real.sqrt 2 * ‖k‖) ≤
      Real.sqrt c.hbar * (Real.sqrt ‖k‖)⁻¹ := by
    rw [Real.sqrt_mul c.quantum.le]
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      Real.sqrt c.hbar * Real.sqrt ‖k‖ =
          (Real.sqrt c.hbar * (Real.sqrt ‖k‖)⁻¹) * ‖k‖ := by
        calc
          _ = (Real.sqrt c.hbar * (Real.sqrt ‖k‖)⁻¹) *
                (Real.sqrt ‖k‖ * Real.sqrt ‖k‖) := by
            rw [mul_assoc, ← mul_assoc (Real.sqrt ‖k‖)⁻¹, inv_mul_cancel₀ hr.ne', one_mul]
          _ = _ := by rw [← pow_two, Real.sq_sqrt hn.le]
      _ ≤ (Real.sqrt c.hbar * (Real.sqrt ‖k‖)⁻¹) * (Real.sqrt 2 * ‖k‖) := by
        gcongr
        exact le_mul_of_one_le_left hn.le ht
  rw [positionSpectrum, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    realMate]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)).trans ?_
  rw [Complex.norm_conj]
  simp only [energyData, toEnergy, weightedAmp, Pi.smul_apply, norm_smul, norm_neg,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_add]
  rw [mul_div_right_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hfactor (add_nonneg (norm_nonneg _) (norm_nonneg _))

private theorem inverseReal_le_normIntegral (F : Space3 → ℂ) (x : Space3) :
    |inverseReal F x| ≤ (2 * Real.pi) ^ (-3 / 2 : ℝ) * ∫ k, ‖F k‖ := by
  rw [inverseReal, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left
    ((Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq ?_))
    (by positivity)
  congr 1
  funext k
  rw [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul]

private theorem inverseReal_add_integrable {F G : Space3 → ℂ} (hF : Integrable F)
    (hG : Integrable G) (x : Space3) :
    inverseReal (F + G) x = inverseReal F x + inverseReal G x := by
  have hker {A : Space3 → ℂ} (hA : Integrable A) :
      Integrable (fun k => cis ⟪k, x⟫_ℝ * A k) := by
    have hm : Continuous (fun k : Space3 => cis ⟪k, x⟫_ℝ) := by
      unfold cis
      fun_prop
    refine hA.mono (hm.aestronglyMeasurable.mul hA.aestronglyMeasurable) (ae_of_all _ fun k => ?_)
    rw [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul]
  simp only [inverseReal, Pi.add_apply, mul_add]
  rw [integral_add (hker hF) (hker hG), Complex.add_re, mul_add]

private theorem inverseReal_sq_bound {F : Space3 → ℂ} (h₁ : Integrable F)
    (h₂ : MemLp F 2 volume) :
    Integrable (fun x => (inverseReal F x)^2) ∧
      (∫ x, (inverseReal F x)^2) ≤ ∫ k, ‖F k‖ ^ 2 := by
  let V := realInverseAngular (h₂.toLp F)
  have hV : MemLp (inverseReal F) 2 volume :=
    (Lp.memLp V).ae_eq (realInverseAngular_toLp_ae h₁ h₂)
  refine ⟨(memLp_two_iff_integrable_sq hV.aestronglyMeasurable).1 hV, ?_⟩
  have he : (∫ x, (inverseReal F x)^2) = ‖V‖ ^ 2 := by
    rw [← Lp.toLp_coeFn V (Lp.memLp V), toLp_norm_sq]
    apply integral_congr_ae
    filter_upwards [realInverseAngular_toLp_ae h₁ h₂] with x hx
    change (inverseReal F x)^2 = ‖V x‖ ^ 2
    rw [hx, Real.norm_eq_abs, sq_abs]
  rw [he, ← toLp_norm_sq h₂]
  exact pow_le_pow_left₀ (norm_nonneg _) (realInverseAngular_norm _) 2

/-- The spatial position mass is bounded on each ball by the ordinary
amplitude mass, uniformly over labels and components. -/
theorem stationChange_position (c : Constants) {b : ℝ} (hb : 0 < b) :
    ∃ L > (0:ℝ), ∀ (w : Label) (j : Component),
      (∫ x in Metric.ball (0:Space3) b, (position (energyData c w) j x)^2) ≤
        L * normAmp (amplitude c.hbar w)^2 := by
  let C := Real.sqrt c.hbar
  let D := (2 * Real.pi) ^ (-3 / 2 : ℝ) * C * Real.sqrt (∫ k, lowWeight k ^ 2) * 2
  let E := ball (0 : Space3) b
  let V := volume.real E
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume (0 : Space3) hb).ne'
    measure_ball_lt_top.ne
  refine ⟨1 + (2 * V * D ^ 2 + 8 * C ^ 2), by positivity, ?_⟩
  intro w j
  let a := amplitude c.hbar w
  let g := fun k => ‖a k j‖ + ‖a (-k) j‖
  let A := normAmp a
  let F := positionSpectrum (energyData c w) j
  let F₀ := unitMomentum.indicator F
  let F₁ := unitMomentumᶜ.indicator F
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hg₀ (k : Space3) : 0 ≤ g k := add_nonneg (norm_nonneg _) (norm_nonneg _)
  obtain ⟨hg, hgSq⟩ := ordinaryComponent_bound (amplitude_valid c.quantum w) j
  change MemLp g 2 volume at hg
  change (∫ k, g k ^ 2) ≤ 4 * A ^ 2 at hgSq
  have hy := QG.Canonical.CarrierLabels.smoothLabels c w
  have hF : Integrable F := positionSpectrum_integrable hy j
  have hF₀ : Integrable F₀ := hF.indicator measurableSet_ball
  have hF₁ : Integrable F₁ := hF.indicator measurableSet_ball.compl
  have hpoint (k : Space3) : ‖F k‖ ≤ C * ((Real.sqrt ‖k‖)⁻¹ * g k) :=
    positionSpectrum_norm_le c w j k
  have hlo (k : Space3) : ‖F₀ k‖ ≤ C * (lowWeight k * g k) := by
    by_cases hk : k ∈ unitMomentum
    · simpa [F₀, lowWeight, hk] using hpoint k
    · simp [F₀, lowWeight, hk]
  have hhi (k : Space3) : ‖F₁ k‖ ≤ C * g k := by
    by_cases hk : k ∈ unitMomentum
    · simpa [F₁, hk] using mul_nonneg hC (hg₀ k)
    · have hn : 1 ≤ ‖k‖ := le_of_not_gt (by simpa [unitMomentum, mem_ball] using hk)
      have hi : (Real.sqrt ‖k‖)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt hn)
      simp [F₁, hk]
      exact (hpoint k).trans
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hg₀ k) hi) hC)
  have hlow (x : Space3) : |inverseReal F₀ x| ≤ D * A := by
    have hlInt := (lowWeight_memLp.integrable_mul hg).const_mul C
    have hCS : (∫ k, lowWeight k * g k) ≤
        Real.sqrt (∫ k, lowWeight k ^ 2) * Real.sqrt (∫ k, g k ^ 2) := by
      have hp : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
      have hl' : MemLp lowWeight (ENNReal.ofReal (2 : ℝ)) volume := hp.symm ▸ lowWeight_memLp
      have hg' : MemLp g (ENNReal.ofReal (2 : ℝ)) volume := hp.symm ▸ hg
      have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (ae_of_all _ lowWeight_nonneg) (ae_of_all _ hg₀) hl' hg'
      simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using h
    have hroot : Real.sqrt (∫ k, g k ^ 2) ≤ 2 * A := by
      refine (Real.sqrt_le_sqrt hgSq).trans_eq ?_
      rw [show 4 * A ^ 2 = (2 * A) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    refine (inverseReal_le_normIntegral F₀ x).trans ?_
    calc
      _ ≤ (2 * Real.pi) ^ (-3 / 2 : ℝ) *
          (C * (Real.sqrt (∫ k, lowWeight k ^ 2) * (2 * A))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          _ ≤ ∫ k, C * (lowWeight k * g k) := integral_mono hF₀.norm hlInt hlo
          _ ≤ _ := by
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left
              (hCS.trans (mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _))) hC
      _ = _ := by unfold D; ring
  have hgC : MemLp (fun k => C * g k) 2 volume := hg.const_mul C
  have hF₁Lp : MemLp F₁ 2 volume := hgC.mono' hF₁.aestronglyMeasurable (ae_of_all _ hhi)
  obtain ⟨hhiInt, hhiPlancherel⟩ := inverseReal_sq_bound hF₁ hF₁Lp
  have hhiSq : (∫ x, (inverseReal F₁ x)^2) ≤ 4 * C ^ 2 * A ^ 2 := by
    refine hhiPlancherel.trans ?_
    calc
      _ ≤ ∫ k, (C * g k)^2 := by
        apply integral_mono ((memLp_two_iff_integrable_sq_norm hF₁Lp.aestronglyMeasurable).1 hF₁Lp)
          ((memLp_two_iff_integrable_sq hgC.aestronglyMeasurable).1 hgC)
        intro k
        exact pow_le_pow_left₀ (norm_nonneg _) (hhi k) 2
      _ ≤ 4 * C ^ 2 * A ^ 2 := by
        simp_rw [mul_pow, integral_const_mul]
        calc
          _ ≤ C ^ 2 * (4 * A ^ 2) := mul_le_mul_of_nonneg_left hgSq (sq_nonneg _)
          _ = _ := by ring
  have hsplit (x : Space3) : position (energyData c w) j x = inverseReal F₀ x + inverseReal F₁ x := by
    have he : F₀ + F₁ = F := by
      funext k
      by_cases hk : k ∈ unitMomentum <;> simp [F₀, F₁, hk]
    rw [← inverseReal_add_integrable hF₀ hF₁, he]
    rfl
  have hpos : IntegrableOn (fun x => (position (energyData c w) j x)^2) E :=
    (((QG.Canonical.Energy.position_smooth hy j).continuous.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 b)).mono_set ball_subset_closedBall
  have hiE : IntegrableOn (fun x => 2 * (inverseReal F₁ x)^2) E := (hhiInt.const_mul 2).integrableOn
  have hconst : IntegrableOn (fun _ : Space3 => 2 * (D * A)^2) E :=
    integrableOn_const measure_ball_lt_top.ne
  have hE : (∫ x in E, (inverseReal F₁ x)^2) ≤ ∫ x, (inverseReal F₁ x)^2 :=
    integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun _ => sq_nonneg _)) hhiInt
  change (∫ x in E, (position (energyData c w) j x)^2) ≤ _ * A ^ 2
  calc
    _ ≤ ∫ x in E, 2 * (D * A)^2 + 2 * (inverseReal F₁ x)^2 := by
      apply integral_mono hpos (hconst.add hiE)
      intro x
      change (position (energyData c w) j x)^2 ≤ 2 * (D * A)^2 + 2 * (inverseReal F₁ x)^2
      rw [hsplit]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hlow x) 2
      rw [sq_abs] at hsq
      nlinarith [sq_nonneg (inverseReal F₀ x - inverseReal F₁ x)]
    _ = V * (2 * (D * A)^2) + 2 * (∫ x in E, (inverseReal F₁ x)^2) := by
      rw [integral_add hconst hiE, integral_const, smul_eq_mul, integral_const_mul]
      simp [V, measureReal_def, Measure.restrict_apply MeasurableSet.univ]
    _ ≤ V * (2 * (D * A)^2) + 2 * (4 * C ^ 2 * A ^ 2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (hE.trans hhiSq) (by norm_num : (0 : ℝ) ≤ 2)) _
    _ ≤ (1 + (2 * V * D ^ 2 + 8 * C ^ 2)) * A ^ 2 := by
      nlinarith only [sq_nonneg A]

end QG.Scalar.Measurements.Stations
