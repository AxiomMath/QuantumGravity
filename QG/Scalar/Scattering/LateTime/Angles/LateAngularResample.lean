import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationChart
import QG.Scalar.Scattering.Collision.Mixed.MixedSpectatorFibre
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornPhase

/-! Pair resampling transports a uniform angular bound to a fixed total fibre. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

open private occupationFibreMeasure_finite from QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpectatorMeasure

private local instance : IsFiniteMeasure phaseTwo :=
  ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

private theorem lateAngularResample_measure (m : ℕ) (P : Four) :
    MeasurePreserving (fun z : Shell (2+m) × Angle => replacePair z.1 z.2)
      ((occupationFibreMeasure m P).prod phaseTwo) ((phaseTwo univ) • occupationFibreMeasure m P) := by
  let μ := occupationFibreMeasure m P
  let : IsFiniteMeasure μ := occupationFibreMeasure_finite m P
  have hm := measurable_replacePair m
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  let f : Shell (2+m) → ℝ≥0∞ := s.indicator 1
  have hf : Measurable f := measurable_one.indicator hs
  have htest : Measurable (fun p : Shell (2+m) => ∫⁻ a, f (replacePair p a) ∂phaseTwo) :=
    (hf.comp hm).lintegral_prod_right'
  calc
    _ = ∫⁻ p, f p ∂Measure.map (fun z : Shell (2+m) × Angle => replacePair z.1 z.2) (μ.prod phaseTwo) :=
      (lintegral_indicator_one hs).symm
    _ = ∫⁻ p, ∫⁻ a, f (replacePair p a) ∂phaseTwo ∂μ := by
      rw [lintegral_map hf hm]
      exact lintegral_prod (fun z : Shell (2+m) × Angle => f (replacePair z.1 z.2))
        (hf.comp hm).aemeasurable
    _ = phaseTwo univ * ∫⁻ p, f p ∂μ := by
      rw [lintegral_occupationFibreMeasure m P htest, occupationFibreIntegral_replacePair m P hf,
        lintegral_occupationFibreMeasure m P hf]
    _ = _ := by
      rw [show (∫⁻ p, f p ∂μ) = μ s from lintegral_indicator_one hs, Measure.smul_apply, smul_eq_mul]

private theorem lateAngularResample_unchanged {m : ℕ} (q : Shell (2+m)) (x : Angle)
    (k : Fin (2+m)) (h₀ : k ≠ (0 : Fin 2).castAdd m)
    (h₁ : k ≠ (1 : Fin 2).castAdd m) : replacePair q x k = q k := by
  refine Fin.addCases (fun j hj₀ hj₁ => ?_) (fun j _ _ => ?_) k h₀ h₁
  · fin_cases j
    · exact (hj₀ rfl).elim
    · exact (hj₁ rfl).elim
  · simp only [replacePair, Fin.append_right]

private theorem lateAngularResample_mass (m : ℕ) {P : Four}
    (hP : P ∈ futureCone) (he : P.1 ≤ 1) :
    (occupationFibreMeasure m P).real univ ≤ (occupationRestMeasure m).real univ := by
  have hM := (invariantMass_pos_of_future P hP).le
  have hE : 0 < P.1 := (norm_nonneg _).trans_lt hP
  have hME : invariantMass P ≤ P.1 := by
    apply (sq_le_sq₀ hM hE.le).mp
    rw [invariantMass_sq_of_future P hP]
    exact sub_le_self _ (sq_nonneg _)
  rw [measureReal_def, measureReal_def, occupationFibreMeasure_shellEquiv m P hP,
    Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (fixedTotalShellEquiv m P hP).measurable MeasurableSet.univ,
    preimage_univ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hM _)]
  exact mul_le_of_le_one_left ENNReal.toReal_nonneg (pow_le_one₀ hM (hME.trans he))

theorem late_angular_resample {m : ℕ} {P : Four} (hP : P ∈ futureCone) (he : P.1 ≤ 1)
    {i j : Fin (2+m)} (hij : i ≠ j) (F : Shell (2+m) → ℂ) (hF : Measurable F)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ Q ∈ futureCone, Q.1 ≤ 1 → ∀ p : Angle → Shell (2+m), Measurable p →
      (∀ x, total (p x) = P) → (∀ x, p x i = boostedRestPair Q x 0) →
      (∀ x, p x j = boostedRestPair Q x 1) →
      (∀ x y k, k ≠ i → k ≠ j → p x k = p y k) →
      ‖∫ x, F (p x) ∂phaseTwo‖ ≤ phaseTwo.real univ*B) :
    ‖∫ u, F u ∂occupationFibreMeasure m P‖ ≤ (occupationRestMeasure m).real univ*B := by
  let μ := occupationFibreMeasure m P
  let : IsFiniteMeasure μ := occupationFibreMeasure_finite m P
  by_cases hFI : Integrable F μ
  swap
  · rw [integral_undef hFI,norm_zero]
    exact mul_nonneg measureReal_nonneg hB
  let i₀ := (0 : Fin 2).castAdd m
  let i₁ := (1 : Fin 2).castAdd m
  have h01 : i₀ ≠ i₁ := by intro e; have he' := congrArg Fin.val e; contradiction
  let ρ := Equiv.swap i i₀
  let σ := ρ.trans (Equiv.swap (ρ j) i₁)
  have hρi : ρ i = i₀ := Equiv.swap_apply_left _ _
  have hρj : i₀ ≠ ρ j := fun e => hij (ρ.injective (hρi.trans e))
  have hσi : σ i = i₀ := by
    change Equiv.swap (ρ j) i₁ (ρ i) = i₀
    rw [hρi, Equiv.swap_apply_of_ne_of_ne hρj h01]
  have hσj : σ j = i₁ := Equiv.swap_apply_left _ _
  have hσ := occupationFibreMeasure_perm_preserving m hP σ
  let Fσ (q : Shell (2+m)) := F (q ∘ σ)
  have hFσ : Measurable Fσ := hF.comp hσ.measurable
  have hFIσ : Integrable Fσ μ := hσ.integrable_comp_of_integrable hFI
  have hFint : (∫ q, Fσ q ∂μ) = ∫ q, F q ∂μ := by
    calc
      _ = ∫ q, F q ∂Measure.map (fun p : Shell (2+m) => p ∘ σ) μ :=
        (integral_map hσ.measurable.aemeasurable (hσ.map_eq.symm ▸ hF.aestronglyMeasurable)).symm
      _ = _ := by rw [hσ.map_eq]
  have hR := lateAngularResample_measure m P
  let G (z : Shell (2+m) × Angle) := Fσ (replacePair z.1 z.2)
  have hGI : Integrable G (μ.prod phaseTwo) :=
    hR.integrable_comp_of_integrable (hFIσ.smul_measure (measure_lt_top phaseTwo univ).ne)
  have hEqual : (∫ q, ∫ x, G (q,x) ∂phaseTwo ∂μ) =
      phaseTwo.real univ • (∫ q, F q ∂μ) := by
    calc
      _ = ∫ z, G z ∂μ.prod phaseTwo := (integral_prod _ hGI).symm
      _ = ∫ q, Fσ q ∂((phaseTwo univ) • μ) := by
        rw [← hR.map_eq]
        exact (integral_map hR.measurable.aemeasurable (hFσ.aestronglyMeasurable :
          AEStronglyMeasurable Fσ (Measure.map
            (fun z : Shell (2+m) × Angle => replacePair z.1 z.2) (μ.prod phaseTwo)))).symm
      _ = _ := by rw [integral_smul_measure, hFint, measureReal_def]
  have hBound : ∀ᵐ q ∂μ, ‖∫ x, G (q,x) ∂phaseTwo‖ ≤ phaseTwo.real univ*B := by
    filter_upwards [ae_occupationFibre_activePair_future m P, ae_occupationFibreMeasure_total m P]
      with q hQ hTotal
    let Q := total (activePair q)
    let spectators (k : Fin m) := q (k.natAdd 2)
    have hAppend : Fin.append (activePair q) spectators = q := by
      funext k
      refine Fin.addCases (fun l => ?_) (fun l => ?_) k
      · simp only [Fin.append_left,activePair]
      · simp only [Fin.append_right,spectators]
    have hSplit : Q + total spectators = P := by
      rw [← total_append, hAppend, hTotal]
    have hEnergy : Q.1 ≤ 1 := by
      have hn : 0 ≤ (total spectators).1 := by
        simp only [total,nullVec,Prod.fst_sum]
        positivity
      have h := congrArg Prod.fst hSplit
      change Q.1 + (total spectators).1 = P.1 at h
      linarith only [h,hn,he]
    let p (x : Angle) := replacePair q x ∘ σ
    have hp : Measurable p := by
      have hrepl := (measurable_replacePair m).comp
        (measurable_const.prodMk measurable_id : Measurable (fun x : Angle => (q,x)))
      exact hσ.measurable.comp hrepl
    have hpTotal (x : Angle) : total (p x) = P := by
      rw [show p x = replacePair q x ∘ σ from rfl, total_perm, replacePair, total_append,
        total_boostedRestPair _ hQ]
      exact hSplit
    have hpi (x : Angle) : p x i = boostedRestPair Q x 0 := by
      simp only [p,Q,Function.comp_apply,hσi,i₀,replacePair,Fin.append_left]
    have hpj (x : Angle) : p x j = boostedRestPair Q x 1 := by
      simp only [p,Q,Function.comp_apply,hσj,i₁,replacePair,Fin.append_left]
    have hElse (x y : Angle) (k : Fin (2+m)) (hki : k ≠ i) (hkj : k ≠ j) : p x k = p y k := by
      have hk₀ : σ k ≠ i₀ := fun e => hki (σ.injective (e.trans hσi.symm))
      have hk₁ : σ k ≠ i₁ := fun e => hkj (σ.injective (e.trans hσj.symm))
      simp only [p,Function.comp_apply,lateAngularResample_unchanged q _ (σ k) hk₀ hk₁]
    exact h Q hQ hEnergy p hp hpTotal hpi hpj hElse
  have hV : 0 < phaseTwo.real univ := by rw [phaseTwo_real_univ_eq]; positivity
  have hResult := norm_integral_le_of_norm_le_const (μ := μ) hBound
  rw [hEqual,norm_smul,Real.norm_of_nonneg hV.le] at hResult
  apply le_of_mul_le_mul_left _ hV
  calc
    _ ≤ (phaseTwo.real univ*B) * μ.real univ := hResult
    _ = phaseTwo.real univ * (μ.real univ*B) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (lateAngularResample_mass m hP he) hB) hV.le

end QG.Scalar.Scattering
