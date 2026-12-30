import QG.Scalar.Fields.Energy.Traces.RoundedResidual
import QG.Scalar.Fields.Energy.Traces.FittedEnergy
import QG.Scalar.Fields.Occupation.SpatialEnergy
import Mathlib.MeasureTheory.Measure.Sub

/-! The rounded fractional form bound from the positive residual and fitted columns. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Fields
open ScalarModel BH Boson Recognition

variable {H : Hilbert}

/-- The residual vector supplies the difference of the two finite scalar laws. -/
theorem roundedResidual_law_add (A : Spectrum H) (P T : Op H)
    (hP : IsSelfAdjoint P) (hPP : IsIdempotentElem P) (hle : T.adjoint * T ≤ P)
    (hPevent : ∀ s : Set ℝ, MeasurableSet s → Commute P (A.P s))
    (hTevent : ∀ s : Set ℝ, MeasurableSet s → Commute T (A.P s)) (v : H.E) :
    A.law (P v) = A.law (roundedResidual P T v) + A.law (T v) := by
  let L := roundedResidual P T
  let := A.finite (P v)
  let := A.finite (L v)
  let := A.finite (T v)
  change A.law (P v) = A.law (L v) + A.law (T v)
  apply finiteMeasureExt
  intro s hs
  have hp : A.P s (P v) = P (A.P s v) := DFunLike.congr_fun (hPevent s hs).eq.symm v
  have ht : A.P s (T v) = T (A.P s v) := DFunLike.congr_fun (hTevent s hs).eq.symm v
  have hl : A.P s (L v) = L (A.P s v) := DFunLike.congr_fun
    (roundedResidual_event_commute A P T hPevent hTevent s hs).eq.symm v
  rw [measureReal_add_apply, A.mass _ _ hs, A.mass _ _ hs, A.mass _ _ hs, hp, ht, hl]
  have h := roundedResidual_norm_sq P T hP hPP hle (A.P s v)
  change ‖L (A.P s v)‖ ^ 2 = _ at h
  linarith only [h]

theorem roundedResidual_law_le (A : Spectrum H) (P T : Op H)
    (hP : IsSelfAdjoint P) (hPP : IsIdempotentElem P) (hle : T.adjoint * T ≤ P)
    (hPevent : ∀ s : Set ℝ, MeasurableSet s → Commute P (A.P s))
    (hTevent : ∀ s : Set ℝ, MeasurableSet s → Commute T (A.P s)) (v : H.E) :
    A.law (T v) ≤ A.law (P v) := by
  rw [roundedResidual_law_add A P T hP hPP hle hPevent hTevent v]
  exact Measure.le_add_left le_rfl

theorem roundedResidual_law_sub (A : Spectrum H) (P T : Op H)
    (hP : IsSelfAdjoint P) (hPP : IsIdempotentElem P) (hle : T.adjoint * T ≤ P)
    (hPevent : ∀ s : Set ℝ, MeasurableSet s → Commute P (A.P s))
    (hTevent : ∀ s : Set ℝ, MeasurableSet s → Commute T (A.P s)) (v : H.E) :
    A.law (P v) - A.law (T v) = A.law (roundedResidual P T v) := by
  let := A.finite (T v)
  rw [roundedResidual_law_add A P T hP hPP hle hPevent hTevent v, Measure.add_sub_cancel]

/-- The extended first moment of the positive difference law is the square sum
of the residual rows, with no finiteness assumption. -/
theorem roundedResidual_law_sub_lintegral (A : Spectrum H) (hA : A.nonnegative)
    (P T : Op H) (hP : IsSelfAdjoint P) (hPP : IsIdempotentElem P) (hle : T.adjoint * T ≤ P)
    (hPevent : ∀ s : Set ℝ, MeasurableSet s → Commute P (A.P s))
    (hTevent : ∀ s : Set ℝ, MeasurableSet s → Commute T (A.P s)) (v : H.E) :
    (∫⁻ e, ENNReal.ofReal e ∂(A.law (P v) - A.law (T v))) =
      ∑' j, ENNReal.ofReal (‖(spectralRootRow A j * roundedResidual P T) v‖ ^ 2) := by
  rw [roundedResidual_law_sub A P T hP hPP hle hPevent hTevent v]
  exact (spectralRootRow_lintegral A hA (roundedResidual P T v)).symm

/-- On the retained unit-and-above support, the residual controls every power at most one. -/
theorem roundedResidual_law_sub_power_le_retained (A : Spectrum H) (hA : A.nonnegative)
    (P T : Op H) (hP : IsSelfAdjoint P) (hPP : IsIdempotentElem P) (hle : T.adjoint * T ≤ P)
    (hPevent : ∀ s : Set ℝ, MeasurableSet s → Commute P (A.P s))
    (hTevent : ∀ s : Set ℝ, MeasurableSet s → Commute T (A.P s)) {v : H.E} {p : ℝ} (hp : p ≤ 1)
    (hv : ∀ᵐ e ∂A.law (P v), 1 ≤ e) :
    (∫⁻ e, ENNReal.ofReal (e ^ p) ∂(A.law (P v) - A.law (T v))) ≤
      ∑' j, ENNReal.ofReal (‖(spectralRootRow A j * roundedResidual P T) v‖ ^ 2) := by
  rw [← roundedResidual_law_sub_lintegral A hA P T hP hPP hle hPevent hTevent v]
  apply lintegral_mono_ae
  filter_upwards [ae_mono Measure.sub_le hv] with e he
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_self_of_one_le he hp)

private theorem law_univ (A : Spectrum H) (v : H.E) :
    A.law v Set.univ = ENNReal.ofReal (‖v‖ ^ 2) := by
  let := A.finite v
  rw [← lawMass A v, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Without a lower support cutoff, the small-energy contribution costs at most
the squared norm on the initial projection. -/
theorem roundedResidual_law_sub_power_le (A : Spectrum H) (hA : A.nonnegative)
    (P T : Op H) (hP : IsSelfAdjoint P) (hPP : IsIdempotentElem P) (hle : T.adjoint * T ≤ P)
    (hPevent : ∀ s : Set ℝ, MeasurableSet s → Commute P (A.P s))
    (hTevent : ∀ s : Set ℝ, MeasurableSet s → Commute T (A.P s)) (v : H.E)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (∫⁻ e, ENNReal.ofReal (e ^ p) ∂(A.law (P v) - A.law (T v))) ≤
      ENNReal.ofReal (‖P v‖ ^ 2) +
        ∑' j, ENNReal.ofReal (‖(spectralRootRow A j * roundedResidual P T) v‖ ^ 2) := by
  let L := roundedResidual P T
  rw [roundedResidual_law_sub A P T hP hPP hle hPevent hTevent v]
  change (∫⁻ e, ENNReal.ofReal (e ^ p) ∂A.law (L v)) ≤ _
  calc
    _ ≤ ∫⁻ e, 1 + ENNReal.ofReal e ∂A.law (L v) := by
      apply lintegral_mono_ae
      filter_upwards [positiveAE hA (L v)] with e he
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one he]
      apply ENNReal.ofReal_le_ofReal
      by_cases h : e ≤ 1
      · exact (Real.rpow_le_one he h hp₀).trans (le_add_of_nonneg_right he)
      · exact (Real.rpow_le_self_of_one_le (le_of_not_ge h) hp₁).trans
          (le_add_of_nonneg_left zero_le_one)
    _ = ENNReal.ofReal (‖L v‖ ^ 2) +
        ∑' j, ENNReal.ofReal (‖(spectralRootRow A j * L) v‖ ^ 2) := by
      rw [lintegral_add_left measurable_const, lintegral_const, one_mul, law_univ,
        ← spectralRootRow_lintegral A hA (L v)]
      rfl
    _ ≤ _ := by
      refine add_le_add ?_ le_rfl
      apply ENNReal.ofReal_le_ofReal
      exact (roundedResidual_norm_sq P T hP hPP hle v).trans_le (sub_le_self _ (sq_nonneg _))

/-- Composing a supported contraction with a contraction preserves the defect bound. -/
theorem roundedResidual_comp_le (P Q G : Op H) (hQ : Q.adjoint * Q ≤ P)
    (hG : G.adjoint * G ≤ 1) : (G * Q).adjoint * (G * Q) ≤ P := by
  change star (G * Q) * (G * Q) ≤ P
  rw [star_mul]
  calc
    (star Q * star G) * (G * Q) = star Q * (star G * G) * Q := by simp only [mul_assoc]
    _ ≤ star Q * 1 * Q := star_left_conjugate_le_conjugate hG Q
    _ ≤ P := by simpa only [mul_one, ContinuousLinearMap.star_eq_adjoint] using hQ

/-- The two residual families in a compression add to the single defect of the
composition, row by row. -/
theorem roundedResidual_row_split (A : Spectrum H) (P Q G : Op H)
    (hP : IsSelfAdjoint P) (hPP : IsIdempotentElem P) (hQ : Q.adjoint * Q ≤ P)
    (hG : G.adjoint * G ≤ 1)
    (hPevent : ∀ s : Set ℝ, MeasurableSet s → Commute P (A.P s))
    (hQevent : ∀ s : Set ℝ, MeasurableSet s → Commute Q (A.P s))
    (hGevent : ∀ s : Set ℝ, MeasurableSet s → Commute G (A.P s)) (j : ℕ) (v : H.E) :
    ‖(spectralRootRow A j * roundedResidual P (G * Q)) v‖ ^ 2 =
      ‖(spectralRootRow A j * roundedResidual P Q) v‖ ^ 2 +
        ‖(spectralRootRow A j * roundedResidual 1 G) (Q v)‖ ^ 2 := by
  have hTevent (s : Set ℝ) (hs : MeasurableSet s) : Commute (G * Q) (A.P s) :=
    ((hGevent s hs).symm.mul_right (hQevent s hs).symm).symm
  have hOne : IsIdempotentElem (1 : Op H) := one_mul 1
  rw [roundedResidual_row_norm_sq A P (G * Q) hP hPP (roundedResidual_comp_le P Q G hQ hG)
    hPevent hTevent,
    roundedResidual_row_norm_sq A P Q hP hPP hQ hPevent hQevent,
    roundedResidual_row_norm_sq A 1 G (IsSelfAdjoint.one _) hOne hG
      (fun s _ => Commute.one_left (A.P s)) hGevent]
  simp only [one_apply_eq_self, mul_apply_eq_comp]
  abel

variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule} {b : Guard.Cut x s J}

/-- A nonnegative power of the rounded label is dominated by the same
power of the mass-normalized free label, including infinite moments. -/
theorem roundedPower_le_freePower (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (v : x.H.E) {p : ℝ} (hp : 0 ≤ p) :
    (∫⁻ e, ENNReal.ofReal (e ^ p) ∂((roundedObservable c).spectral S).law v) ≤
      ∫⁻ e, ENNReal.ofReal ((e / c.mass) ^ p) ∂x.F.energy.law v := by
  let A := roundedObservable c
  let F := ShellObservable.charge c.hbar
  have hAmeas : Measurable (fun e : ℝ => ENNReal.ofReal (e ^ p)) :=
    (measurable_id.pow_const p).ennreal_ofReal
  have hFmeas : Measurable (fun e : ℝ => ENNReal.ofReal ((e / c.mass) ^ p)) :=
    ((measurable_id.div_const c.mass).pow_const p).ennreal_ofReal
  rw [hF]
  change (∫⁻ e, ENNReal.ofReal (e ^ p) ∂(A.spectral S).law v) ≤
    ∫⁻ e, ENNReal.ofReal ((e / c.mass) ^ p) ∂((F.spectral S).law v).map Prod.fst
  rw [lintegral_map hFmeas measurable_fst, A.spectral_law, F.spectral_law,
    lintegral_sum_measure, lintegral_sum_measure]
  apply ENNReal.tsum_le_tsum
  intro i
  have hFmeas' : Measurable (fun a : Four => ENNReal.ofReal ((a.1 / c.mass) ^ p)) :=
    hFmeas.comp measurable_fst
  rw [lintegral_map hAmeas (A.label_measurable i),
    lintegral_map hFmeas' (F.label_measurable i)]
  apply lintegral_mono
  intro k
  apply ENNReal.ofReal_le_ofReal
  change Guard.A c k ^ p ≤ ((freeTotal c.hbar k).1 / c.mass) ^ p
  rw [freeTotal_div_mass]
  apply Real.rpow_le_rpow _ (guardA_bounds c k).2.1 hp
  change 0 ≤ ∑ i, rounded (frequency c (k i))
  exact Finset.sum_nonneg fun i _ => rounded_nonneg
    (mul_nonneg (Real.sqrt_nonneg (c.G * c.hbar)) (norm_nonneg (k i)))

/-- The rounded moment at order 127/128 is controlled by the ambient norm
and budgets for the residual and fitted rows. Both budgets are ordinary
finite real numbers, so the conclusion includes integrability. -/
theorem rounded_fitted_power_bound (h : Canonical.BH.Windows b) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (P T : Op x.H)
    (hP : IsSelfAdjoint P) (hPP : IsIdempotentElem P) (hle : T.adjoint * T ≤ P)
    (hPevent : ∀ B : Set ℝ, MeasurableSet B → Commute P (((roundedObservable c).spectral S).P B))
    (hTevent : ∀ B : Set ℝ, MeasurableSet B → Commute T (((roundedObservable c).spectral S).P B)) :
    let A := (roundedObservable c).spectral S
    ∃ K : ℝ, 0 < K ∧ ∀ (v : x.H.E) (d f : ℝ), 0 ≤ d → 0 ≤ f →
      (∀ᵐ e ∂x.F.energy.law (T v), 2 * r s.floor ≤ e / c.mass) →
      (∑' j, ENNReal.ofReal (‖(spectralRootRow A j * roundedResidual P T) v‖ ^ 2)) ≤ ENNReal.ofReal d →
      (∑' j, ENNReal.ofReal (‖fittedColumn h j (T v)‖ ^ 2)) ≤ ENNReal.ofReal f →
      Integrable (fun e : ℝ => e ^ (127 / 128 : ℝ)) (A.law (P v)) ∧
      (∫ e, e ^ (127 / 128 : ℝ) ∂A.law (P v)) ≤ K * (‖v‖ ^ 2 + d + f) := by
  let A := (roundedObservable c).spectral S
  have hA := roundedSpectrum_nonnegative c S
  obtain ⟨κ, hκ, hfit⟩ := fittedColumn_integral_le h
  let K := max 1 κ⁻¹
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  intro v d f hd hf hv hres hfitbudget
  have hPnorm : ‖P v‖ ≤ ‖v‖ := by
    have hproj : IsStarProjection P := ⟨hPP, hP⟩
    simpa only [one_mul] using P.le_of_opNorm_le (hproj.norm_le P) v
  have hTv : fittedPowerMoment x (T v) ≤ ENNReal.ofReal (κ⁻¹ * f) := by
    calc
      _ = ENNReal.ofReal κ⁻¹ * (ENNReal.ofReal κ * fittedPowerMoment x (T v)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hκ.le), inv_mul_cancel₀ hκ.ne',
          ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal κ⁻¹ * ENNReal.ofReal f :=
        mul_le_mul_of_nonneg_left ((hfit (T v) hv).trans hfitbudget) (by positivity)
      _ = _ := (ENNReal.ofReal_mul (inv_nonneg.mpr hκ.le)).symm
  have hsum : (∫⁻ e, ENNReal.ofReal (e ^ (127 / 128 : ℝ)) ∂A.law (P v)) ≤
      ENNReal.ofReal (K * (‖v‖ ^ 2 + d + f)) := by
    have hl := roundedResidual_law_add A P T hP hPP hle hPevent hTevent v
    have hsub := roundedResidual_law_sub A P T hP hPP hle hPevent hTevent v
    rw [hl, lintegral_add_measure, ← hsub]
    calc
      _ ≤ (ENNReal.ofReal (‖P v‖ ^ 2) + ENNReal.ofReal d) + ENNReal.ofReal (κ⁻¹ * f) :=
        add_le_add
          ((roundedResidual_law_sub_power_le A hA P T hP hPP hle hPevent hTevent v
            (by norm_num) (by norm_num)).trans (add_le_add le_rfl hres))
          ((roundedPower_le_freePower S hF (T v) (p := 127 / 128) (by norm_num)).trans hTv)
      _ = ENNReal.ofReal (‖P v‖ ^ 2 + d + κ⁻¹ * f) := by
        rw [← ENNReal.ofReal_add (sq_nonneg _) hd,
          ← ENNReal.ofReal_add (add_nonneg (sq_nonneg _) hd) (mul_nonneg (inv_nonneg.mpr hκ.le) hf)]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hbase : 0 ≤ ‖v‖ ^ 2 + d := add_nonneg (sq_nonneg _) hd
        rw [mul_add]
        exact add_le_add
          ((add_le_add (pow_le_pow_left₀ (norm_nonneg _) hPnorm 2) (le_refl d)).trans
            (le_mul_of_one_le_left hbase (le_max_left _ _)))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hf)
  have hmeas : Measurable (fun e : ℝ => e ^ (127 / 128 : ℝ)) := measurable_id.pow_const _
  have hpos : 0 ≤ᵐ[A.law (P v)] (fun e : ℝ => e ^ (127 / 128 : ℝ)) :=
    (positiveAE hA (P v)).mono fun _ he => Real.rpow_nonneg he _
  have hi := (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable hpos).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum)
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hpos] at hsum
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hK.le (add_nonneg (add_nonneg (sq_nonneg _) hd) hf))).mp hsum

/-- The form-domain version uses the ordinary sums of the two square-summable
families. Any additional nonnegative positive-column costs can be added on the right. -/
theorem rounded_fitted_power_form_bound (h : Canonical.BH.Windows b) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (P T : Op x.H)
    (hP : IsSelfAdjoint P) (hPP : IsIdempotentElem P) (hle : T.adjoint * T ≤ P)
    (hPevent : ∀ B : Set ℝ, MeasurableSet B → Commute P (((roundedObservable c).spectral S).P B))
    (hTevent : ∀ B : Set ℝ, MeasurableSet B → Commute T (((roundedObservable c).spectral S).P B)) :
    let A := (roundedObservable c).spectral S
    ∃ K : ℝ, 0 < K ∧ ∀ v : x.H.E,
      (∀ᵐ e ∂x.F.energy.law (T v), 2 * r s.floor ≤ e / c.mass) →
      Summable (fun j => ‖(spectralRootRow A j * roundedResidual P T) v‖ ^ 2) →
      Summable (fun j => ‖fittedColumn h j (T v)‖ ^ 2) →
      Integrable (fun e : ℝ => e ^ (127 / 128 : ℝ)) (A.law (P v)) ∧
      (∫ e, e ^ (127 / 128 : ℝ) ∂A.law (P v)) ≤
        K * (‖v‖ ^ 2 + (∑' j, ‖(spectralRootRow A j * roundedResidual P T) v‖ ^ 2) +
          (∑' j, ‖fittedColumn h j (T v)‖ ^ 2)) := by
  obtain ⟨K, hK, hbound⟩ := rounded_fitted_power_bound h S hF P T hP hPP hle hPevent hTevent
  refine ⟨K, hK, fun v hv hd hf => hbound v _ _ (tsum_nonneg fun _ => sq_nonneg _)
    (tsum_nonneg fun _ => sq_nonneg _) hv ?_ ?_⟩
  · rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hd]
  · rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hf]

end QG.Scalar.Fields
