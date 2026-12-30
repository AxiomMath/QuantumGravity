import QG.Scalar.Measurements.Area.Exterior.Line

/-! Uniform weighted estimates for either real radial slot. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped BigOperators ENNReal

namespace QG.Scalar.Measurements.Area.Exterior

open private correctionScale from QG.Scalar.Measurements.Area.Exterior.Spectrum
open private slotResidual_measurable from QG.Scalar.Measurements.Area.Exterior.Line

/-- The square of the weighted radial norm is bounded by a constant
on the fixed offset interval times the square of the Taylor budget. -/
theorem compact_lineCorrection_weighted_bound (R : ℝ) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ (odd : Bool) (s : ℝ → ℝ) (M : ℝ), Measurable s → 0 ≤ M →
      (∀ x, |x| ≤ R → ‖s x‖ ≤ M) →
      let h := compactCorrection R s
      let G (p : ℝ) := (1+p)*lineCorrection odd h p^2
      IntegrableOn G (Ioi 0) ∧ (∫ p in Ioi (0 : ℝ), G p) ≤ C*M^2 := by
  let K := Icc (-(R+1)) (R+1)
  let D := 2*(R+1)*(1+2*R)^2
  let E := 2*(R+1)^2*(1+2*R)/Real.sqrt (2*Real.pi)
  have hK : volume.real K = 2*(R+1) := by
    simp only [K, Measure.real, Real.volume_Icc, sub_neg_eq_add, ← two_mul]
    exact ENNReal.toReal_ofReal (by positivity)
  have hKfin : volume K < ∞ := by simp [K, Real.volume_Icc]
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict K) := ⟨by simpa using hKfin⟩
  refine ⟨2*correctionScale^2*(E^2+D), ?_, ?_⟩
  · unfold E D correctionScale
    positivity
  intro odd s M hs hM₀ hM
  dsimp only
  let h := compactCorrection R s
  let B := (1+2*R)*M
  have hI : Integrable h := compactCorrection_integrable hs hM
  have hSupp (x : ℝ) (hx : x ∉ K) : h x = 0 :=
    compactCorrection_zero_outside hR s (lt_of_not_ge (fun hi => hx (abs_le.mp hi)))
  have hBound (x : ℝ) : ‖h x‖ ≤ B := compactCorrection_bound hR hM₀ hM x
  have hB : 0 ≤ B := by unfold B; positivity
  have hL : MemLp h 2 volume := by
    have hL' : MemLp h 2 (volume.restrict K) := MemLp.of_bound hI.aestronglyMeasurable.restrict B
      (ae_of_all _ hBound)
    have hEq (x : ℝ) : K.indicator h x = h x := by
      by_cases hx : x ∈ K
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx, hSupp x hx]
    rw [← funext hEq]
    exact (memLp_indicator_iff_restrict (s := K) measurableSet_Icc.nullMeasurableSet).2 hL'
  have compact_integral_bound (f : ℝ → ℝ) (a : ℝ)
      (hf : AEStronglyMeasurable f volume) (hsupp : ∀ x ∉ K, f x = 0)
      (hbound : ∀ x ∈ K, ‖f x‖ ≤ a) : Integrable f ∧ (∫ x, f x) ≤ (2*(R+1))*a := by
    have hA : IntegrableOn (fun _ : ℝ => a) K := integrableOn_const hKfin.ne
    have hF : IntegrableOn f K := hA.mono' hf.restrict (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact hbound x hx)
    have hEq (x : ℝ) : K.indicator f x = f x := by
      by_cases hx : x ∈ K
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx, hsupp x hx]
    have hIF : Integrable (K.indicator f) := (integrable_indicator_iff (s := K) measurableSet_Icc).2 hF
    rw [funext hEq] at hIF
    refine ⟨hIF, ?_⟩
    calc
      _ = ∫ x in K, f x := by rw [← integral_indicator (s := K) measurableSet_Icc, funext hEq]
      _ ≤ ∫ x in K, a := by
        apply integral_mono_ae hF hA
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        exact (le_abs_self _).trans (hbound x hx)
      _ = _ := by rw [setIntegral_const, hK, smul_eq_mul]
  have ⟨hAbsI, hAbs⟩ := compact_integral_bound (fun x => |x| * ‖h x‖) ((R+1)*B)
    (continuous_abs.aestronglyMeasurable.mul hI.norm.aestronglyMeasurable)
    (fun x hx => by simp [hSupp x hx]) (fun x hx => by
      rw [norm_mul, Real.norm_eq_abs, abs_abs, Real.norm_of_nonneg (norm_nonneg _)]
      exact mul_le_mul (abs_le.mpr hx) (hBound x) (norm_nonneg _) (by positivity))
  have ⟨_, hSq⟩ := compact_integral_bound (fun x => h x^2) (B^2)
    (hI.aestronglyMeasurable.pow 2) (fun x hx => by simp [hSupp x hx]) (fun x _ => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hBound x) _)
  obtain ⟨hG, hVal⟩ := lineCorrection_weighted_bound odd hI hL hAbsI
    (compactCorrection_mean_zero hs hM)
  have hP : 0 < Real.sqrt (2*Real.pi) := by positivity
  have hA : (∫ x, |x| * ‖h x‖)/Real.sqrt (2*Real.pi) ≤ E*M := by
    apply (div_le_iff₀ hP).2
    convert hAbs using 1
    unfold E B
    field_simp [hP.ne']
  have hA₀ : 0 ≤ (∫ x, |x| * ‖h x‖)/Real.sqrt (2*Real.pi) :=
    div_nonneg (integral_nonneg fun x => mul_nonneg (abs_nonneg x) (norm_nonneg _)) hP.le
  have hSq' : (∫ x, h x^2) ≤ D*M^2 := hSq.trans_eq (by unfold D B; ring)
  refine ⟨hG, hVal.trans ?_⟩
  calc
    _ ≤ 2*correctionScale^2*((E*M)^2+D*M^2) :=
      mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ hA₀ hA _) hSq') (by positivity)
    _ = _ := by ring

/-- The full factorial estimate, uniform over the slot and Taylor order. -/
theorem slotResidual_correction_weighted_bound (R : ℝ) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ (odd : Bool) (n : ℕ) (f : ℝ → ℝ), Measurable f →
      IntegrableOn (fun p : ℝ => ‖f p‖*(p^n*Real.exp (R*p))) (Ioi 0) →
      let h := compactCorrection R (slotResidual odd n f)
      let G (p : ℝ) := (1+p)*lineCorrection odd h p^2
      IntegrableOn G (Ioi 0) ∧ (∫ p in Ioi (0 : ℝ), G p) ≤
        C*(R^n/(n.factorial : ℝ)*(∫ p in Ioi (0 : ℝ), ‖f p‖*(p^n*Real.exp (R*p))))^2 := by
  obtain ⟨C,hC,hBound⟩ := compact_lineCorrection_weighted_bound R hR
  refine ⟨C,hC,?_⟩
  intro odd n f hf hW
  have h₀ : 0 ≤ ∫ p in Ioi (0 : ℝ), ‖f p‖*(p^n*Real.exp (R*p)) := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro p hp
    have hp' := (show 0 < p from hp).le
    positivity
  exact hBound odd _ _ (slotResidual_measurable odd n hf) (by positivity)
    (fun _ hx => slotResidual_bound odd n hx hW)

end QG.Scalar.Measurements.Area.Exterior
