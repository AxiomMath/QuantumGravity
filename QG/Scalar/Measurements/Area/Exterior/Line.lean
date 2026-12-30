import QG.Scalar.Measurements.Area.Exterior.Offset
import QG.Scalar.Measurements.Area.Exterior.Spectrum

/-! Exact exterior cancellation for each real radial slot. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped BigOperators ComplexConjugate

namespace QG.Scalar.Measurements.Area.Exterior

open private expTerm from QG.Scalar.Measurements.Area.Traces.ScalarPhase
open private conj_cis from QG.Scalar.Measurements.Area.Multipoles.DipolePairing
open private slotProjection_norm from QG.Scalar.Measurements.Area.Exterior.Remainder
open private interiorPiece outerBump outerBump_even integral_reflect
  from QG.Scalar.Measurements.Area.Exterior.Cutoff
open private transform1_neg from QG.Scalar.Measurements.Area.Exterior.Fourier
open private correctionScale from QG.Scalar.Measurements.Area.Exterior.Spectrum

private def slotSign (odd : Bool) : ℝ := if odd then -1 else 1

private theorem slotProjection_conj (odd : Bool) (z : ℂ) :
    slotProjection odd (conj z) = slotSign odd * slotProjection odd z := by
  cases odd <;> simp [slotProjection, slotSign]

private theorem slotKernel_reflect (odd : Bool) (x p : ℝ) :
    slotKernel odd (-x) p = slotSign odd * slotKernel odd x p := by
  simp only [slotKernel, mul_neg, ← conj_cis, slotProjection_conj]

private theorem slotKernel_norm (odd : Bool) (x p : ℝ) : ‖slotKernel odd x p‖ ≤ 1 := by
  exact (slotProjection_norm odd _).trans_eq (QG.Scalar.Barriers.norm_cis _)

private theorem slotTaylor_reflect (odd : Bool) (n : ℕ) (x p : ℝ) :
    slotTaylor odd n (-x) p = slotSign odd * slotTaylor odd n x p := by
  unfold slotTaylor
  rw [← slotProjection_conj, map_sum (starRingEnd ℂ)]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  simp only [expTerm, map_div₀, map_pow, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_natCast, mul_neg, Complex.ofReal_neg, neg_mul]

private theorem slotResidual_reflect (odd : Bool) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    slotResidual odd n f (-x) = slotSign odd * slotResidual odd n f x := by
  unfold slotResidual
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    dsimp only
    rw [slotKernel_reflect, slotTaylor_reflect]
    ring

private theorem cutoff_reflect (R : ℝ) {f : ℝ → ℝ} {odd : Bool}
    (hf : ∀ x, f (-x) = slotSign odd * f x) :
    ∀ x, compactCorrection R f (-x) = (if odd then -compactCorrection R f x else compactCorrection R f x) := by
  have hPiece (x : ℝ) : interiorPiece R f (-x) = slotSign odd * interiorPiece R f x := by
    have hSymm : -x ∈ Icc (-R) R ↔ x ∈ Icc (-R) R := by
      change (-R ≤ -x ∧ -x ≤ R) ↔ (-R ≤ x ∧ x ≤ R)
      rw [← abs_le, abs_neg, abs_le]
    by_cases hx : x ∈ Icc (-R) R <;> simp [interiorPiece, hf, hx, hSymm]
  have hMean : (∫ x, interiorPiece R f x) = slotSign odd * ∫ x, interiorPiece R f x := by
    rw [← integral_const_mul, ← integral_reflect (interiorPiece R f)]
    exact integral_congr_ae (ae_of_all _ hPiece)
  intro x
  unfold compactCorrection
  rw [hPiece, outerBump_even]
  cases odd
  · simp [slotSign]
  · simp only [slotSign, ite_true, neg_one_mul] at hMean ⊢
    have hZero : (∫ x, interiorPiece R f x) = 0 := by linarith
    simp [hZero]

private theorem slotKernel_continuous (odd : Bool) :
    Continuous (fun p : ℝ × ℝ => slotKernel odd p.1 p.2) := by
  unfold slotKernel cis
  exact (slotProjection odd).continuous.comp (by fun_prop)

private theorem slotTaylor_continuous (odd : Bool) (n : ℕ) :
    Continuous (fun p : ℝ × ℝ => slotTaylor odd n p.1 p.2) := by
  unfold slotTaylor
  apply (slotProjection odd).continuous.comp
  refine continuous_finsetSum _ fun m _ => ?_
  unfold expTerm
  fun_prop

private theorem slotResidual_measurable (odd : Bool) (n : ℕ) {f : ℝ → ℝ}
    (hf : Measurable f) : Measurable (slotResidual odd n f) := by
  let F (q : ℝ × ℝ) := f q.2 * (slotKernel odd q.1 q.2 - slotTaylor odd n q.1 q.2)
  have hF : StronglyMeasurable F := ((hf.comp measurable_snd).mul
    ((slotKernel_continuous odd).measurable.sub (slotTaylor_continuous odd n).measurable)).stronglyMeasurable
  exact (hF.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

private theorem slotTaylor_separate (odd : Bool) (n : ℕ) (x p : ℝ) :
    slotTaylor odd n x p = ∑ m ∈ Finset.range n,
      slotProjection odd (expTerm Complex.I m) * (p^m*x^m) := by
  unfold slotTaylor
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  have h : expTerm (Complex.I*(p*x : ℝ)) m = (p^m*x^m : ℝ) • expTerm Complex.I m := by
    unfold expTerm
    simp only [Complex.real_smul, mul_pow, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  rw [h, map_smul]
  exact mul_comm _ _

private theorem slotKernel_integral (odd : Bool) (p : ℝ) {g : ℝ → ℝ} (hg : Integrable g) :
    (∫ x, slotKernel odd x p * g x) = Real.sqrt (2*Real.pi) * fourierSlot odd g p := by
  have hgC : Integrable (fun x => (g x : ℂ)) := Complex.ofRealCLM.integrable_comp hg
  let K (x : ℝ) := (g x : ℂ)*cis (p*x)
  have hK : Integrable K := by
    have hP : Continuous (fun x : ℝ => cis (p*x)) := by unfold cis; fun_prop
    refine hg.norm.mono' (hgC.aestronglyMeasurable.mul hP.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    simp [K, QG.Scalar.Barriers.norm_cis]
  have hL (x : ℝ) : slotProjection odd (K x) = slotKernel odd x p * g x := by
    change slotProjection odd (g x • cis (p*x)) = _
    rw [map_smul]
    exact mul_comm _ _
  have hKInt : (∫ x, K x) = (Real.sqrt (2*Real.pi) : ℂ) * conj (transform1 g p) := by
    rw [← transform1_neg g hg, transform1_of_integrable hg,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by positivity))]
    simp only [K, neg_neg, mul_comm]
  simp_rw [← hL]
  rw [(slotProjection odd).integral_comp_comm hK, hKInt]
  change slotProjection odd (Real.sqrt (2*Real.pi) • conj (transform1 g p)) = _
  rw [map_smul]
  rfl

private theorem slotResidual_pair {odd : Bool} {n : ℕ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hg : Integrable g)
    (hfMom : ∀ m < n, IntegrableOn (fun p : ℝ => p^m*f p) (Ioi 0))
    (hgMom : ∀ m < n, Integrable (fun x : ℝ => x^m*g x))
    (hgZero : ∀ m < n, (∫ x : ℝ, x^m*g x) = 0) :
    IntegrableOn (fun p => f p * fourierSlot odd g p) (Ioi 0) ∧
      (∫ x, slotResidual odd n f x * g x) =
        Real.sqrt (2*Real.pi) * (∫ p in Ioi (0 : ℝ), f p*fourierSlot odd g p) := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let F (q : ℝ × ℝ) := (f q.2 * slotKernel odd q.1 q.2) * g q.1
  let P (q : ℝ × ℝ) := (f q.2 * slotTaylor odd n q.1 q.2) * g q.1
  have hF : Integrable F (volume.prod ν) := by
    have hG : AEStronglyMeasurable (fun q : ℝ × ℝ => g q.1) (volume.prod ν) :=
      hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hQ : AEStronglyMeasurable (fun q : ℝ × ℝ => f q.2) (volume.prod ν) :=
      hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    refine (hg.norm.mul_prod hf.norm).mono'
      ((hQ.mul (slotKernel_continuous odd).aestronglyMeasurable).mul hG) (ae_of_all _ fun q => ?_)
    simp only [F, norm_mul]
    calc
      _ ≤ (‖f q.2‖*1)*‖g q.1‖ := by gcongr; exact slotKernel_norm _ _ _
      _ = _ := by ring
  have hP : Integrable P (volume.prod ν) := by
    have hExp (q : ℝ × ℝ) : P q = ∑ m ∈ Finset.range n,
        slotProjection odd (expTerm Complex.I m)*((q.1^m*g q.1)*(q.2^m*f q.2)) := by
      unfold P
      rw [slotTaylor_separate, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      ring
    rw [funext hExp]
    apply integrable_finsetSum
    exact fun m hm => ((hgMom m (Finset.mem_range.mp hm)).mul_prod
      (hfMom m (Finset.mem_range.mp hm))).const_mul _
  have hInner (p : ℝ) :
      (∫ x, F (x,p)) = Real.sqrt (2*Real.pi) * (f p * fourierSlot odd g p) := by
    simp only [F, mul_assoc, integral_const_mul, slotKernel_integral odd p hg]
    ring
  have hPoly (p : ℝ) : (∫ x, P (x,p)) = 0 := by
    have hPolyTerm (x : ℝ) : P (x,p) = ∑ m ∈ Finset.range n,
        (f p*slotProjection odd (expTerm Complex.I m)*p^m)*(x^m*g x) := by
      unfold P
      rw [slotTaylor_separate, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      ring
    simp_rw [hPolyTerm]
    rw [integral_finsetSum _ fun m hm => (hgMom m (Finset.mem_range.mp hm)).const_mul _]
    exact Finset.sum_eq_zero fun m hm => by
      rw [integral_const_mul, hgZero m (Finset.mem_range.mp hm), mul_zero]
  have hInnerInt : IntegrableOn (fun p => f p*fourierSlot odd g p) (Ioi 0) := by
    have hI : Integrable (fun p => ∫ x, F (x,p)) ν := hF.integral_prod_right
    simp_rw [hInner] at hI
    have hC : Real.sqrt (2*Real.pi) ≠ 0 := by positivity
    have hI' := hI.const_mul (Real.sqrt (2*Real.pi))⁻¹
    change Integrable (fun p => f p*fourierSlot odd g p) ν
    simpa only [← mul_assoc, inv_mul_cancel₀ hC, one_mul] using hI'
  refine ⟨hInnerInt, ?_⟩
  calc
    _ = ∫ x, (∫ p, (F-P) (x,p) ∂ν) := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change (∫ p, f p*(slotKernel odd x p-slotTaylor odd n x p) ∂ν)*g x = _
        rw [← integral_mul_const]
        apply integral_congr_ae
        exact ae_of_all _ fun p => by
          change f p*(slotKernel odd x p-slotTaylor odd n x p)*g x = F (x,p)-P (x,p)
          unfold F P
          ring
    _ = ∫ p, (∫ x, (F-P) (x,p)) ∂ν := integral_integral_swap (f := fun x p => (F-P) (x,p)) (hF.sub hP)
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hF.prod_left_ae,hP.prod_left_ae] with p hFp hPp
      change (∫ x, F (x,p)-P (x,p)) = _
      rw [integral_sub hFp hPp, hInner, hPoly, sub_zero]

/-- The exterior correction has exactly the same real radial pairing as
the original frequency density. The spatial moments are needed only if
a polynomial is subtracted when forming the compact correction. -/
theorem lineCorrection_exact {odd : Bool} {n : ℕ} {R : ℝ} {f g : ℝ → ℝ}
    (hR : 0 ≤ R) (hf : Measurable f) (hfI : IntegrableOn f (Ioi 0))
    (hfMom : ∀ m < n, IntegrableOn (fun p : ℝ => p^m*f p) (Ioi 0))
    (hfW : IntegrableOn (fun p : ℝ => ‖f p‖*(p^n*Real.exp (R*p))) (Ioi 0))
    (hg : Integrable g) (hgL : MemLp g 2 volume)
    (hgSupp : ∀ x ∉ Icc (-R) R, g x = 0)
    (hgMom : ∀ m < n, Integrable (fun x : ℝ => x^m*g x))
    (hgZero : ∀ m < n, (∫ x : ℝ, x^m*g x) = 0) :
    let h := compactCorrection R (slotResidual odd n f)
    (∫ p in Ioi (0 : ℝ),
      (f p - Real.sqrt p * lineCorrection odd h p) * fourierSlot odd g p) = 0 := by
  dsimp only
  let s := slotResidual odd n f
  let h := compactCorrection R s
  let M := R^n / (n.factorial : ℝ) * (∫ p in Ioi (0 : ℝ), ‖f p‖*(p^n*Real.exp (R*p)))
  have hM (x : ℝ) (hx : |x| ≤ R) : ‖s x‖ ≤ M := slotResidual_bound odd n hx hfW
  have hsMeas : Measurable s := slotResidual_measurable odd n hf
  have hI : Integrable h := compactCorrection_integrable hsMeas hM
  have hS : ∀ x ∉ Icc (-(R+1)) (R+1), h x = 0 := fun x hx =>
    compactCorrection_zero_outside hR s (lt_of_not_ge (fun hi => hx (abs_le.mp hi)))
  have hH : MemLp h 2 volume := by
    let K := Icc (-(R+1)) (R+1)
    let : IsFiniteMeasure ((volume : Measure ℝ).restrict K) := ⟨by simp [K, Real.volume_Icc]⟩
    have hMI : 0 ≤ M := by
      have hh : 0 ≤ ∫ p in Ioi (0 : ℝ), ‖f p‖*(p^n*Real.exp (R*p)) :=
        setIntegral_nonneg measurableSet_Ioi fun p hp => by
          have hp' : 0 ≤ p := le_of_lt hp
          positivity
      dsimp only [M]
      positivity
    have hL : MemLp h 2 (volume.restrict K) :=
      MemLp.of_bound hI.aestronglyMeasurable.restrict ((1+2*R)*M)
        (ae_of_all _ (compactCorrection_bound hR hMI hM))
    have hEq (x : ℝ) : K.indicator h x = h x := by
      by_cases hx : x ∈ K
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx, hS x hx]
    rw [← funext hEq]
    exact (memLp_indicator_iff_restrict (s := K) measurableSet_Icc.nullMeasurableSet).2 hL
  have hParity := cutoff_reflect R (slotResidual_reflect odd n f)
  obtain ⟨hPairInt,hPair⟩ := slotResidual_pair (odd := odd) hfI hg hfMom hgMom hgZero
  obtain ⟨hCorrInt,hCorr⟩ := fourierSlot_parseval hI hg hH hgL hParity
  have hSame : (∫ x : ℝ, h x * g x) = ∫ x : ℝ, s x * g x := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change h x * g x = s x * g x
      by_cases hx : x ∈ Icc (-R) R
      · rw [show h x = s x from compactCorrection_eqOn R s hx]
      · rw [hgSupp x hx, mul_zero, mul_zero]
  have hScale (p : ℝ) (hp : p ∈ Ioi (0 : ℝ)) :
      (f p - Real.sqrt p * lineCorrection odd h p) * fourierSlot odd g p =
        f p * fourierSlot odd g p -
          correctionScale * (fourierSlot odd h p * fourierSlot odd g p) := by
    unfold lineCorrection
    have hP : Real.sqrt p ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    field_simp [hP]
  change (∫ p in Ioi (0 : ℝ),
      (f p - Real.sqrt p * lineCorrection odd h p) * fourierSlot odd g p) = 0
  rw [setIntegral_congr_fun measurableSet_Ioi hScale,
    integral_sub hPairInt (hCorrInt.integrableOn.const_mul _), integral_const_mul]
  rw [hSame, hPair] at hCorr
  unfold correctionScale
  have hq : Real.sqrt (2*Real.pi) ≠ 0 := by positivity
  field_simp [hq]
  linarith

end QG.Scalar.Measurements.Area.Exterior
