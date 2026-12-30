import QG.Scalar.Measurements.Area.Traces.RadialAdjoint

/-! Ordinary (L^2) bounds for the full-ray radial Cayley pairing. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace QG.Scalar.Measurements.Area.Cone

open private positiveTime from QG.Scalar.Measurements.Area.Multipoles.DilationGram
open private profileKernel profileResolvent profileCayley profileCayley_continuous
  from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleGram
open private raiseKernel raiseResolvent raise_data lowerKernel_dilation
  from QG.Scalar.Measurements.Area.Traces.RadialAdjoint
open private profile_bound from QG.Scalar.Measurements.Area.Traces.RadialGram

private def exponentialTime : Measure ℝ :=
  positiveTime.withDensity (fun s => ENNReal.ofReal (Real.exp (-s)))

private theorem exponentialDensity_measurable :
    Measurable (fun s : ℝ => ENNReal.ofReal (Real.exp (-s))) :=
  (Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal

private theorem exponentialTime_prob : IsProbabilityMeasure exponentialTime := by
  constructor
  unfold exponentialTime
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [show (fun s : ℝ => Real.exp (-s)) = (fun s => Real.exp ((-1) * s)) from
      funext fun s => by rw [neg_one_mul]]
    unfold positiveTime
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr zero_lt_one)]
    norm_num
  · change IntegrableOn _ (Ioi (0 : ℝ))
    simpa only [neg_one_mul] using
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0)
  · exact ae_of_all _ fun s => (Real.exp_pos _).le

private theorem exponentialTime_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    (∫ s, f s ∂exponentialTime) = ∫ s, Real.exp (-s) • f s ∂positiveTime := by
  unfold exponentialTime
  rw [integral_withDensity_eq_integral_toReal_smul exponentialDensity_measurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f]
  simp only [ENNReal.toReal_ofReal, (Real.exp_pos _).le]

private theorem expDilation_integ {f : ℝ → ℝ} (hf : Continuous f) (hfi : Integrable f)
    {α β : ℝ} (hαβ : 0 < α+β) :
    Integrable (fun p : ℝ × ℝ => Real.exp (-α*p.1)*f (Real.exp (β*p.1)*p.2))
      (positiveTime.prod volume) := by
  let F (p : ℝ × ℝ) := Real.exp (-α*p.1)*f (Real.exp (β*p.1)*p.2)
  have hF : Continuous F := by unfold F; fun_prop
  apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
  constructor
  · refine ae_of_all _ fun s => ?_
    exact (hfi.comp_mul_left' (Real.exp_pos (β*s)).ne').const_mul (Real.exp (-α*s))
  · have hEq (s : ℝ) : (∫ r, ‖F (s,r)‖) =
        Real.exp (-(α+β)*s)*(∫ r, ‖f r‖) := by
      simp only [F, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, integral_const_mul]
      rw [Measure.integral_comp_mul_left (fun r => ‖f r‖),
        abs_of_pos (inv_pos.mpr (Real.exp_pos _)), ← Real.exp_neg, smul_eq_mul, ← mul_assoc,
        ← Real.exp_add, show -α*s+ -(β*s) = -(α+β)*s by ring]
    simp only [hEq]
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hαβ) 0).mul_const _

private theorem radialDilationMean_memLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : Continuous f) (hfi : MemLp f 2 volume)
    {α β : ℝ} (hαβ : 0 < 2*α+β-1) :
    MemLp (fun r => ∫ s, Real.exp (-α*s) • f (Real.exp (β*s)*r) ∂positiveTime) 2 volume := by
  let G (p : ℝ × ℝ) := Real.exp (-(α-1)*p.1) • f (Real.exp (β*p.1)*p.2)
  let ν := exponentialTime
  let : IsProbabilityMeasure ν := exponentialTime_prob
  have hG : Continuous G := by unfold G; fun_prop
  have hFi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hfi
  have hSq : Integrable (fun p : ℝ × ℝ => ‖G p‖^2) (ν.prod volume) := by
    have hCont : Continuous (fun r => ‖f r‖^2) := hf.norm.pow 2
    have hD := expDilation_integ hCont hFi (α := 2*α-1) (β := β)
      (show 0 < (2*α-1)+β by linarith)
    have hSqC : Continuous (fun p => ‖G p‖^2) := hG.norm.pow 2
    apply (integrable_prod_iff (μ := ν) (ν := (volume : Measure ℝ))
      hSqC.aestronglyMeasurable).mpr
    have hLine (s : ℝ) : Integrable (fun r => ‖G (s,r)‖^2) := by
      simp only [G, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
      exact (hFi.comp_mul_left' (Real.exp_pos (β*s)).ne').const_mul _
    constructor
    · exact ae_of_all _ hLine
    · have hNorm (s r : ℝ) : ‖‖G (s,r)‖^2‖ = ‖G (s,r)‖^2 :=
        Real.norm_of_nonneg (sq_nonneg _)
      simp_rw [hNorm]
      change Integrable (fun s => ∫ r, ‖G (s,r)‖^2) exponentialTime
      unfold exponentialTime
      rw [integrable_withDensity_iff_integrable_smul' exponentialDensity_measurable
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have hEq (s : ℝ) (r : ℝ) :
          Real.exp (-s) * ‖G (s,r)‖^2 =
            Real.exp (-(2*α-1)*s) * ‖f (Real.exp (β*s)*r)‖^2 := by
        simp only [G, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
          pow_two (Real.exp _), ← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      convert hD.integral_prod_left using 1
      funext s
      simp only [ENNReal.toReal_ofReal, (Real.exp_pos _).le, smul_eq_mul, ← integral_const_mul, hEq]
  have hEq (r : ℝ) : (∫ s, G (s,r) ∂ν) =
      ∫ s, Real.exp (-α*s) • f (Real.exp (β*s)*r) ∂positiveTime := by
    rw [show ν = exponentialTime from rfl, exponentialTime_integral]
    apply integral_congr_ae
    exact ae_of_all _ fun s => by
      simp only [G, smul_smul, ← Real.exp_add, show -s + -(α-1)*s = -α*s by ring]
  have hMeas : AEStronglyMeasurable (fun r => ∫ s, G (s,r) ∂ν) volume :=
    hG.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
  simp_rw [← hEq]
  apply (memLp_two_iff_integrable_sq_norm hMeas).mpr
  apply hSq.integral_prod_right.mono' (hMeas.norm.pow 2)
  filter_upwards [hSq.prod_left_ae] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hGInt : Integrable (fun s => G (s,r)) ν :=
    ((memLp_two_iff_integrable_sq_norm
      (hG.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable).mpr hr).integrable
      (by norm_num)
  have hN := norm_integral_le_integral_norm (μ := ν) (fun s => G (s,r))
  let m : ℝ := ∫ s, ‖G (s,r)‖ ∂ν
  have hSquare (s : ℝ) : (‖G (s,r)‖ - m)^2 = ‖G (s,r)‖^2 - 2*m*‖G (s,r)‖ + m^2 := by ring
  have hV := integral_nonneg (μ := ν) (f := fun s => (‖G (s,r)‖ - m)^2)
    (fun s => sq_nonneg (‖G (s,r)‖ - m))
  simp_rw [hSquare] at hV
  have hm : Integrable (fun s => 2*m*‖G (s,r)‖) ν := hGInt.norm.const_mul (2*m)
  have hSub : Integrable (fun s => ‖G (s,r)‖^2 - 2*m*‖G (s,r)‖) ν := hr.sub hm
  rw [integral_add hSub (integrable_const (m^2)),
    integral_sub hr hm, integral_const_mul] at hV
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hV
  exact ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hN)).mpr hN).trans
    (show m^2 ≤ ∫ s, ‖G (s,r)‖^2 ∂ν by change 0 ≤ _ - 2*m*m + m^2 at hV; linarith)

private theorem lowerResolvent_memLp (k : ℕ) (hk : 0 < k) {f : ℝ → ℝ}
    (hf : Continuous f) (hfi : MemLp f 2 volume) :
    MemLp (profileResolvent (k : ℝ) f) 2 volume := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h := radialDilationMean_memLp hf hfi (α := 1) (β := 1/(k : ℝ))
    (by linarith [one_div_pos.mpr hk'])
  convert h using 1
  funext r
  simp only [profileResolvent, profileKernel, smul_eq_mul, neg_one_mul, one_div_mul_eq_div]

private theorem raiseResolvent_memLp (k : ℕ) (hk : 0 < k) {g : ℝ → ℂ}
    (hg : Continuous g) (hgi : MemLp g 2 volume) :
    MemLp (raiseResolvent k g) 2 volume := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h := radialDilationMean_memLp hg hgi (α := 1 + 1/(k : ℝ)) (β := -(1/(k : ℝ)))
    (by linarith [one_div_pos.mpr hk'])
  convert h using 1
  funext r
  apply integral_congr_ae
  exact ae_of_all _ fun s => by
    simp only [raiseKernel, Complex.real_smul, neg_mul, one_div_mul_eq_div]
    congr 2
    ring

private theorem lower_memLp (k : ℕ) (hk : 0 < k) {f : ℝ → ℝ}
    (hf : Continuous f) (hfi : MemLp f 2 volume) : MemLp (lower k f) 2 volume :=
  hfi.sub ((lowerResolvent_memLp k hk hf hfi).const_smul (2 : ℝ))

private theorem raise_memLp (k : ℕ) (hk : 0 < k) {g : ℝ → ℂ}
    (hg : Continuous g) (hgi : MemLp g 2 volume) : MemLp (raise k g) 2 volume :=
  hgi.sub ((raiseResolvent_memLp k hk hg hgi).const_smul (2 : ℂ))

private theorem raiseAll_memLp (l : ℕ) {g : ℝ → ℂ} (hg : Continuous g)
    (hgi : MemLp g 2 volume) {M : ℝ} (hM : ∀ r, ‖g r‖ ≤ M) : MemLp (raiseAll l g) 2 volume := by
  induction l with
  | zero => exact hgi
  | succ l ih =>
    exact raise_memLp (l+1) (Nat.succ_pos l) (raiseAll_data l hg hM).1 ih

private theorem weightedDilationPair_integrable {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfi : MemLp f 2 volume) (hgi : MemLp g 2 volume) {α β : ℝ}
    (hα : 0 < α) (hαβ : 0 < α+β) :
    Integrable (fun p : ℝ × ℝ => (Real.exp (-α*p.1) : ℂ) *
      (f (Real.exp (β*p.1)*p.2) * g p.2)) (positiveTime.prod volume) := by
  have hfC : Continuous (fun r => ‖f r‖^2) := hf.norm.pow 2
  have hgC : Continuous (fun r => ‖g r‖^2) := hg.norm.pow 2
  have hF := expDilation_integ hfC
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hfi) hαβ
  have hG := expDilation_integ hgC
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hgi)
    (α := α) (β := 0) (by simpa using hα)
  simp only [zero_mul, Real.exp_zero, one_mul] at hG
  refine ((hF.add hG).div_const 2).mono' (by
    apply Continuous.aestronglyMeasurable
    fun_prop) (ae_of_all _ fun p => ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hMul : ‖f (Real.exp (β*p.1)*p.2)‖ * ‖g p.2‖ ≤
      (‖f (Real.exp (β*p.1)*p.2)‖^2 + ‖g p.2‖^2)/2 := by
    nlinarith [sq_nonneg (‖f (Real.exp (β*p.1)*p.2)‖ - ‖g p.2‖)]
  change Real.exp (-α*p.1) * (‖f (Real.exp (β*p.1)*p.2)‖ * ‖g p.2‖) ≤
    (Real.exp (-α*p.1) * ‖f (Real.exp (β*p.1)*p.2)‖^2 +
      Real.exp (-α*p.1) * ‖g p.2‖^2) / 2
  rw [← mul_add, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hMul (Real.exp_pos _).le

private theorem lowerResolvent_pair_memLp (k : ℕ) (hk : 0 < k) {f : ℝ → ℝ} {g : ℝ → ℂ}
    (hf : Continuous f) (hfi : MemLp f 2 volume) (hg : Continuous g) (hgi : MemLp g 2 volume) :
    (∫ r, (profileResolvent (k : ℝ) f r : ℂ) * g r) =
      ∫ r, (f r : ℂ) * raiseResolvent k g r := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hfC : Continuous (fun r => (f r : ℂ)) := Complex.continuous_ofReal.comp hf
  have hfI : MemLp (fun r => (f r : ℂ)) 2 volume := Complex.ofRealCLM.comp_memLp' hfi
  let X (s r : ℝ) := (profileKernel (k : ℝ) f s r : ℂ) * g r
  have hX : Integrable (Function.uncurry X) (positiveTime.prod volume) := by
    have h := weightedDilationPair_integrable hfC hg hfI hgi (α := 1) (β := 1/(k : ℝ))
      (by norm_num) (by linarith [one_div_pos.mpr hk'])
    change Integrable (fun p : ℝ × ℝ => (profileKernel (k : ℝ) f p.1 p.2 : ℂ)*g p.2)
      (positiveTime.prod volume)
    simpa only [profileKernel, Complex.ofReal_mul, mul_assoc, neg_one_mul, one_div_mul_eq_div] using h
  let Z (s r : ℝ) := (f r : ℂ) * raiseKernel k g s r
  have hZ : Integrable (Function.uncurry Z) (positiveTime.prod volume) := by
    have h := weightedDilationPair_integrable hg hfC hgi hfI
      (α := 1+1/(k : ℝ)) (β := -(1/(k : ℝ)))
      (by linarith [one_div_pos.mpr hk']) (by ring_nf; norm_num)
    convert h using 1
    funext p
    simp only [Z, Function.uncurry, raiseKernel, neg_mul, one_div_mul_eq_div]
    rw [show -((1+1/(k : ℝ))*p.1) = -p.1-p.1/(k : ℝ) by ring]
    ring
  calc
    _ = ∫ r, ∫ s, X s r ∂positiveTime := by
      apply integral_congr_ae
      exact ae_of_all _ fun r => by
        change (profileResolvent (k : ℝ) f r : ℂ)*g r =
          ∫ s, (profileKernel (k : ℝ) f s r : ℂ)*g r ∂positiveTime
        by_cases hK : Integrable (fun s => profileKernel (k : ℝ) f s r) positiveTime
        · have hE := Complex.ofRealCLM.integral_comp_comm hK
          change (∫ s, (profileKernel (k : ℝ) f s r : ℂ) ∂positiveTime) =
            (profileResolvent (k : ℝ) f r : ℂ) at hE
          rw [← hE, ← integral_mul_const]
        · have hNC : ¬ Integrable (fun s => (profileKernel (k : ℝ) f s r : ℂ)) positiveTime :=
            fun h => hK (Complex.reCLM.integrable_comp h)
          rw [integral_mul_const, integral_undef hNC, profileResolvent, integral_undef hK]
          simp
    _ = ∫ s, (∫ r, X s r) ∂positiveTime := (integral_integral_swap hX).symm
    _ = ∫ s, (∫ r, Z s r) ∂positiveTime :=
      integral_congr_ae (ae_of_all _ (lowerKernel_dilation k f g))
    _ = ∫ r, ∫ s, Z s r ∂positiveTime := integral_integral_swap hZ
    _ = _ := by simp only [Z, integral_const_mul, raiseResolvent]

private theorem lower_pair_memLp (k : ℕ) (hk : 0 < k) {f : ℝ → ℝ} {g : ℝ → ℂ}
    (hf : Continuous f) (hfi : MemLp f 2 volume) (hg : Continuous g) (hgi : MemLp g 2 volume) :
    (∫ r, (lower k f r : ℂ) * g r) = ∫ r, (f r : ℂ) * raise k g r := by
  have hF : MemLp (fun r => (f r : ℂ)) 2 volume := Complex.ofRealCLM.comp_memLp' hfi
  have hR : MemLp (fun r => (profileResolvent (k : ℝ) f r : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' (lowerResolvent_memLp k hk hf hfi)
  have hZ := raiseResolvent_memLp k hk hg hgi
  have hL (r : ℝ) : (lower k f r : ℂ) * g r =
      (f r : ℂ) * g r - 2 * ((profileResolvent (k : ℝ) f r : ℂ) * g r) := by
    unfold lower profileCayley
    push_cast
    ring
  have hG (r : ℝ) : (f r : ℂ) * raise k g r =
      (f r : ℂ) * g r - 2 * ((f r : ℂ) * raiseResolvent k g r) := by unfold raise; ring
  simp_rw [hL, hG]
  have hA : Integrable (fun r => (f r : ℂ)*g r) := hF.integrable_mul hgi
  have hB : Integrable (fun r => (profileResolvent (k : ℝ) f r : ℂ)*g r) := hR.integrable_mul hgi
  have hD : Integrable (fun r => (f r : ℂ)*raiseResolvent k g r) := hF.integrable_mul hZ
  rw [integral_sub hA (hB.const_mul 2), integral_sub hA (hD.const_mul 2),
    integral_const_mul, integral_const_mul, lowerResolvent_pair_memLp k hk hf hfi hg hgi]

/-- Full-line degree change in the ordinary square-integrable pairing. -/
theorem lowerAll_pair_memLp (l : ℕ) {f : ℝ → ℝ} {g : ℝ → ℂ}
    (hf : Continuous f) (hfi : MemLp f 2 volume) {A : ℝ} (hA : ∀ r, ‖f r‖ ≤ A)
    (hg : Continuous g) (hgi : MemLp g 2 volume) {M : ℝ} (hM : ∀ r, ‖g r‖ ≤ M) :
    (∫ r, (lowerAll l f r : ℂ) * g r) = ∫ r, (f r : ℂ) * raiseAll l g r := by
  induction l generalizing f A with
  | zero => rfl
  | succ l ih =>
    have hk := Nat.succ_pos l
    have hC := profileCayley_continuous ((l+1 : ℕ) : ℝ) hf A hA
    have hI := lower_memLp (l+1) hk hf hfi
    obtain ⟨hg', _, _⟩ := raiseAll_data l hg hM
    have hgi' := raiseAll_memLp l hg hgi hM
    change (∫ r, (lowerAll l (lower (l+1) f) r : ℂ) * g r) =
      ∫ r, (f r : ℂ) * raise (l+1) (raiseAll l g) r
    calc
      _ = ∫ r, (lower (l+1) f r : ℂ) * raiseAll l g r :=
        ih hC hI (fun r => profile_bound ((l+1 : ℕ) : ℝ) hA r)
      _ = _ := lower_pair_memLp (l+1) hk hf hfi hg' hgi'

end QG.Scalar.Measurements.Area.Cone
