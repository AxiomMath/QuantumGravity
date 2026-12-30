import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCauchyProfile

/-! The compact primitive and its one-sided Fourier integral for the tensor shape. -/

noncomputable section
open Filter Function MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff FourierTransform Interval Topology

namespace QG.Scalar.Laboratory

open private transform1_normalized_fourier transform1_deriv_compact
  from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCauchyProfile
open private wave wave_integrable from QG.Scalar.Measurements.Area.Multipoles.DipoleProfileGram

/-- Integration from the tip retains strict support when the profile has zero mean. -/
theorem areaEnclosure_primitive_support {q : ℝ → ℝ} {B : ℝ}
    (hs : HasCompactSupport q) (hSupp : tsupport q ⊆ Ioo 0 B) (hMean : ∫ x, q x = 0) :
    tsupport (fun s => ∫ x in 0..s, q x) ⊆ Ioo 0 B := by
  by_cases he : (tsupport q).Nonempty
  · obtain ⟨l, hl⟩ := hs.exists_isLeast he
    obtain ⟨u, hu⟩ := hs.exists_isGreatest he
    have hl' := hSupp hl.1
    have hu' := hSupp hu.1
    have hClosed : tsupport q ⊆ Icc l u := fun s h => ⟨hl.2 h, hu.2 h⟩
    suffices hp : support (fun s => ∫ x in 0..s, q x) ⊆ Icc l u by
      exact (closure_minimal hp isClosed_Icc).trans (fun _ h => ⟨hl'.1.trans_le h.1, h.2.trans_lt hu'.2⟩)
    intro s hs'
    by_contra hn
    rcases lt_or_ge s l with hsl | hsl
    · apply hs'
      change (∫ x in 0..s, q x) = 0
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · exact intervalIntegral.integral_zero
      · intro x hx
        have hUpper : x ≤ max 0 s := hx.2
        exact image_eq_zero_of_notMem_tsupport fun h =>
          ((max_lt hl'.1 hsl).not_ge ((hClosed h).1.trans hUpper))
    · have hsu : u < s := lt_of_not_ge fun h => hn ⟨hsl,h⟩
      apply hs'
      change (∫ x in 0..s, q x) = 0
      rw [intervalIntegral.integral_eq_integral_of_support_subset, hMean]
      exact fun x h => ⟨(hSupp (subset_tsupport q h)).1,
        (hClosed (subset_tsupport q h)).2.trans hsu.le⟩
  · have hZero : q = 0 := by
      ext x
      exact image_eq_zero_of_notMem_tsupport fun h => he ⟨x,h⟩
    simp [hZero]

private theorem areaEnclosure_primitive_smooth {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (fun s => ∫ x in 0..s, q x) := by
  have hDer (s : ℝ) : HasDerivAt (fun t => ∫ x in 0..t, q x) (q s) s :=
    intervalIntegral.integral_hasDerivAt_right (hq.continuous.intervalIntegrable 0 s)
      hq.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hq.continuous.continuousAt
  have hEq : deriv (fun s => ∫ x in 0..s, q x) = q := funext fun s => (hDer s).deriv
  have h : ContDiff ℝ (∞ + 1) (fun s => ∫ x in 0..s, q x) :=
    contDiff_succ_iff_deriv.mpr ⟨fun s => (hDer s).differentiableAt, by simp, hEq.symm ▸ hq⟩
  simpa using h

private theorem areaEnclosure_quotient_smooth {Q : ℝ → ℝ} (hQ : ContDiff ℝ ∞ Q)
    {B : ℝ} (hSupp : tsupport Q ⊆ Ioo 0 B) : ContDiff ℝ ∞ (fun s => Q s / s) := by
  apply contDiff_iff_contDiffAt.mpr
  intro s
  by_cases h : s = 0
  · subst s
    have hOpen : (tsupport Q)ᶜ ∈ 𝓝 (0 : ℝ) :=
      isClosed_closure.isOpen_compl.mem_nhds (fun h => (hSupp h).1.false)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hOpen] with x hx
    rw [image_eq_zero_of_notMem_tsupport hx, zero_div]
  · exact hQ.contDiffAt.div contDiffAt_id h

private theorem areaEnclosure_quotient_fourier_deriv {Q : ℝ → ℝ} {B : ℝ}
    (hQ : ContDiff ℝ ∞ Q) (hSupp : tsupport Q ⊆ Ioo 0 B) (p : ℝ) :
    HasDerivAt (transform1 (fun s => Q s / s)) (-Complex.I * transform1 Q p) p := by
  let K (s : ℝ) := Q s/s
  let F (s : ℝ) := (Q s : ℂ)
  let G (s : ℝ) := (K s : ℂ)
  let A : ℝ := 2*Real.pi
  have hK := areaEnclosure_quotient_smooth hQ hSupp
  have hQS : HasCompactSupport Q := isCompact_Icc.of_isClosed_subset isClosed_closure
    (hSupp.trans Ioo_subset_Icc_self)
  have hKS : HasCompactSupport K := by
    have hKmul : K = Q * (fun s => s⁻¹) := funext fun s => div_eq_mul_inv _ _
    rw [hKmul]
    exact hQS.mul_right
  have hQi : Integrable Q := hQ.continuous.integrable_of_hasCompactSupport hQS
  have hKi : Integrable K := hK.continuous.integrable_of_hasCompactSupport hKS
  have hMul (s : ℝ) : s * K s = Q s := by
    by_cases h : s = 0
    · subst s
      rw [zero_mul, image_eq_zero_of_notMem_tsupport (fun h => (hSupp h).1.false)]
    · exact mul_div_cancel₀ _ h
  have hMoment : (fun s : ℝ => s • G s) = F := by
    funext s
    simpa only [G,F,Complex.real_smul,Complex.ofReal_mul] using congrArg Complex.ofReal (hMul s)
  have hGi : Integrable G := Complex.ofRealCLM.integrable_comp hKi
  have hFi : Integrable F := Complex.ofRealCLM.integrable_comp hQi
  have hD := Real.hasDerivAt_fourier hGi (hMoment.symm ▸ hFi) (p/A)
  have hIntegrand : (fun s : ℝ => (-2 * Real.pi * Complex.I * (s : ℂ)) • G s) =
      fun s => (-(A : ℂ) * Complex.I) * F s := by
    funext s
    have hs := congrFun hMoment s
    simp only [Complex.real_smul] at hs
    simp only [smul_eq_mul, mul_assoc, hs, A, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [hIntegrand, Real.fourier_real_eq_integral_exp_smul] at hD
  simp only [smul_eq_mul] at hD
  simp_rw [mul_left_comm _ (-(A : ℂ) * Complex.I) (F _)] at hD
  have hFval : (𝓕 F) (p/A) = ∫ s, Complex.exp ((-2 * Real.pi * s * (p/A) : ℝ) * Complex.I) * F s := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    rfl
  rw [integral_const_mul, ← hFval] at hD
  have hScaled := ((hD.scomp p ((hasDerivAt_id p).div_const A)).div_const
    (Real.sqrt (2*Real.pi) : ℂ))
  have hFun : (fun x => (𝓕 G) (id x/A) / (Real.sqrt (2*Real.pi) : ℂ)) = transform1 K :=
    funext fun x => (transform1_normalized_fourier hKi x).symm
  rw [Function.comp_def, hFun] at hScaled
  rw [transform1_normalized_fourier hQi p]
  change HasDerivAt (transform1 K) _ p
  convert hScaled using 1
  simp only [Complex.real_smul, one_div, Complex.ofReal_inv]
  have hA : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [A]; positivity)
  field_simp
  ring

/-- The signed primitive divided by the actual offset has the positive
frequency tail in the shape correction, with the literal coefficient. -/
theorem areaEnclosure_tensorShape_tail {q : ℝ → ℝ} {B : ℝ}
    (hq : ContDiff ℝ ∞ q) (hs : HasCompactSupport q) (hSupp : tsupport q ⊆ Ioo 0 B)
    (hMean : ∫ x, q x = 0) {p : ℝ} (hp : 0 < p) :
    let Q (s : ℝ) := ∫ x in 0..s, q x
    let K (s : ℝ) := Q s/s
    ContDiff ℝ ∞ K ∧ tsupport K ⊆ Ioo 0 B ∧
      (∫ v in Ioi p, transform1 q v / (v : ℂ)) = transform1 K p := by
  dsimp only
  let Q (s : ℝ) := ∫ x in 0..s, q x
  let K (s : ℝ) := Q s/s
  have hQ := areaEnclosure_primitive_smooth hq
  have hQSupp := areaEnclosure_primitive_support hs hSupp hMean
  have hQS : HasCompactSupport Q := isCompact_Icc.of_isClosed_subset isClosed_closure
    (hQSupp.trans Ioo_subset_Icc_self)
  have hK := areaEnclosure_quotient_smooth hQ hQSupp
  have hKS : tsupport K ⊆ Ioo 0 B := by
    change tsupport (fun s => Q s / s) ⊆ _
    exact (tsupport_mul_subset_left (f := Q) (g := fun s => s⁻¹)).trans hQSupp
  have hKc : HasCompactSupport K := isCompact_Icc.of_isClosed_subset isClosed_closure
    (hKS.trans Ioo_subset_Icc_self)
  have hDerQ : deriv Q = q := funext fun s => hq.continuous.deriv_integral q 0 s
  have hFourier q' : transform1 q q' = Complex.I * (q' : ℂ) * transform1 Q q' := by
    rw [← transform1_deriv_compact hQ hQS, hDerQ]
  have hDer (v : ℝ) (hv : v ∈ Ici p) :
      HasDerivAt (transform1 K) (-(transform1 q v/(v : ℂ))) v := by
    convert areaEnclosure_quotient_fourier_deriv hQ hQSupp v using 1
    rw [hFourier]
    have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp.trans_le hv).ne'
    field_simp
    ring
  obtain ⟨F,hF⟩ := transform1_schwartz hQ hQS
  obtain ⟨G,hG⟩ := transform1_schwartz hK hKc
  have hI : IntegrableOn (fun v => -(transform1 q v/(v : ℂ))) (Ioi p) := by
    have hFI : Integrable (fun v => -Complex.I * F v) := F.integrable.const_mul _
    refine hFI.integrableOn.congr_fun ?_ measurableSet_Ioi
    intro v hv
    change -Complex.I * F v = -(transform1 q v / (v : ℂ))
    rw [hFourier, hF]
    have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp.trans hv).ne'
    field_simp
    ring
  have hLim : Tendsto (transform1 K) atTop (𝓝 0) :=
    hG ▸ G.tendsto_cocompact.mono_left atTop_le_cocompact
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hDer hI hLim
  rw [integral_neg, zero_sub, neg_inj] at h
  exact ⟨hK,hKS,h⟩

private theorem transform1_sub_twice {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (p : ℝ) : transform1 (fun x => f x - 2*g x) p = transform1 f p - 2*transform1 g p := by
  have hInt : Integrable (fun x => f x - 2*g x) := hf.sub (hg.const_mul 2)
  rw [transform1_of_integrable hInt, transform1_of_integrable hf, transform1_of_integrable hg]
  have hEq : (fun x : ℝ => cis (-p*x) * (↑(f x - 2*g x : ℝ) : ℂ)) =
      fun x => wave p x * (f x : ℂ) - 2 * (wave p x * (g x : ℂ)) := by
    funext x
    unfold wave
    push_cast
    ring
  rw [hEq, integral_sub (wave_integrable hf p) ((wave_integrable hg p).const_mul 2),
    integral_const_mul]
  unfold wave
  ring

/-- The original tensor shape operation preserves the strict plane-offset
support of the original Cauchy pair and has the exact frequency correction
on the entire positive axis. -/
theorem areaEnclosureCauchyProfile_tensorShape {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a))
    (n : Angle) (i j : Axis) :
    let q := areaEnclosureCauchyProfile b z n (tt i j)
    ContDiff ℝ ∞ (tensorT q) ∧ tsupport (tensorT q) ⊆ Ioo 0 (2*b) ∧
    ∀ p : ℝ, 0 < p → transform1 (tensorT q) p =
      areaEnclosureTipCauchyFrequency b z p n (tt i j) -
        2 * ∫ v in Ioi p, areaEnclosureTipCauchyFrequency b z v n (tt i j) / (v : ℂ) := by
  let q := areaEnclosureCauchyProfile b z n (tt i j)
  let K (s : ℝ) := (∫ x in 0..s, q x)/s
  obtain ⟨hq,hqS,hqF⟩ := areaEnclosureCauchyProfile_law hab z hQ hP n (tt i j)
  have hqC : HasCompactSupport q := isCompact_Icc.of_isClosed_subset isClosed_closure
    (hqS.trans Ioo_subset_Icc_self)
  have hMean := areaEnclosureCauchyProfile_tensorMean hab z hQ hP n i j
  have hTail := fun {p : ℝ} (hp : 0 < p) => areaEnclosure_tensorShape_tail hq hqC hqS hMean hp
  obtain ⟨hK,hKS,_⟩ := hTail zero_lt_one
  have hKC : HasCompactSupport K := isCompact_Icc.of_isClosed_subset isClosed_closure
    (hKS.trans Ioo_subset_Icc_self)
  have hShape : tensorT q = fun s => q s - 2*K s := by
    funext s
    simp only [tensorT,K,div_eq_mul_inv]
    ring
  change ContDiff ℝ ∞ (tensorT q) ∧ _
  rw [hShape]
  refine ⟨hq.sub (contDiff_const.mul hK), ?_, ?_⟩
  · exact tsupport_sub q (fun s => 2*K s) |>.trans
      (union_subset hqS (tsupport_mul_subset_right.trans hKS))
  · intro p hp
    rw [transform1_sub_twice (hq.continuous.integrable_of_hasCompactSupport hqC)
      (hK.continuous.integrable_of_hasCompactSupport hKC), ← (hTail hp).2.2, hqF]
    simp_rw [hqF]

end QG.Scalar.Laboratory
