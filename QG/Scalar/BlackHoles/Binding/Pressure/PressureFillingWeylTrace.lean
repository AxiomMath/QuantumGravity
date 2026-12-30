import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylPhaseVolume

/-! Hilbert–Schmidt identities and trace estimates for the filling calculus. -/

noncomputable section

open Filter FourierTransform Function MeasureTheory Set QG.ScalarModel
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace QG.Scalar.Binding.PressureFillingWeylTrace

open PressureFillingSemiclassical (Spatial weylKernel weylKernel_fourier weylKernel_measurable)
open PressureFillingWeylComposition (HasPositionWeylKernel rowRead)
open private midpointOffset from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingSemiclassical
open private frequencySlice_compact weylPosition_ae_rowRead from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylComposition

private abbrev μ : Measure Space3 := volume
private abbrev μ₂ : Measure (Space3 × Space3) := μ.prod μ

private theorem lp_norm_sq_integral {X : Type*} [MeasurableSpace X] {m : Measure X}
    (v : Lp ℂ 2 m) : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂m := by
  have hv : ‖v‖ = Real.sqrt (∫ x, ‖v x‖ ^ 2 ∂m) := by
    change lpNorm (⇑v) 2 m = _
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) (Lp.aestronglyMeasurable v)]
    norm_num [Real.sqrt_eq_rpow, Real.rpow_two]
  rw [hv, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private theorem lp_sq_integrable {X : Type*} [MeasurableSpace X] {m : Measure X}
    (v : Lp ℂ 2 m) : Integrable (fun x => ‖v x‖ ^ 2) m :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)

private theorem basis_row_hasSum {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (basis : HilbertBasis I ℂ H) (row : H) :
    HasSum (fun i => ‖⟪row, basis i⟫_ℂ‖ ^ 2) (‖row‖ ^ 2) := by
  have h := Complex.hasSum_re (basis.hasSum_inner_mul_inner row row)
  rw [show (⟪row, row⟫_ℂ).re = ‖row‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) row] at h
  convert h using 1
  ext i
  have hc : ⟪basis i, row⟫_ℂ = conj ⟪row, basis i⟫_ℂ := (inner_conj_symm (basis i) row).symm
  rw [hc, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Exact Hilbert–Schmidt mass for an operator represented by square-integrable
Hilbert-space rows. The countable basis lets all row reads hold simultaneously. -/
theorem hilbertSchmidt_sq_of_rows {H X I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace X] [Countable I] {m : Measure X} (A : H →L[ℂ] Lp ℂ 2 m) (row : X → H)
    (hA : ∀ v, A v =ᵐ[m] fun x => ⟪row x, v⟫_ℂ)
    (hRow : Integrable (fun x => ‖row x‖ ^ 2) m) (basis : HilbertBasis I ℂ H) :
    HasSum (fun i => ‖A (basis i)‖ ^ 2) (∫ x, ‖row x‖ ^ 2 ∂m) := by
  let f (i : I) (x : X) := ‖A (basis i) x‖ ^ 2
  have hfi (i : I) : Integrable (f i) m := lp_sq_integrable _
  have hAE : ∀ᵐ x ∂m, ∀ i, A (basis i) x = ⟪row x, basis i⟫_ℂ :=
    ae_all_iff.mpr fun i => hA (basis i)
  have hPoint : (fun x => ∑' i, ENNReal.ofReal (f i x)) =ᵐ[m]
      fun x => ENNReal.ofReal (‖row x‖ ^ 2) := by
    filter_upwards [hAE] with x hx
    have hs := basis_row_hasSum basis (row x)
    simp only [f, hx]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable, hs.tsum_eq]
  have hExact : (∑' i, ENNReal.ofReal (‖A (basis i)‖ ^ 2)) =
      ENNReal.ofReal (∫ x, ‖row x‖ ^ 2 ∂m) := by
    have he (i : I) : ENNReal.ofReal (‖A (basis i)‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (f i x) ∂m :=
      (congrArg ENNReal.ofReal (lp_norm_sq_integral (A (basis i)))).trans
        (ofReal_integral_eq_lintegral_ofReal (hfi i) (ae_of_all _ fun _ => sq_nonneg _))
    simp_rw [he]
    rw [← lintegral_tsum (fun i => (hfi i).aemeasurable.ennreal_ofReal), lintegral_congr_ae hPoint,
      ← ofReal_integral_eq_lintegral_ofReal hRow (ae_of_all _ fun _ => sq_nonneg _)]
  have hSum : Summable (fun i => ‖A (basis i)‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using
      (ENNReal.summable_toReal (hExact.trans_ne ENNReal.ofReal_ne_top))
  have hReal := congrArg ENNReal.toReal hExact
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)] at hReal
  have hEq : (∑' i, ‖A (basis i)‖ ^ 2) = ∫ x, ‖row x‖ ^ 2 ∂m := by
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)] using hReal
  rw [← hEq]
  exact hSum.hasSum

private def midpointShear : (Space3 × Space3) ≃ᵐ (Space3 × Space3) where
  toFun q := (midpointOffset q.1 q.2, q.2)
  invFun q := (q.1 - (1 / 2 : ℝ) • q.2, q.2)
  left_inv q := by simp [midpointOffset]
  right_inv q := by simp [midpointOffset]
  measurable_toFun := by
    change Measurable (fun q : Space3 × Space3 => (midpointOffset q.1 q.2, q.2))
    unfold midpointOffset
    fun_prop
  measurable_invFun := by
    change Measurable (fun q : Space3 × Space3 => (q.1 - (1 / 2 : ℝ) • q.2, q.2))
    fun_prop

private theorem midpointShear_preserving : MeasurePreserving midpointShear μ₂ μ₂ := by
  let shift (z x : Space3) := x + (1 / 2 : ℝ) • z
  have hShift : Measurable (uncurry shift) := by unfold uncurry shift; fun_prop
  have hProd := (MeasurePreserving.id μ).skew_product hShift
    (ae_of_all _ fun z => (measurePreserving_add_right μ ((1 / 2 : ℝ) • z)).map_eq)
  have hSwap : MeasurePreserving Prod.swap μ₂ μ₂ := Measure.measurePreserving_swap
  exact hSwap.comp (hProd.comp hSwap)

private def frequencySlice {a : Space3 × Space3 → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (x : Space3) : 𝓢(Space3, ℂ) :=
  (frequencySlice_compact hc x).toSchwartzMap (ha.comp (contDiff_const.prodMk contDiff_id))

private theorem schwartz_plancherel_sq (f : 𝓢(Space3, ℂ)) :
    (∫ z, ‖(𝓕 f) z‖ ^ 2 ∂μ) = ∫ z, ‖f z‖ ^ 2 ∂μ := by
  have h (g : 𝓢(Space3, ℂ)) : ‖g.toLp 2 μ‖ ^ 2 = ∫ z, ‖g z‖ ^ 2 ∂μ :=
    (lp_norm_sq_integral (g.toLp 2 μ)).trans (integral_congr_ae ((g.coeFn_toLp 2 μ).mono
      fun _ hx => congrArg (fun w : ℂ => ‖w‖ ^ 2) hx))
  rw [← h, ← h, ← SchwartzMap.toLp_fourier_eq, Lp.norm_fourier_eq]

private theorem centered_slice_sq {a : Space3 × Space3 → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) {K : ℝ} (hK : 0 < K) (x : Space3) :
    let R := K / (2 * Real.pi)
    let F := fun z : Space3 => ‖weylKernel a K (midpointShear.symm (x,z))‖ ^ 2
    Integrable F μ ∧ (∫ z, F z ∂μ) = R ^ 3 * ∫ ξ, ‖a (x,ξ)‖ ^ 2 ∂μ := by
  let R := K / (2 * Real.pi)
  have hR : 0 < R := by dsimp [R]; positivity
  let f := frequencySlice ha hc x
  let p (z : Space3) := ‖(𝓕 f) z‖ ^ 2
  have hp : Integrable p μ :=
    (lp_sq_integrable ((𝓕 f).toLp 2 μ)).congr (((𝓕 f).coeFn_toLp 2 μ).mono
      fun z hz => congrArg (fun w : ℂ => ‖w‖ ^ 2) hz)
  have he (z : Space3) : ‖weylKernel a K (midpointShear.symm (x,z))‖ ^ 2 =
      (R ^ 3) ^ 2 * p (R • z) := by
    rw [weylKernel_fourier, norm_smul, Real.norm_of_nonneg (pow_nonneg hR.le _), mul_pow]
    have hmid : midpointOffset (x - (1 / 2 : ℝ) • z) z = x := by simp [midpointOffset]
    change (R ^ 3) ^ 2 * ‖𝓕 (fun ξ => a (midpointOffset (x - (1 / 2 : ℝ) • z) z, ξ)) (R • z)‖ ^ 2 =
      (R ^ 3) ^ 2 * ‖(𝓕 f) (R • z)‖ ^ 2
    rw [hmid, SchwartzMap.fourier_coe]
    rfl
  simp_rw [he]
  have hpR : Integrable (fun z => p (R • z)) μ :=
    hp.comp_smul hR.ne'
  refine ⟨hpR.const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg μ p R (hR := hR.le)]
  have hdim : Module.finrank ℝ Space3 = 3 := by norm_num [finrank_euclideanSpace]
  rw [hdim, smul_eq_mul]
  calc
    _ = R ^ 3 * ∫ z, p z ∂μ := by field_simp [hR.ne']
    _ = _ := congrArg (R ^ 3 * ·) (schwartz_plancherel_sq f)

/-- The squared Lebesgue norm of the literal displacement kernel. The
midpoint shear preserves phase volume and the momentum change costs the
three-dimensional Jacobian `(K / (2π))³`. -/
theorem weylKernel_integral_sq {a : Space3 × Space3 → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) {K : ℝ} (hK : 0 < K) :
    Integrable (fun q => ‖weylKernel a K q‖ ^ 2) μ₂ ∧
      (∫ q, ‖weylKernel a K q‖ ^ 2 ∂μ₂) =
        (K / (2 * Real.pi)) ^ 3 * ∫ q, ‖a q‖ ^ 2 ∂μ₂ := by
  let f := fun q => ‖weylKernel a K q‖ ^ 2
  let F := f ∘ midpointShear.symm
  have hF : AEStronglyMeasurable F μ₂ :=
    (((weylKernel_measurable ha.continuous K).norm.pow_const 2).comp
      midpointShear.symm.measurable).aestronglyMeasurable
  have ha₂ : Integrable (fun q => ‖a q‖ ^ 2) μ₂ :=
    (ha.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hc.mono fun q hq => by contrapose! hq; simp [notMem_support.mp hq])
  have hRow := centered_slice_sq ha hc hK
  have hFi : Integrable F μ₂ := by
    refine (integrable_prod_iff hF).mpr ⟨ae_of_all _ fun x => (hRow x).1, ?_⟩
    refine (ha₂.integral_prod_left.const_mul ((K / (2 * Real.pi)) ^ 3)).congr (ae_of_all _ fun x => ?_)
    change _ = ∫ z, ‖F (x,z)‖ ∂μ
    simp only [F, f, Function.comp_def, Real.norm_of_nonneg (sq_nonneg _)]
    exact (hRow x).2.symm
  refine ⟨by simpa only [F, Function.comp_def, MeasurableEquiv.symm_apply_apply] using
    midpointShear_preserving.integrable_comp_of_integrable hFi, ?_⟩
  calc
    _ = ∫ q, F q ∂μ₂ := by
      simpa only [F, Function.comp_def, MeasurableEquiv.symm_apply_apply] using
        midpointShear_preserving.integral_comp midpointShear.measurableEmbedding F
    _ = ∫ x, ∫ z, F (x,z) ∂μ ∂μ := integral_prod _ hFi
    _ = ∫ x, (K / (2 * Real.pi)) ^ 3 * ∫ ξ, ‖a (x,ξ)‖ ^ 2 ∂μ ∂μ :=
      integral_congr_ae (ae_of_all _ fun x => (hRow x).2)
    _ = _ := by rw [integral_const_mul, ← integral_prod _ ha₂]

private def kernelFunctional (k : Space3 × Space3 → ℂ) (x y : Space3) : ℂ :=
  conj (k (x, y - x))

private def kernelRow (k : Space3 × Space3 → ℂ) (x : Space3) : Spatial := by
  classical
  exact if h : MemLp (kernelFunctional k x) 2 μ then h.toLp _ else 0

private theorem kernelFunctional_aeLp {k : Space3 × Space3 → ℂ} (hk : Measurable k)
    (hi : Integrable (fun q => ‖k q‖ ^ 2) μ₂) : ∀ᵐ x ∂μ, MemLp (kernelFunctional k x) 2 μ := by
  filter_upwards [hi.prod_right_ae] with x hx
  have hm : Measurable (kernelFunctional k x) :=
    Complex.continuous_conj.measurable.comp (hk.comp (measurable_const.prodMk
      (measurable_id.sub measurable_const)))
  have hPres : MeasurePreserving (fun y : Space3 => y - x) μ μ := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right μ (-x)
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr ?_
  simpa only [Function.comp_def, kernelFunctional, Complex.norm_conj] using
    hPres.integrable_comp_of_integrable hx

private theorem kernelRow_sq {k : Space3 × Space3 → ℂ} {x : Space3}
    (hx : MemLp (kernelFunctional k x) 2 μ) :
    ‖kernelRow k x‖ ^ 2 = ∫ z, ‖k (x,z)‖ ^ 2 ∂μ := by
  rw [kernelRow, dite_eq_left hx, lp_norm_sq_integral]
  calc
    _ = ∫ y, ‖k (x, y - x)‖ ^ 2 ∂μ :=
      integral_congr_ae (hx.coeFn_toLp.mono (fun y hy => by rw [hy, kernelFunctional, Complex.norm_conj]))
    _ = _ := by
      let e := MeasurableEquiv.addRight (-x)
      have h := (measurePreserving_add_right μ (-x)).integral_comp e.measurableEmbedding
        (fun z => ‖k (x,z)‖ ^ 2)
      change (∫ y, ‖k (x, y + -x)‖ ^ 2 ∂μ) = ∫ z, ‖k (x,z)‖ ^ 2 ∂μ at h
      simpa only [sub_eq_add_neg] using h

private theorem kernelRow_inner {k : Space3 × Space3 → ℂ} {x : Space3}
    (hx : MemLp (kernelFunctional k x) 2 μ) (v : Spatial) :
    ⟪kernelRow k x, v⟫_ℂ = rowRead k v x := by
  rw [kernelRow, dite_eq_left hx, L2.inner_def]
  calc
    _ = ∫ y, k (x,y - x) * v y ∂μ := by
      apply integral_congr_ae
      filter_upwards [hx.coeFn_toLp] with y hy
      rw [RCLike.inner_apply', hy, kernelFunctional, Complex.conj_conj]
    _ = _ := by
      have h := (measurePreserving_add_left μ x).integral_comp
        (MeasurableEquiv.addLeft x).measurableEmbedding (fun y : Space3 => k (x,y - x) * v y)
      change (∫ z, k (x,x + z - x) * v (x + z) ∂μ) = ∫ y, k (x,y - x) * v y ∂μ at h
      simpa only [add_sub_cancel_left, rowRead] using h.symm

/-- A displacement kernel with an almost-everywhere row read has Hilbert–Schmidt
square equal to its squared Lebesgue norm. This also applies to a difference
kernel when the row read is known for the operator difference. -/
theorem displacementKernel_hilbertSchmidt_sq {k : Space3 × Space3 → ℂ} (hk : Measurable k)
    (hi : Integrable (fun q => ‖k q‖ ^ 2) μ₂) {T : Spatial →L[ℂ] Spatial}
    (hT : ∀ v, (T v : Space3 → ℂ) =ᵐ[μ] rowRead k v) {I : Type*} [Countable I]
    (basis : HilbertBasis I ℂ Spatial) :
    HasSum (fun i => ‖T (basis i)‖ ^ 2) (∫ q, ‖k q‖ ^ 2 ∂μ₂) := by
  have hMem := kernelFunctional_aeLp hk hi
  have hRowNorm : (fun x => ‖kernelRow k x‖ ^ 2) =ᵐ[μ]
      fun x => ∫ z, ‖k (x,z)‖ ^ 2 ∂μ := hMem.mono fun _ hx => kernelRow_sq hx
  have hA (v : Spatial) : T v =ᵐ[μ] fun x => ⟪kernelRow k x, v⟫_ℂ :=
    (hT v).trans (hMem.mono fun _ hx => (kernelRow_inner hx v).symm)
  have h := hilbertSchmidt_sq_of_rows T (kernelRow k) hA (hi.integral_prod_left.congr hRowNorm.symm) basis
  rw [integral_congr_ae hRowNorm, ← integral_prod _ hi] at h
  exact h

/-- A first-order kernel remainder with a square-integrable displacement
envelope and output sections of volume at most `V K³` has squared
Lebesgue norm at most order `K`. The supporting set may vary with the
displacement, so sheared momentum boxes fit the hypothesis. -/
theorem displacementKernel_sq_remainder {k : Space3 × Space3 → ℂ} (hk : Measurable k)
    {g : Space3 → ℝ} (hg : Integrable (fun z => g z ^ 2) μ)
    {K C V : ℝ} (hK : 0 < K)
    (hSections : ∀ z : Space3, ∃ S : Set Space3, MeasurableSet S ∧ μ S ≠ (∞ : ℝ≥0∞) ∧
      (μ S).toReal ≤ V * K ^ 3 ∧ ∀ x ∉ S, k (x,z) = 0)
    (hBound : ∀ x z, ‖k (x,z)‖ ≤ (C / K) * g z) :
    Integrable (fun q => ‖k q‖ ^ 2) μ₂ ∧
      (∫ q, ‖k q‖ ^ 2 ∂μ₂) ≤ (V * C ^ 2 * ∫ z, g z ^ 2 ∂μ) * K := by
  let f := fun q => ‖k q‖ ^ 2
  let D := V * C ^ 2 * K
  have hm : AEStronglyMeasurable f μ₂ := (hk.norm.pow_const 2).aestronglyMeasurable
  have hRow (z : Space3) : Integrable (fun x => f (x,z)) μ ∧
      (∫ x, f (x,z) ∂μ) ≤ D * g z ^ 2 := by
    obtain ⟨S, hS, hSfin, hSV, hSupp⟩ := hSections z
    let G := S.indicator fun _ => ((C / K) * g z) ^ 2
    have hOn : IntegrableOn (fun _ : Space3 => ((C / K) * g z) ^ 2) S μ :=
      integrableOn_const hSfin
    have hG : Integrable G μ := hOn.integrable_indicator hS
    have hdom (x : Space3) : f (x,z) ≤ G x := by
      by_cases hx : x ∈ S
      · unfold G
        rw [indicator_of_mem hx]
        exact pow_le_pow_left₀ (norm_nonneg _) (hBound x z) 2
      · simp [f, G, hx, hSupp x hx]
    have hfi : Integrable (fun x => f (x,z)) μ := hG.mono'
      (((hk.comp (measurable_id.prodMk measurable_const)).norm.pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun x => by simpa only [f, Real.norm_of_nonneg (sq_nonneg _)] using hdom x)
    refine ⟨hfi, (integral_mono hfi hG hdom).trans ?_⟩
    unfold G
    rw [integral_indicator_const _ hS, measureReal_def, smul_eq_mul]
    calc
      _ ≤ (V * K ^ 3) * ((C / K) * g z) ^ 2 := mul_le_mul_of_nonneg_right hSV (sq_nonneg _)
      _ = D * g z ^ 2 := by dsimp [D]; field_simp [hK.ne']
  have hout : Integrable (fun z => ∫ x, f (x,z) ∂μ) μ := by
    refine (hg.const_mul D).mono' hm.prod_swap.integral_prod_right' (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
    exact (hRow z).2
  have hf : Integrable f μ₂ := by
    refine (integrable_prod_iff' hm).mpr ⟨ae_of_all _ (fun z => (hRow z).1), ?_⟩
    simpa only [f, Real.norm_of_nonneg (sq_nonneg _)] using hout
  refine ⟨hf, ?_⟩
  rw [integral_prod_symm _ hf]
  refine (integral_mono hout (hg.const_mul D) (fun z => (hRow z).2)).trans_eq ?_
  rw [integral_const_mul]
  dsimp [D]
  ring

/-- The Hilbert–Schmidt norm squared of the exact Weyl operator on scalar
Lebesgue `L²(ℝ³)`, computed in any countable Hilbert basis. -/
theorem weyl_hilbertSchmidt_sq {a : Space3 × Space3 → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) {K : ℝ} (hK : 0 < K) {T : Spatial →L[ℂ] Spatial}
    (hT : HasPositionWeylKernel a K T) {I : Type*} [Countable I] (basis : HilbertBasis I ℂ Spatial) :
    HasSum (fun i => ‖T (basis i)‖ ^ 2)
      ((K / (2 * Real.pi)) ^ 3 * ∫ q, ‖a q‖ ^ 2 ∂μ₂) := by
  obtain ⟨hi, hNorm⟩ := weylKernel_integral_sq ha hc hK
  rw [← hNorm]
  exact displacementKernel_hilbertSchmidt_sq (weylKernel_measurable ha.continuous K) hi
    (weylPosition_ae_rowRead ha hc hK hT) basis

/-- The Hilbert–Schmidt square in a finite orthonormal component expansion
is the sum of the scalar Weyl Hilbert–Schmidt squares. -/
theorem matrixWeyl_hilbertSchmidt_sq {J I : Type*} [Fintype J] [Countable I]
    (a : Space3 × Space3 → Matrix J J ℂ) (T : J → J → Spatial →L[ℂ] Spatial)
    (ha : ∀ i j, ContDiff ℝ ∞ (fun q => a q i j))
    (hc : ∀ i j, HasCompactSupport (fun q => a q i j)) {K : ℝ} (hK : 0 < K)
    (hT : ∀ i j, HasPositionWeylKernel (fun q => a q i j) K (T i j))
    (basis : HilbertBasis I ℂ Spatial) :
    (∑ i, ∑ j, ∑' k, ‖T i j (basis k)‖ ^ 2) =
      (K / (2 * Real.pi)) ^ 3 * ∫ q, ∑ i, ∑ j, ‖a q i j‖ ^ 2 ∂μ₂ := by
  have hEntry (i j : J) :
      (∑' k, ‖T i j (basis k)‖ ^ 2) =
        (K / (2 * Real.pi)) ^ 3 * ∫ q, ‖a q i j‖ ^ 2 ∂μ₂ :=
    (weyl_hilbertSchmidt_sq (ha i j) (hc i j) hK (hT i j) basis).tsum_eq
  have hIntegrable (i j : J) : Integrable (fun q => ‖a q i j‖ ^ 2) μ₂ :=
    ((ha i j).continuous.norm.pow 2).integrable_of_hasCompactSupport
      ((hc i j).mono fun q hq => by contrapose! hq; simp [notMem_support.mp hq])
  have hCol (i : J) :
      (∑ j, ∫ q, ‖a q i j‖ ^ 2 ∂μ₂) = ∫ q, ∑ j, ‖a q i j‖ ^ 2 ∂μ₂ :=
    (integral_finsetSum _ (fun j _ => hIntegrable i j)).symm
  simp_rw [hEntry, ← Finset.mul_sum, hCol]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hIntegrable i j))]

open PressureFillingWeylPhaseVolume (scalarTTProjection scalarTTProjection_gram_trace)

/-- The pointwise Hilbert–Schmidt square of a real scalar symbol times the
scalar-plus-TT projection is three times the scalar square. -/
theorem scalarTT_frobenius_sq {k : Space3} (hk : k ≠ 0) (s : ℝ) :
    (∑ i : Component, ∑ j : Component,
      ‖((s : ℂ) • scalarTTProjection k) i j‖ ^ 2) = 3 * s ^ 2 := by
  let C := (s : ℂ) • scalarTTProjection k
  have h := scalarTTProjection_gram_trace hk s 0
  change ((C.conjTranspose * C) ^ (0 + 1)).trace = 3 * (s : ℂ) ^ (2 * (0 + 1)) at h
  simp only [zero_add, pow_one, mul_one] at h
  have he : (C.conjTranspose * C).trace =
      ((∑ i : Component, ∑ j : Component, ‖C i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]
    exact Finset.sum_comm
  rw [he] at h
  exact_mod_cast h

/-- The scalar-plus-TT matrix Weyl Hilbert–Schmidt identity before operator
composition. The real scalar can be the position symbol or its square.
When the surrounding gates have a plateau around its support, their
pointwise contribution is one. -/
theorem scalarTT_weyl_hilbertSchmidt_sq {I : Type*} [Countable I]
    (s : Space3 × Space3 → ℝ) (hZero : ∀ x : Space3, s (x,0) = 0)
    (T : Component → Component → Spatial →L[ℂ] Spatial) {K : ℝ} (hK : 0 < K)
    (ha : ∀ i j, ContDiff ℝ ∞ (fun q : Space3 × Space3 =>
      ((s q : ℂ) • scalarTTProjection q.2) i j))
    (hc : ∀ i j, HasCompactSupport (fun q : Space3 × Space3 =>
      ((s q : ℂ) • scalarTTProjection q.2) i j))
    (hT : ∀ i j, HasPositionWeylKernel (fun q : Space3 × Space3 =>
      ((s q : ℂ) • scalarTTProjection q.2) i j) K (T i j))
    (basis : HilbertBasis I ℂ Spatial) :
    (∑ i, ∑ j, ∑' k, ‖T i j (basis k)‖ ^ 2) =
      3 * (K / (2 * Real.pi)) ^ 3 * ∫ q, s q ^ 2 ∂μ₂ := by
  rw [matrixWeyl_hilbertSchmidt_sq _ T ha hc hK hT basis]
  have he (q : Space3 × Space3) : (∑ i : Component, ∑ j : Component,
      ‖((s q : ℂ) • scalarTTProjection q.2) i j‖ ^ 2) = 3 * s q ^ 2 := by
    by_cases hq : q.2 = 0
    · obtain ⟨x,k⟩ := q
      change k = 0 at hq
      subst k
      simp [hZero]
    · exact scalarTT_frobenius_sq hq (s q)
  simp_rw [he]
  rw [integral_const_mul]
  ring

private theorem lp_two_sq {I H : Type*} [NormedAddCommGroup H] (v : lp (fun _ : I => H) 2) :
    ‖v‖ ^ 2 = ∑' i, ‖v i‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v)

/-- A squared Hilbert–Schmidt remainder bounded by `D K` changes a
squared Hilbert–Schmidt mass of order `K³` by at most order `K²`. -/
theorem hilbertSchmidt_trace_remainder {I H : Type*} [NormedAddCommGroup H]
    (u v : I → H) {K volumeCoefficient D : ℝ} (hK : 1 ≤ K) (hV : 0 ≤ volumeCoefficient)
    (hD : 0 ≤ D) (hModel : HasSum (fun i => ‖v i‖ ^ 2) (volumeCoefficient * K ^ 3))
    (hErrSummable : Summable (fun i => ‖u i - v i‖ ^ 2))
    (hErr : (∑' i, ‖u i - v i‖ ^ 2) ≤ D * K) :
    Summable (fun i => ‖u i‖ ^ 2) ∧
      |(∑' i, ‖u i‖ ^ 2) - volumeCoefficient * K ^ 3| ≤
        (2 * √D * √volumeCoefficient + D) * K ^ 2 := by
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  let V : lp (fun _ : I => H) 2 := ⟨v, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hModel.summable)⟩
  let E : lp (fun _ : I => H) 2 := ⟨fun i => u i - v i, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hErrSummable)⟩
  let U := E + V
  have hU (i : I) : U i = u i := by
    change (E + V) i = _
    rw [lp.coeFn_add]
    change u i - v i + v i = u i
    exact sub_add_cancel _ _
  have hMass : ‖V‖ ^ 2 = volumeCoefficient * K ^ 3 := (lp_two_sq V).trans hModel.tsum_eq
  have hError : ‖E‖ ^ 2 ≤ D * K := (lp_two_sq E).trans_le hErr
  have hVnorm : ‖V‖ = √volumeCoefficient * K * √K := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hMass, mul_pow, mul_pow, Real.sq_sqrt hV, Real.sq_sqrt hK₀]
    ring
  have hEnorm : ‖E‖ ≤ √D * √K := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rwa [mul_pow, Real.sq_sqrt hD, Real.sq_sqrt hK₀]
  refine ⟨?_, ?_⟩
  · have h := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp U.property
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, hU] using h
  · rw [← hMass, ← show ‖U‖ ^ 2 = ∑' i, ‖u i‖ ^ 2 by simpa only [hU] using lp_two_sq U]
    have hh : |‖U‖ - ‖V‖| ≤ ‖E‖ := by
      simpa only [U, add_sub_cancel_right] using (abs_norm_sub_norm_le U V)
    have hUV : ‖U‖ + ‖V‖ ≤ 2 * ‖V‖ + ‖E‖ := by
      change ‖E + V‖ + ‖V‖ ≤ _
      linarith [norm_add_le E V]
    calc
      _ = |‖U‖ - ‖V‖| * (‖U‖ + ‖V‖) := by
        rw [← abs_of_nonneg (add_nonneg (norm_nonneg U) (norm_nonneg V)), ← abs_mul]
        congr 1
        ring
      _ ≤ ‖E‖ * (2 * ‖V‖ + ‖E‖) :=
        mul_le_mul hh hUV (by positivity) (norm_nonneg _)
      _ ≤ (√D * √K) * (2 * (√volumeCoefficient * K * √K) + √D * √K) := by
        rw [hVnorm]
        gcongr
      _ = 2 * √D * √volumeCoefficient * K ^ 2 + D * K := by
        calc
          _ = 2 * √D * √volumeCoefficient * K * (√K) ^ 2 + (√D) ^ 2 * (√K) ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt hD, Real.sq_sqrt hK₀]; ring
      _ ≤ _ := by
        rw [add_mul]
        have hKK : K ≤ K ^ 2 := by nlinarith
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hKK hD)

/-- Trace bounds for `A = B†B` once its comparison operators have the two
leading Weyl masses and the squared Hilbert–Schmidt errors are bounded by
`D₁ K` and `D₂ K`. The first error compares `B` to the Weyl operator
of the chosen matrix symbol, and the second compares `A` to the Weyl
operator of its squared symbol. -/
theorem positive_power_traces_of_remainders {I H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (basis : HilbertBasis I ℂ H)
    (B B₀ A₀ : H →L[ℂ] H) {K V₁ V₂ D₁ D₂ : ℝ} (hK : 1 ≤ K)
    (hV₁ : 0 ≤ V₁) (hV₂ : 0 ≤ V₂) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hModel₁ : HasSum (fun i => ‖B₀ (basis i)‖ ^ 2) (V₁ * K ^ 3))
    (hModel₂ : HasSum (fun i => ‖A₀ (basis i)‖ ^ 2) (V₂ * K ^ 3))
    (hSummable₁ : Summable (fun i => ‖B (basis i) - B₀ (basis i)‖ ^ 2))
    (hErr₁ : (∑' i, ‖B (basis i) - B₀ (basis i)‖ ^ 2) ≤ D₁ * K)
    (hSummable₂ : Summable (fun i => ‖(B.adjoint.comp B) (basis i) - A₀ (basis i)‖ ^ 2))
    (hErr₂ : (∑' i, ‖(B.adjoint.comp B) (basis i) - A₀ (basis i)‖ ^ 2) ≤ D₂ * K) :
    let A := B.adjoint.comp B
    let Tr₁ := fun i => (⟪basis i, A (basis i)⟫_ℂ).re
    let Tr₂ := fun i => (⟪basis i, A (A (basis i))⟫_ℂ).re
    (Summable Tr₁ ∧ |(∑' i, Tr₁ i) - V₁ * K ^ 3| ≤ (2 * √D₁ * √V₁ + D₁) * K ^ 2) ∧
    (Summable Tr₂ ∧ |(∑' i, Tr₂ i) - V₂ * K ^ 3| ≤ (2 * √D₂ * √V₂ + D₂) * K ^ 2) := by
  let A := B.adjoint.comp B
  have h₁ (v : H) : (⟪v, (B.adjoint.comp B) v⟫_ℂ).re = ‖B v‖ ^ 2 := by
    change (⟪v, B.adjoint (B v)⟫_ℂ).re = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hA : A.adjoint = A := by simp [A, ContinuousLinearMap.adjoint_comp]
  have h₂ (v : H) : (⟪v, (B.adjoint.comp B) ((B.adjoint.comp B) v)⟫_ℂ).re =
      ‖(B.adjoint.comp B) v‖ ^ 2 := by
    change (⟪v, A (A v)⟫_ℂ).re = ‖A v‖ ^ 2
    rw [← hA, ContinuousLinearMap.adjoint_inner_right, hA]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  dsimp only
  simp_rw [h₁, h₂]
  exact ⟨hilbertSchmidt_trace_remainder _ _ hK hV₁ hD₁ hModel₁ hSummable₁ hErr₁,
    hilbertSchmidt_trace_remainder _ _ hK hV₂ hD₂ hModel₂ hSummable₂ hErr₂⟩

/-- A positive eigenvalue list with finite trace has finitely many modes
above a positive threshold. Its first two moments give the lower count,
including the upper spectral bound `M` before taking the semiclassical
limit. -/
theorem threshold_count_lower {I : Type*} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : Summable w) {M θ : ℝ} (hθ : 0 < θ) (hθM : θ < M) (hM : ∀ i, w i ≤ M) :
    ∃ S : Finset I, (∀ i, i ∈ S ↔ θ ≤ w i) ∧
      ((∑' i, w i ^ 2) - θ * ∑' i, w i) / (M * (M - θ)) ≤ (S.card : ℝ) := by
  classical
  have hM₀ : 0 < M := hθ.trans hθM
  have hf : {i : I | θ ≤ w i}.Finite := by
    have hθ' : ENNReal.ofReal θ ≠ 0 := (ENNReal.ofReal_pos.mpr hθ).ne'
    have hs' := ENNReal.finite_const_le_of_tsum_ne_top hs.tsum_ofReal_ne_top hθ'
    exact hs'.subset fun i hi =>
      ENNReal.ofReal_le_ofReal (show θ ≤ w i from hi)
  let S := hf.toFinset
  have hS (i : I) : i ∈ S ↔ θ ≤ w i := hf.mem_toFinset
  refine ⟨S, hS, (div_le_iff₀ (mul_pos hM₀ (sub_pos.mpr hθM))).mpr ?_⟩
  let f (i : I) := if i ∈ S then M * (M - θ) else 0
  have hF (i : I) (hi : i ∉ S) : f i = 0 := ite_eq_right hi
  have hsf : Summable f := summable_of_ne_finset_zero hF
  have hw₂ : Summable (fun i => w i ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun i => by simpa only [pow_two] using mul_le_mul_of_nonneg_right (hM i) (hw i)) (hs.mul_left M)
  have hpoint (i : I) : w i ^ 2 - θ * w i ≤ f i := by
    by_cases hi : i ∈ S
    · rw [show f i = M * (M - θ) from ite_eq_left hi,
        show w i ^ 2 - θ * w i = w i * (w i - θ) by ring]
      exact mul_le_mul (hM i) (sub_le_sub_right (hM i) θ) (sub_nonneg.mpr ((hS i).mp hi)) hM₀.le
    · rw [hF i hi, show w i ^ 2 - θ * w i = w i * (w i - θ) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (hw i) (sub_nonpos.mpr (le_of_not_ge (mt (hS i).mpr hi)))
  have h := (hw₂.sub (hs.mul_left θ)).tsum_le_tsum hpoint hsf
  rw [hw₂.tsum_sub (hs.mul_left θ), hs.tsum_mul_left θ, tsum_eq_sum hF] at h
  simpa [f, Finset.sum_const, nsmul_eq_mul] using h

/-- Mode counting after insertion of lower and upper Weyl trace errors. -/
theorem threshold_count_of_trace_estimates {I : Type*} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : Summable w) {M θ K V₁ V₂ C₁ C₂ : ℝ} (hθ : 0 < θ) (hθM : θ < M) (hM : ∀ i, w i ≤ M)
    (hFirst : (∑' i, w i) ≤ V₁ * K ^ 3 + C₁ * K ^ 2)
    (hSecond : V₂ * K ^ 3 - C₂ * K ^ 2 ≤ ∑' i, w i ^ 2) :
    ∃ S : Finset I, (∀ i, i ∈ S ↔ θ ≤ w i) ∧
      ((V₂ - θ * V₁) * K ^ 3 - (C₂ + θ * C₁) * K ^ 2) / (M * (M - θ)) ≤ (S.card : ℝ) := by
  obtain ⟨S, hS, hCount⟩ := threshold_count_lower w hw hs hθ hθM hM
  refine ⟨S, hS, (div_le_div_of_nonneg_right ?_ (by positivity [hθ.trans hθM, sub_pos.mpr hθM])).trans hCount⟩
  calc
    _ = (V₂ * K ^ 3 - C₂ * K ^ 2) - θ * (V₁ * K ^ 3 + C₁ * K ^ 2) := by ring
    _ ≤ _ := sub_le_sub hSecond (mul_le_mul_of_nonneg_left hFirst hθ.le)

/-- The two operator trace bounds give a lower count in an eigenbasis
of the positive operator, with its operator-norm upper bound controlling
every eigenvalue. -/
theorem threshold_count_of_positive_eigenbasis {I H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (basis : HilbertBasis I ℂ H) (A : H →L[ℂ] H) (w : I → ℝ)
    (hEigen : ∀ i, A (basis i) = (w i : ℂ) • basis i)
    (hPos : ∀ v, 0 ≤ (⟪v, A v⟫_ℂ).re)
    {M θ K V₁ V₂ C₁ C₂ : ℝ} (hθ : 0 < θ) (hθM : θ < M) (hA : ‖A‖ ≤ M)
    (hSum : Summable (fun i => (⟪basis i, A (basis i)⟫_ℂ).re))
    (hFirst : (∑' i, (⟪basis i, A (basis i)⟫_ℂ).re) ≤ V₁ * K ^ 3 + C₁ * K ^ 2)
    (hSecond : V₂ * K ^ 3 - C₂ * K ^ 2 ≤ ∑' i, (⟪basis i, A (A (basis i))⟫_ℂ).re) :
    ∃ S : Finset I, (∀ i, i ∈ S ↔ θ ≤ w i) ∧
      ((V₂ - θ * V₁) * K ^ 3 - (C₂ + θ * C₁) * K ^ 2) / (M * (M - θ)) ≤ (S.card : ℝ) := by
  have hDiag (i : I) : ⟪basis i, basis i⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, basis.orthonormal.norm_eq_one i]
    norm_num
  have h₁ (i : I) : (⟪basis i, A (basis i)⟫_ℂ).re = w i := by
    rw [hEigen, inner_smul_right, hDiag, mul_one, Complex.ofReal_re]
  have h₂ (i : I) : (⟪basis i, A (A (basis i))⟫_ℂ).re = w i ^ 2 := by
    have h₀ : A (A (basis i)) = (w i : ℂ) ^ 2 • basis i := by
      calc
        _ = A ((w i : ℂ) • basis i) := congrArg A (hEigen i)
        _ = _ := by rw [map_smul, hEigen, smul_smul, pow_two]
    rw [h₀, inner_smul_right, hDiag, mul_one, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hw (i : I) : 0 ≤ w i := (h₁ i) ▸ hPos (basis i)
  have hM (i : I) : w i ≤ M := by
    have h := A.le_of_opNorm_le hA (basis i)
    rw [hEigen, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i),
      basis.orthonormal.norm_eq_one i, mul_one, mul_one] at h
    exact h
  simp_rw [h₁] at hSum hFirst
  simp_rw [h₂] at hSecond
  exact threshold_count_of_trace_estimates w hw hSum hθ hθM hM hFirst hSecond

open PressureFillingSemiclassical (positiveSymbol positiveSymbol_compact positiveSymbol_smooth
  positiveSymbol_support radialGate)
open PressureFillingWeylComposition (weylPosition_kernel_exists)
open PressureFillingWeylPhaseVolume (widerGate_plateau)
open QG.Boson.TensorTests (screenCoordinate contDiffAt_screenCoordinate)

/-- The first two comparison symbols use the scalar position symbol and its
square, each times the scalar-plus-TT projection. -/
def fillingTT_symbolPower (b α β δ ε : ℝ) (n : ℕ) (q : Space3 × Space3) :
    Matrix Component Component ℂ :=
  (((positiveSymbol b α β δ ε q).re ^ (n + 1) : ℝ) : ℂ) • scalarTTProjection q.2

private theorem positiveSymbol_smallMomentum {b α β δ ε : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β)
    (hε : 0 < ε) (q : Space3 × Space3) (hq : ‖q.2‖ < α) :
    positiveSymbol b α β δ ε q = 0 := by
  by_contra hn
  exact (not_lt_of_ge hq.le) (positiveSymbol_support hb hβ hε hn).2.1.1

theorem fillingTT_symbolPower_smooth {b α β δ ε : ℝ} (hb : 0 ≤ b) (hα : 0 < α)
    (hβ : 0 ≤ β) (hε : 0 < ε) (n : ℕ) (i j : Component) :
    ContDiff ℝ ∞ (fun q => fillingTT_symbolPower b α β δ ε n q i j) := by
  have ha : ContDiff ℝ ∞ (fun q => (((positiveSymbol b α β δ ε q).re ^ (n + 1) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((Complex.reCLM.contDiff.comp (positiveSymbol_smooth ..)).pow _)
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hk : q.2 = 0
  · have hu : {p : Space3 × Space3 | ‖p.2‖ < α} ∈ 𝓝 q :=
      (isOpen_lt continuous_snd.norm continuous_const).mem_nhds (by simpa [hk] using hα)
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hu] with p hp
    simp [fillingTT_symbolPower, positiveSymbol_smallMomentum hb hβ hε p hp]
  · have hP := (contDiffAt_screenCoordinate j i hk).comp q contDiff_snd.contDiffAt
    exact ha.contDiffAt.mul hP

theorem fillingTT_symbolPower_compact {b α β δ ε : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β)
    (hε : 0 < ε) (n : ℕ) (i j : Component) :
    HasCompactSupport (fun q => fillingTT_symbolPower b α β δ ε n q i j) :=
  (positiveSymbol_compact (α := α) (δ := δ) hb hβ hε).mono fun q hq => by
    contrapose! hq
    simp [fillingTT_symbolPower, notMem_support.mp hq]

/-- The two wider plateau gates preserve the comparison symbols exactly
under pointwise multiplication. No transition factor remains on the closed
support of the position symbol. -/
theorem fillingTT_symbolPower_widerGate_eq {b α β δ ε αGate βGate d : ℝ}
    (hb : 0 ≤ b) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hε : 0 < ε) (hd : 0 < d)
    (hl : d < α ^ 2 - αGate ^ 2) (hu : d < βGate ^ 2 - β ^ 2)
    (n : ℕ) (q : Space3 × Space3) :
    (radialGate αGate βGate d ‖q.2‖ : ℂ) ^ (2 * (n + 1)) • fillingTT_symbolPower b α β δ ε n q =
      fillingTT_symbolPower b α β δ ε n q := by
  obtain ⟨U, _, hSupport, hGate⟩ := widerGate_plateau (δ := δ) hb hα hβ hε hd hl hu
  by_cases hq : positiveSymbol b α β δ ε q = 0
  · simp [fillingTT_symbolPower, hq]
  · rw [hGate q (hSupport (subset_closure hq))]
    simp

/-- The literal scalar-plus-TT comparison operators exist with the exact leading Weyl
masses for the first two trace comparisons, given by `n = 0` and `n = 1`. -/
theorem fillingTT_model_hilbertSchmidt_sq {b α β δ ε : ℝ} (hb : 0 ≤ b)
    (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε) {K : ℝ} (hK : 0 < K) (n : ℕ)
    {I : Type*} [Countable I] (basis : HilbertBasis I ℂ Spatial) :
    ∃ T : Component → Component → Spatial →L[ℂ] Spatial,
      (∀ i j, HasPositionWeylKernel (fun q => fillingTT_symbolPower b α β δ ε n q i j) K (T i j)) ∧
      (∑ i, ∑ j, ∑' k, ‖T i j (basis k)‖ ^ 2) =
        3 * (K / (2 * Real.pi)) ^ 3 * ∫ q, (positiveSymbol b α β δ ε q).re ^ (2 * (n + 1)) ∂μ₂ := by
  have ha := fillingTT_symbolPower_smooth (δ := δ) hb hα hβ hε n
  have hc := fillingTT_symbolPower_compact (α := α) (δ := δ) hb hβ hε n
  have hExists (i j : Component) := weylPosition_kernel_exists (ha i j) (hc i j) hK
  choose T hT using hExists
  refine ⟨T, hT, ?_⟩
  let w := fun q : Space3 × Space3 => (positiveSymbol b α β δ ε q).re ^ (n + 1)
  have hz (x : Space3) : w (x,0) = 0 := by
    simp [w, positiveSymbol_smallMomentum hb hβ hε (x,0) (by simpa using hα)]
  have h := scalarTT_weyl_hilbertSchmidt_sq w hz T hK ha hc hT basis
  simpa only [w, ← pow_mul, mul_comm (n + 1) 2] using h

end QG.Scalar.Binding.PressureFillingWeylTrace
