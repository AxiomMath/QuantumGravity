import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingTensorRead

/-! The literal Weyl-gated position read and its Hilbert–Schmidt phase-volume bound. -/

noncomputable section

open Filter Set QG.ScalarModel QG.Recognition QG.Scalar.Geometry
open MeasureTheory hiding average
open scoped Classical ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace QG.Scalar.Binding.PressureFillingPositionReadTrace

open PressureFillingLocalRank (componentHilbert componentRead sharpAngularRead
  screenedAngularRead_trace dilated_annulus_volume)
open PressureFillingSemiclassical (Spatial radialGate radialGate_support realMultiplier realMultiplier_ae)
open PressureFillingTensorRead (positionHilbert smoothPositionRead)
open PressureFillingWeylHilbert (ComponentSpace FillingOperators componentOperator componentBasis
  spatial_countable_basis_exists)
open PressureFillingWeylSharpNorm (fillingTT_component_gate_norm_le)
open PressureFillingWeylTraceRemainder (fillingTT_gate)
open PressureFourierThreshold (bandInclusion inverseAngular inverseAngular_norm)
open private bandProjection_fixed from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingLocalRank
open private multiply multiply_ae from QG.Scalar.BlackHoles.Binding.Pressure.PressureFourierThreshold
open private Fourier_component_gate_read from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylSharpNorm
open private average from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylProduct
open private angularScaleLp angularScaleLp_norm angularScaleLp_ae angularRep angularRep_qmp
  angularUnit angularUnit_pos angularFactor angularFactor_sq from QG.Scalar.Geometry.Dirichlet.Plancherel

private def angularSchwartz (f : 𝓢(Space3, ℂ)) : 𝓢(Space3, ℂ) :=
  angularFactor • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (Units.mk0 angularUnit⁻¹ (inv_ne_zero angularUnit_pos.ne') •
      ContinuousLinearEquiv.refl ℝ Space3) f

private theorem angularScaleLp_toLp (f : 𝓢(Space3, ℂ)) :
    angularScaleLp (f.toLp 2 volume) = (angularSchwartz f).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [angularScaleLp_ae (f.toLp 2 volume),
    (angularSchwartz f).coeFn_toLp 2 volume,
    angularRep_qmp.ae (f.coeFn_toLp 2 volume)] with x hScale hOut hIn
  rw [hScale, hOut]
  change angularFactor • (f.toLp 2 volume) (angularUnit⁻¹ • x) =
    angularFactor • f (angularUnit⁻¹ • x)
  rw [hIn]

private theorem angularRep_fourier_cancel (f : Space3 → ℂ) (k : Space3) :
    angularRep (𝓕 (angularRep f)) k = 𝓕 f k := by
  let ψ (x : Space3) :=
    Complex.exp (↑(-2 * Real.pi * ⟪x, k⟫_ℝ) * Complex.I) • f x
  have h : 𝓕 (angularRep f) (angularUnit⁻¹ • k) =
      ∫ x, angularFactor • ψ (angularUnit⁻¹ • x) := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    apply ae_of_all
    intro x
    have hInner : ⟪x, angularUnit⁻¹ • k⟫_ℝ = ⟪angularUnit⁻¹ • x, k⟫_ℝ := by
      rw [real_inner_smul_right, real_inner_smul_left]
    change Complex.exp (↑(-2 * Real.pi * ⟪x, angularUnit⁻¹ • k⟫_ℝ) * Complex.I) •
        (angularFactor • f (angularUnit⁻¹ • x)) = angularFactor • ψ (angularUnit⁻¹ • x)
    rw [hInner]
    exact smul_comm _ _ _
  change angularFactor • 𝓕 (angularRep f) (angularUnit⁻¹ • k) = 𝓕 f k
  rw [h, integral_smul, Measure.integral_comp_inv_smul_of_nonneg volume ψ angularUnit_pos.le,
    finrank_euclideanSpace, Fintype.card_fin, smul_smul, smul_smul, ← pow_two,
    angularFactor_sq, one_smul, Real.fourier_eq']

private def angularForward (f : FourierLp) : FourierLp := angularScaleLp (𝓕 f)

private theorem angularForward_inverse (f : FourierLp) :
    angularForward (inverseAngular f) = f := by
  have hDense := SchwartzMap.denseRange_toLpCLM (E := Space3) (F := ℂ)
    (p := 2) (μ := volume) ENNReal.ofNat_ne_top
  have h := hDense.equalizer
    (angularScaleLp.continuous.comp ((Lp.fourierTransformₗᵢ Space3 ℂ).continuous.comp
      inverseAngular.continuous))
    continuous_id (show
      (fun g : 𝓢(Space3, ℂ) => angularForward (inverseAngular (g.toLp 2 volume))) =
        fun g : 𝓢(Space3, ℂ) => g.toLp 2 volume from by
      funext g
      change angularScaleLp (𝓕 (angularScaleLp (𝓕⁻ (g.toLp 2 volume)))) = _
      rw [SchwartzMap.toLp_fourierInv_eq, angularScaleLp_toLp,
        SchwartzMap.toLp_fourier_eq, angularScaleLp_toLp]
      congr 1
      ext k
      have hRep (s : 𝓢(Space3, ℂ)) : ⇑(angularSchwartz s) = angularRep (⇑s) := rfl
      rw [hRep, SchwartzMap.fourier_coe, hRep, angularRep_fourier_cancel,
        ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq])
  exact congrFun h f

private def inverseAngularIso : FourierLp ≃ₗᵢ[ℂ] FourierLp :=
  LinearIsometryEquiv.ofSurjective
    ⟨inverseAngular.toLinearMap, inverseAngular_norm⟩ (by
      intro f
      refine ⟨angularForward f, ?_⟩
      have hD : Function.Injective angularScaleLp :=
        (show FourierLp →ₗᵢ[ℝ] FourierLp from ⟨angularScaleLp.toLinearMap, angularScaleLp_norm⟩).injective
      have hF : Function.Injective angularForward :=
        hD.comp (Lp.fourierTransformₗᵢ Space3 ℂ).injective
      apply hF
      exact angularForward_inverse _)

private theorem inverseAngularIso_symm_ae (f : FourierLp) :
    ⇑(inverseAngularIso.symm f) =ᵐ[volume]
      fun p => angularFactor • (𝓕 f : FourierLp) (angularUnit⁻¹ • p) := by
  have h : inverseAngularIso.symm f = angularForward f := by
    have hF := angularForward_inverse (inverseAngularIso.symm f)
    change angularForward (inverseAngularIso (inverseAngularIso.symm f)) = _ at hF
    rw [inverseAngularIso.apply_symm_apply] at hF
    exact hF.symm
  rw [h]
  exact angularScaleLp_ae _

private def componentInverseAngular :
    ComponentSpace Component ≃ₗᵢ[ℂ] ComponentSpace Component :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ => inverseAngularIso

/-- Angular-frequency annulus of the scalar-plus-TT gate at scale `K`. -/
def gateAnnulus (α β K : ℝ) : Set Space3 :=
  {p | α * K < ‖p‖ ∧ ‖p‖ < β * K}

private theorem gateAnnulus_measurable (α β K : ℝ) : MeasurableSet (gateAnnulus α β K) :=
  (measurableSet_lt measurable_const continuous_norm.measurable).inter
    (measurableSet_lt continuous_norm.measurable measurable_const)

private theorem gateAnnulus_subset_ball (α β K : ℝ) :
    gateAnnulus α β K ⊆ Metric.ball (0 : Space3) (β * K) := by
  intro p hp
  simpa only [Metric.mem_ball, dist_zero_right] using hp.2

private theorem angular_gate_support {b α β δ ε αGate βGate d K : ℝ}
    (hK : 0 < K) (hβGate : 0 ≤ βGate) (hd : 0 < d)
    (W : FillingOperators b α β δ ε αGate βGate d K)
    (v : ComponentSpace Component) (i : Component) :
    ∀ᵐ p ∂volume, p ∉ gateAnnulus αGate βGate K →
      (componentInverseAngular.symm (componentOperator W.gate v) i) p = 0 := by
  change ∀ᵐ p ∂volume, p ∉ gateAnnulus αGate βGate K →
    (inverseAngularIso.symm (componentOperator W.gate v i)) p = 0
  filter_upwards [inverseAngularIso_symm_ae (componentOperator W.gate v i),
    angularRep_qmp.ae (Fourier_component_gate_read W.gate_read v i)] with p hFourier hGate hp
  change (inverseAngularIso.symm (componentOperator W.gate v i)) p =
    angularFactor • (𝓕 (componentOperator W.gate v i) : Spatial) (angularUnit⁻¹ • p) at hFourier
  change (𝓕 (componentOperator W.gate v i) : Spatial) (angularUnit⁻¹ • p) =
    ∑ j, fillingTT_gate αGate βGate d (average K (angularUnit⁻¹ • p) 0) i j *
      (𝓕 (v j) : Spatial) (angularUnit⁻¹ • p) at hGate
  have hAvg : average K (angularUnit⁻¹ • p) 0 = K⁻¹ • p := by
    change (K / angularUnit)⁻¹ • (angularUnit⁻¹ • p + (1 / 2 : ℝ) • (0 : Space3)) =
      K⁻¹ • p
    rw [smul_zero, add_zero, smul_smul, inv_div, div_mul_eq_mul_div,
      mul_inv_cancel₀ angularUnit_pos.ne', one_div]
  have hNorm : ‖K⁻¹ • p‖ = ‖p‖ / K := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hK.le), div_eq_inv_mul]
  have hRadial : radialGate αGate βGate d ‖K⁻¹ • p‖ = 0 := by
    by_contra hn
    obtain ⟨hl, hu⟩ := radialGate_support hβGate hd (norm_nonneg _) hn
    rw [hNorm, lt_div_iff₀ hK] at hl
    rw [hNorm, div_lt_iff₀ hK] at hu
    exact hp ⟨hl, hu⟩
  rw [hFourier, hGate, hAvg]
  simp [fillingTT_gate, hRadial]

private theorem sharpAngularRead_real_apply {m : Space3 → ℝ}
    (hm : Measurable m) (hb : ∀ x, |m x| ≤ 1)
    {s : Set Space3} (hs : MeasurableSet s) (u : FourierLp)
    (hu : ∀ᵐ p ∂volume, p ∉ s → u p = 0) :
    sharpAngularRead hs (Complex.continuous_ofReal.measurable.comp hm)
      (fun x => by simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hb x) u =
        realMultiplier hm hb (inverseAngular u) := by
  let hmC := Complex.continuous_ofReal.measurable.comp hm
  have hbC (x : Space3) : ‖(m x : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hb x
  change multiply hmC hbC (inverseAngular
    (bandInclusion s hs ((bandInclusion s hs).toContinuousLinearMap.adjoint u))) = _
  rw [bandProjection_fixed hs u hu]
  apply Lp.ext
  exact (multiply_ae hmC hbC (inverseAngular u)).trans
    (realMultiplier_ae hm hb (inverseAngular u)).symm

/-- For the actual position chart, the squared Hilbert–Schmidt norm is bounded
by the angular annulus volume times the volume of the position taper envelope.
The estimate holds for every position Hilbert basis and for every realized
gate with the prescribed radial parameters. -/
theorem smoothPositionRead_gate_trace {ι : Type} (e : HilbertBasis ι ℂ positionHilbert.E)
    {b α β δ ε αGate βGate d K : ℝ} (hK : 0 < K)
    (hαGate : 0 < αGate) (hβGate : 0 ≤ βGate) (hd : 0 < d)
    (W : FillingOperators b α β δ ε αGate βGate d K)
    {t : Set Space3} (ht : MeasurableSet t) (hν : volume t < ∞)
    {m : Space3 → ℝ} (hm : Measurable m) (hb : ∀ x, |m x| ≤ 1)
    (hMask : ∀ᵐ x ∂volume, x ∉ t → m x = 0) :
    let A := (smoothPositionRead hm hb).comp (componentOperator W.gate)
    ‖A‖ ≤ 1 ∧ Summable (fun i => ‖A (e i)‖ ^ 2) ∧
      (∑' i, ‖A (e i)‖ ^ 2) ≤ (Fintype.card Component : ℝ) *
        ((((2 * Real.pi) ^ 3)⁻¹ * (volume (gateAnnulus αGate βGate K)).toReal) * (volume t).toReal) := by
  let U := componentInverseAngular
  let G := componentOperator W.gate
  let A := (smoothPositionRead hm hb).comp G
  let P : Op positionHilbert :=
    U.symm.toLinearIsometry.toContinuousLinearMap.comp
      (G.comp U.toLinearIsometry.toContinuousLinearMap)
  have hG : ‖G‖ ≤ 1 := fillingTT_component_gate_norm_le hαGate hβGate hd W.gate_read
  have hP : ‖P‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖U.symm (G (U v))‖ ≤ 1 * ‖v‖
    rw [U.symm.norm_map, ← U.norm_map v]
    exact G.le_of_opNorm_le hG _
  let s := gateAnnulus αGate βGate K
  have hs : MeasurableSet s := gateAnnulus_measurable _ _ _
  have hμ : volume s < ∞ :=
    (measure_mono (gateAnnulus_subset_ball αGate βGate K)).trans_lt measure_ball_lt_top
  have hmC := Complex.continuous_ofReal.measurable.comp hm
  have hbC (x : Space3) : ‖(m x : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hb x
  have hMaskC : ∀ᵐ x ∂volume, x ∉ t → (m x : ℂ) = 0 :=
    hMask.mono fun x hx hxt => by rw [hx hxt, Complex.ofReal_zero]
  let B := (componentRead (J := Component) (sharpAngularRead hs hmC hbC)).comp P
  have hBA (v : ComponentSpace Component) : B v = A (U v) := by
    apply PiLp.ext
    intro i
    change sharpAngularRead hs hmC hbC (P v i) = realMultiplier hm hb (G (U v) i)
    rw [sharpAngularRead_real_apply hm hb hs (P v i)
      (angular_gate_support hK hβGate hd W (U v) i)]
    change realMultiplier hm hb ((U (U.symm (G (U v)))) i) = _
    rw [U.apply_symm_apply]
  obtain ⟨κ, _, ⟨f⟩⟩ := spatial_countable_basis_exists
  obtain ⟨hNorm, hSum, hTrace⟩ := screenedAngularRead_trace f hs ht hμ hν hmC hbC hMaskC P hP
  let fC : HilbertBasis (Component × κ) ℂ positionHilbert.E := componentBasis f
  let fPos : HilbertBasis (Component × κ) ℂ positionHilbert.E :=
    HilbertBasis.ofRepr (U.symm.trans fC.repr)
  have hfPos (i : Component × κ) : fPos i = U (fC i) := rfl
  have hBasis (i : Component × κ) : ‖A (fPos i)‖ ^ 2 = ‖B (fC i)‖ ^ 2 := by
    rw [hfPos, hBA]
  have hSumPos : Summable (fun i => ‖A (fPos i)‖ ^ 2) :=
    hSum.congr fun i => (hBasis i).symm
  have hE := PressureFillingGramTrace.hilbertSchmidt_basis fPos e A hSumPos
  refine ⟨?_, hE.summable, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    have hh := B.le_of_opNorm_le hNorm (U.symm v)
    rw [hBA, U.apply_symm_apply, U.symm.norm_map] at hh
    exact hh
  · rw [hE.tsum_eq, tsum_congr hBasis]
    exact hTrace

/-- The same Hilbert–Schmidt trace bound with an explicit coefficient of
`K ^ 3`, obtained by enclosing the angular annulus in its outer ball. -/
theorem smoothPositionRead_gate_trace_cubic {ι : Type} (e : HilbertBasis ι ℂ positionHilbert.E)
    {b α β δ ε αGate βGate d K : ℝ} (hK : 0 < K)
    (hαGate : 0 < αGate) (hβGate : 0 ≤ βGate) (hd : 0 < d)
    (W : FillingOperators b α β δ ε αGate βGate d K)
    {t : Set Space3} (ht : MeasurableSet t) (hν : volume t < ∞)
    {m : Space3 → ℝ} (hm : Measurable m) (hb : ∀ x, |m x| ≤ 1)
    (hMask : ∀ᵐ x ∂volume, x ∉ t → m x = 0) :
    let A := (smoothPositionRead hm hb).comp (componentOperator W.gate)
    ‖A‖ ≤ 1 ∧ Summable (fun i => ‖A (e i)‖ ^ 2) ∧
      (∑' i, ‖A (e i)‖ ^ 2) ≤ (Fintype.card Component : ℝ) *
        ((((2 * Real.pi) ^ 3)⁻¹ * (4 * Real.pi * βGate ^ 3 / 3)) * (volume t).toReal) * K ^ 3 := by
  obtain ⟨hNorm, hSum, hTrace⟩ :=
    smoothPositionRead_gate_trace e hK hαGate hβGate hd W ht hν hm hb hMask
  refine ⟨hNorm, hSum, hTrace.trans ?_⟩
  calc
    _ ≤ (Fintype.card Component : ℝ) *
        ((((2 * Real.pi) ^ 3)⁻¹ * ((4 * Real.pi * βGate ^ 3 / 3) * K ^ 3)) * (volume t).toReal) := by
      gcongr
      exact dilated_annulus_volume hβGate hK.le (gateAnnulus_subset_ball αGate βGate K)
    _ = _ := by ring

end QG.Scalar.Binding.PressureFillingPositionReadTrace
