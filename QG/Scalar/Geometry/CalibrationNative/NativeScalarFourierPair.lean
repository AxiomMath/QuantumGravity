import QG.Scalar.Geometry.Radial.Mesh.RadialReferenceInfrared
import QG.Scalar.Geometry.MassVariation.MassRayFreeRates

/-! Real Plancherel in the physical angular-frequency normalization. -/

noncomputable section
open Filter MeasureTheory
open scoped FourierTransform InnerProductSpace ComplexConjugate

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Canonical.BH.RegularFlow

open private angularRep angularUnit angularFactor angularRep_qmp angularScaleLp angularScaleLp_ae angularScaleLp_norm
  realInverseAngular realInverseAngular_ae realInverseAngular_toLp_ae
  from QG.Scalar.Geometry.Dirichlet.Plancherel
open private spatialWeight_measurable positionWeight_bound velocityWeight_bound
  from QG.Scalar.Geometry.Dirichlet.Plancherel
open private real_inverse_symmetry momentumSpectrum gradientSpectrum spectrum_memLp
  from QG.Scalar.Geometry.Radial.Mesh.RadialReferenceInfrared

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private theorem realInverseAngular_symmetric_norm {f : Space3 → ℂ}
    (h₁ : Integrable f) (h₂ : MemLp f 2 volume) (hf : ∀ k, conj (f (-k)) = f k) :
    ‖realInverseAngular (h₂.toLp f)‖ = ‖h₂.toLp f‖ := by
  let u := h₂.toLp f
  let G : FourierLp := 𝓕⁻ u
  have hreal (x : Space3) : (𝓕⁻ f x).im = 0 := by
    have he := congrArg Complex.im (real_inverse_symmetry hf x)
    rw [Complex.conj_im] at he
    linarith
  have hNorm : ∀ᵐ x : Space3 ∂volume,
      ‖realInverseAngular u x‖ = ‖angularScaleLp G x‖ := by
    filter_upwards [realInverseAngular_ae u, angularScaleLp_ae G,
      angularRep_qmp.ae (QG.Geometry.fourierInv_ae_eq_Lp h₁ h₂)] with x hr hc hG
    rw [hr, hc]
    have hz : (angularRep (⇑G) x).im = 0 := by
      rw [angularRep, Complex.smul_im]
      change angularFactor • ((𝓕⁻ u : FourierLp) (angularUnit⁻¹ • x)).im = 0
      rw [← hG, hreal, smul_zero]
    have he : (((angularRep (⇑G) x).re : ℝ) : ℂ) = angularRep (⇑G) x :=
      Complex.ext rfl (by simp [hz])
    rw [← Complex.norm_real, he]
  have he := le_antisymm (Lp.norm_le_norm_of_ae_le (hNorm.mono fun _ hx => hx.le))
    (Lp.norm_le_norm_of_ae_le (hNorm.mono fun _ hx => hx.ge))
  rw [he, angularScaleLp_norm]
  exact (Lp.fourierTransformₗᵢ Space3 ℂ).symm.norm_map _

/-- Two real physical inverse transforms pair in real Lebesgue L² with
the real part of the Fourier Lebesgue L² pairing. -/
theorem inverseReal_symmetric_pair {f g : Space3 → ℂ}
    (hf₁ : Integrable f) (hg₁ : Integrable g) (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume)
    (hf : ∀ k, conj (f (-k)) = f k) (hg : ∀ k, conj (g (-k)) = g k) :
    (∫ x, inverseReal f x * inverseReal g x) = (∫ k, conj (f k) * g k).re := by
  let F := hf₂.toLp f
  let G := hg₂.toLp g
  let T := realInverseAngular
  have hF : ‖T F‖ = ‖F‖ := realInverseAngular_symmetric_norm hf₁ hf₂ hf
  have hG : ‖T G‖ = ‖G‖ := realInverseAngular_symmetric_norm hg₁ hg₂ hg
  have hsum (k : Space3) : conj ((f + g) (-k)) = (f + g) k := by
    simp only [Pi.add_apply, map_add, hf, hg]
  have hFG : ‖T (F + G)‖ = ‖F + G‖ := by
    have he : (hf₂.add hg₂).toLp (f + g) = F + G := MemLp.toLp_add hf₂ hg₂
    rw [← he]
    exact realInverseAngular_symmetric_norm (hf₁.add hg₁) (hf₂.add hg₂) hsum
  have hInner : ⟪T F,T G⟫_ℝ = (⟪F,G⟫_ℂ).re := by
    have h := norm_add_sq_real (T F) (T G)
    rw [← map_add, hFG, hF, hG, norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex] at h
    linarith
  have hPhys : ⟪T F,T G⟫_ℝ = ∫ x, inverseReal f x * inverseReal g x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [realInverseAngular_toLp_ae hf₁ hf₂, realInverseAngular_toLp_ae hg₁ hg₂] with x hx hy
    simp [F, G, T, hx, hy, mul_comm]
  have hFreq : ⟪F,G⟫_ℂ = ∫ k, conj (f k) * g k := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with k hk hl
    simp [F, G, hk, hl, mul_comm]
  rw [← hPhys, hInner, hFreq]

private theorem scalar_momentum_spectrum {y : Amp} (hy : SmoothEnergy y) :
    velocity y sc = inverseReal (momentumSpectrum y) ∧
      Integrable (momentumSpectrum y) ∧ MemLp (momentumSpectrum y) 2 volume ∧
      ∀ k, conj (momentumSpectrum y (-k)) = momentumSpectrum y k := by
  obtain ⟨hw, he⟩ := velocityDerivative_spectrum (m := 2) (a := []) (by decide) hy sc
  change velocity y sc = inverseReal (momentumSpectrum y) at he
  change MemLp (energyFourierWeight 2 velocityFourierWeight) 2 volume at hw
  refine ⟨he, spectrum_integrable (hy 2) hw (-1) sc,
    spectrum_memLp (hy 2) measurable_const (velocityWeight_bound (a := []) (by decide)) (-1),
    fun k => ?_⟩
  simp only [momentumSpectrum, velocityFourierWeight, realMate, neg_neg, neg_one_smul,
    map_mul, map_div₀, map_neg, map_add, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj]
  ring

private theorem scalar_gradient_spectrum {y : Amp} (hy : SmoothEnergy y) (i : Axis) :
    partialD (position y sc) i = inverseReal (gradientSpectrum y i) ∧
      Integrable (gradientSpectrum y i) ∧ MemLp (gradientSpectrum y i) 2 volume ∧
      ∀ k, conj (gradientSpectrum y i (-k)) = gradientSpectrum y i k := by
  obtain ⟨hw, he⟩ := positionDerivative_spectrum (m := 3) (a := [i]) (by simp) hy sc
  change partialD (position y sc) i = inverseReal (gradientSpectrum y i) at he
  have hm : Measurable positionFourierWeight := by unfold positionFourierWeight; fun_prop
  refine ⟨he, spectrum_integrable (hy 3) hw 1 sc,
    spectrum_memLp (hy 2) (spatialWeight_measurable [i] hm)
      (positionWeight_bound (a := [i]) (by simp) (by simp)) 1, fun k => ?_⟩
  simp only [gradientSpectrum, spatialWeight, List.foldr_cons, List.foldr_nil, derivWeight,
    positionFourierWeight, realMate, one_smul, neg_neg, map_mul, map_add, map_inv₀,
    PiLp.neg_apply, Complex.ofReal_neg, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_conj, norm_neg, map_neg]
  ring

private theorem scalar_spectra_pair_at (y v : Amp) {k : Space3} (hk : k ≠ 0) :
    conj (momentumSpectrum y k) * momentumSpectrum v k +
        ∑ i, conj (gradientSpectrum y i k) * gradientSpectrum v i k =
      conj (y k sc) * v k sc + conj (conj (y (-k) sc) * v (-k) sc) := by
  let c : ℂ := (Real.sqrt 2 : ℝ)
  let r : ℂ := (‖k‖ : ℝ)
  let a := y k sc
  let b := realMate y k sc
  let p := v k sc
  let q := realMate v k sc
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hk).ne'
  have hc₂ : c ^ 2 = 2 := by
    dsimp [c]
    exact_mod_cast Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  have hM : conj (momentumSpectrum y k) * momentumSpectrum v k =
      (conj a - conj b) * (p - q) / 2 := by
    simp only [momentumSpectrum, velocityFourierWeight, neg_one_smul, map_mul, map_div₀,
      map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
    change (Complex.I / c) * conj (a + -b) * ((-Complex.I / c) * (p + -q)) = _
    simp only [map_add, map_neg]
    calc
      _ = -(Complex.I ^ 2) * ((conj a - conj b) * (p - q)) / c ^ 2 := by
        field_simp [hc]
        ring
      _ = _ := by rw [Complex.I_sq, neg_neg, one_mul, hc₂]
  have hG (i : Axis) : conj (gradientSpectrum y i k) * gradientSpectrum v i k =
      (k i : ℂ) ^ 2 * ((conj a + conj b) * (p + q) / (c * r) ^ 2) := by
    simp only [gradientSpectrum, spatialWeight, List.foldr_cons, List.foldr_nil, derivWeight,
      positionFourierWeight, one_smul, Complex.ofReal_mul, map_mul, map_add, map_inv₀,
      Complex.conj_I, Complex.conj_ofReal]
    change ((k i : ℂ) * -Complex.I * (c * r)⁻¹ * (conj a + conj b)) *
      ((k i : ℂ) * Complex.I * (c * r)⁻¹ * (p + q)) = _
    calc
      _ = -(Complex.I ^ 2) * ((k i : ℂ) ^ 2 * ((conj a + conj b) * (p + q) / (c * r) ^ 2)) := by ring
      _ = _ := by rw [Complex.I_sq, neg_neg, one_mul]
  rw [hM]
  simp_rw [hG, ← Finset.sum_mul]
  rw [show (∑ i : Axis, (k i : ℂ) ^ 2) = r ^ 2 by
    dsimp [r]
    exact_mod_cast (EuclideanSpace.real_norm_sq_eq k).symm, mul_pow, hc₂]
  have he : r ^ 2 * ((conj a + conj b) * (p + q) / (2 * r ^ 2)) =
      (conj a + conj b) * (p + q) / 2 := by
    field_simp [hr]
  rw [he]
  rw [map_mul, Complex.conj_conj]
  change (conj a - conj b) * (p - q) / 2 + (conj a + conj b) * (p + q) / 2 =
    conj a * p + y (-k) sc * q
  have hb : conj b = y (-k) sc := Complex.conj_conj _
  rw [← hb]
  ring

/-- For a scalar tangent the real native Fourier pairing is the physical flat
velocity and gradient pairing on Lebesgue space. The base may contain tensor modes. -/
theorem scalar_flat_pair_eq {y v : Amp} (hy : SmoothEnergy y) (hv : SmoothEnergy v)
    (hScalar : ScalarOnly v) :
    (∫ x, velocity y sc x * velocity v sc x +
        ∑ i, partialD (position y sc) i x * partialD (position v sc) i x) =
      2 * (pairAmp y v).re := by
  let A (k : Space3) := conj (y k sc) * v k sc
  let M (k : Space3) := conj (momentumSpectrum y k) * momentumSpectrum v k
  let G (i : Axis) (k : Space3) := conj (gradientSpectrum y i k) * gradientSpectrum v i k
  obtain ⟨hyM, hyM₁, hyM₂, hyMr⟩ := scalar_momentum_spectrum hy
  obtain ⟨hvM, hvM₁, hvM₂, hvMr⟩ := scalar_momentum_spectrum hv
  choose hyG hyG₁ hyG₂ hyGr using scalar_gradient_spectrum hy
  choose hvG hvG₁ hvG₂ hvGr using scalar_gradient_spectrum hv
  have hM : (∫ x, velocity y sc x * velocity v sc x) = (∫ k, M k).re := by
    rw [hyM, hvM]
    exact inverseReal_symmetric_pair hyM₁ hvM₁ hyM₂ hvM₂ hyMr hvMr
  have hG (i : Axis) :
      (∫ x, partialD (position y sc) i x * partialD (position v sc) i x) = (∫ k, G i k).re := by
    rw [hyG i, hvG i]
    exact inverseReal_symmetric_pair (hyG₁ i) (hvG₁ i) (hyG₂ i) (hvG₂ i) (hyGr i) (hvGr i)
  have hPhysM (w : Amp) (hw : SmoothEnergy w) : MemLp (velocity w sc) 2 volume :=
    freeMassRate_memLp hw (.inr (.inr (.inl ())))
  have hPhysG (w : Amp) (hw : SmoothEnergy w) (i : Axis) :
      MemLp (partialD (position w sc) i) 2 volume :=
    freeMassRate_memLp hw (.inr (.inr (.inr (.inl i))))
  have hPhysGInt (i : Axis) :
      Integrable (fun x => partialD (position y sc) i x * partialD (position v sc) i x) :=
    (hPhysG _ hy i).integrable_mul (hPhysG _ hv i)
  have hMInt : Integrable M := hyM₂.star.integrable_mul hvM₂
  have hGInt (i : Axis) : Integrable (G i) := (hyG₂ i).star.integrable_mul (hvG₂ i)
  have hPair : pairAmp y v = ∫ k, A k := by
    unfold pairAmp
    apply integral_congr_ae
    filter_upwards [hScalar] with k hk
    apply Finset.sum_eq_single sc
    · intro i _ hi
      rcases i with ⟨i, j⟩ | ⟨⟩
      · rw [show v k (.inl (i, j)) = 0 from hk i j, mul_zero]
      · exact False.elim (hi rfl)
    · simp
  have hAmp (w : Amp) (hw : SmoothEnergy w) : MemLp (fun k => w k sc) 2 volume := by
    simpa only [xWeight, weightedAmp, pow_zero, one_smul] using (hw 0).1 sc
  have hAInt : Integrable A := (hAmp _ hy).star.integrable_mul (hAmp _ hv)
  have hAcInt : Integrable (fun k => conj (A k)) := by
    exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hAInt
  have hArInt : Integrable (fun k => conj (A (-k))) :=
    (Measure.measurePreserving_neg (volume : Measure Space3)).integrable_comp_of_integrable hAcInt
  have hFourier :
      (∫ k, M k + ∑ i, G i k) = ∫ k, A k + conj (A (-k)) := by
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    exact scalar_spectra_pair_at y v hk
  have hPhysMInt : Integrable (fun x => velocity y sc x * velocity v sc x) :=
    (hPhysM _ hy).integrable_mul (hPhysM _ hv)
  rw [integral_add hPhysMInt
    (integrable_finsetSum _ fun i _ => hPhysGInt i),
    integral_finsetSum _ (fun i _ => hPhysGInt i), hM, hPair]
  simp_rw [hG, ← Complex.re_sum, ← Complex.add_re]
  rw [← integral_finsetSum _ (fun i _ => hGInt i),
    ← integral_add hMInt (integrable_finsetSum _ fun i _ => hGInt i), hFourier,
    integral_add hAInt hArInt, integral_conj, integral_neg_eq_self A volume,
    Complex.add_re, Complex.conj_re]
  ring

end QG.Scalar.Geometry.Dirichlet
