import QG.Scalar.Fields.Returns.Laws.MixedScalarFourier
import QG.Geometry.Constraints.SignMultiplier

/-! Recover the scalar Fourier slot from the two scalar Hamiltonian rates. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate FourierTransform InnerProductSpace Topology

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Geometry QG.Boson QG.Boson.Labels
open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

private def scalarPhase (P : Phase) : Phase :=
  fun i => if i = sc then P sc else 0

private def scalarRep (P : Phase) (k : Space3) (i : Component) : ℂ :=
  if i = sc then (ScalarModel.bracket k ^ 3)⁻¹ • P sc k else 0

private theorem xWeight_scalarRep (P : Phase) (k : Space3) (i : Component) :
    xWeight 3 (scalarRep P) k i = if i = sc then P sc k else 0 := by
  have hp : 0 < ScalarModel.bracket k := by unfold ScalarModel.bracket; positivity
  by_cases hi : i = sc
  · simp only [xWeight, weightedAmp, Pi.smul_apply, scalarRep, ite_eq_left hi, smul_smul]
    rw [mul_inv_cancel₀ (pow_ne_zero _ hp.ne'), one_smul]
  · simp [xWeight, weightedAmp, scalarRep, hi]

private theorem scalarRep_X (P : Phase) : X 3 (scalarRep P) := by
  refine ⟨fun i => ?_, ?_⟩
  · simp_rw [xWeight_scalarRep]
    split
    · exact Lp.memLp (P sc)
    · exact MemLp.zero
  · filter_upwards with k
    simp [Screen, xWeight_scalarRep, tt, sc]

private theorem coordinates_scalarRep (P : Phase) : coordinates 3 (scalarRep P) = scalarPhase P := by
  funext i
  apply Lp.ext
  rw [coordinates, dite_eq_left ((scalarRep_X P).1 i)]
  filter_upwards [((scalarRep_X P).1 i).coeFn_toLp,
    (Lp.coeFn_zero ℂ 2 volume : ⇑(0 : FourierLp) =ᵐ[volume] 0)] with k hk h0
  rw [hk, xWeight_scalarRep]
  by_cases hi : i = sc
  · simp [scalarPhase, hi]
  · rw [ite_eq_right hi, scalarPhase, ite_eq_right hi]
    exact h0.symm

private theorem scalar_velocity_congr {P Q : Phase} (h : P sc = Q sc) (x : Space3) :
    velocityEvaluation 2 sc x P = velocityEvaluation 2 sc x Q := by
  have he : fourierSlot (-1) sc P = fourierSlot (-1) sc Q := by
    simp only [fourierSlot, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, h]
  let L : FourierLp →L[ℝ] ℝ := ((2 * Real.pi) ^ (-3 / 2 : ℝ)) • Complex.reCLM ∘L
    ((ContinuousLinearMap.mul ℝ ℂ).lpPairing volume 2 2
      (fourierKernel (energyFourierWeight 2 velocityFourierWeight) x))
  change L (fourierSlot (-1) sc P) = L (fourierSlot (-1) sc Q)
  rw [he]

private theorem scalar_mulPhase_congr {w : Space3 → ℂ} {r : ℝ}
    (hw : Measurable w) (hb : ∀ k, ‖w k‖ ≤ r) {P Q : Phase} (h : P sc = Q sc) :
    mulPhase hw hb P sc = mulPhase hw hb Q sc := by
  apply Lp.ext
  filter_upwards [mulPhase_ae hw hb P sc, mulPhase_ae hw hb Q sc] with k hP hQ
  rw [hP, hQ, h]

private theorem scalarRep_velocity (P : Phase) (x : Space3) :
    velocity (scalarRep P) sc x = velocityEvaluation 2 sc x (scaleDrop 1 P) := by
  have hX := scalarRep_X P
  rw [← velocityEvaluation_eq le_rfl (lower_X (by decide : 2 ≤ 3) hX).1,
    coordinates_lower hX, coordinates_scalarRep]
  apply scalar_velocity_congr
  apply scalar_mulPhase_congr
  simp [scalarPhase]

private theorem scalarRep_momentum (P : Phase) (x : Space3) :
    velocity (vectorField (scalarRep P)) sc x = velocityEvaluation 2 sc x (scaleHamiltonian P) := by
  have hX := (vectorField_bound_of_spatial 2
    (fun i => (spatialAxis_bound 2 i (scalarRep_X P)).1)).1
  rw [← velocityEvaluation_eq le_rfl hX, coordinates_vectorField (scalarRep_X P), coordinates_scalarRep]
  apply scalar_velocity_congr
  apply scalar_mulPhase_congr
  simp [scalarPhase]

private def angularIntegral (f : Space3 → ℂ) (x : Space3) : ℂ :=
  ∫ k, cis ⟪k, x⟫_ℝ * f k

private theorem angularIntegral_fourierInv (f : Space3 → ℂ) (x : Space3) :
    angularIntegral f x = 𝓕⁻ f ((2 * Real.pi)⁻¹ • x) := by
  unfold angularIntegral
  rw [Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with k
  change cis ⟪k, x⟫_ℝ * f k =
    Complex.exp (↑((2 * Real.pi) * ⟪k, (2 * Real.pi)⁻¹ • x⟫_ℝ) * Complex.I) • f k
  rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  simp [cis, smul_eq_mul, mul_comm Complex.I]

private theorem angularIntegral_real {f : Space3 → ℂ}
    (hf : ∀ k, conj (f (-k)) = f k) (x : Space3) : (angularIntegral f x).im = 0 := by
  have h : conj (angularIntegral f x) = angularIntegral f x := by
    unfold angularIntegral
    rw [← integral_conj]
    calc
      _ = ∫ k, conj (cis ⟪-k, x⟫_ℝ * f (-k)) := (integral_neg_eq_self _ volume).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with k
        rw [map_mul, hf]
        congr 1
        simp only [cis, inner_neg_left, ← Complex.exp_conj, map_mul, Complex.conj_I,
          Complex.ofReal_neg, map_neg, Complex.conj_ofReal, neg_mul_neg]
  have h := congrArg Complex.im h
  rw [Complex.conj_im] at h
  linarith

private theorem inverseReal_inj {f g : Space3 → ℂ} (hf₁ : Integrable f) (hg₁ : Integrable g)
    (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume)
    (hf : ∀ k, conj (f (-k)) = f k) (hg : ∀ k, conj (g (-k)) = g k)
    (he : inverseReal f = inverseReal g) : f =ᵐ[volume] g := by
  have hm : 𝓕⁻ f = 𝓕⁻ g := by
    funext x
    let y : Space3 := (2 * Real.pi) • x
    have hscale : (2 * Real.pi)⁻¹ • y = x := by
      rw [show y = (2 * Real.pi) • x by rfl, inv_smul_smul₀ (by positivity)]
    rw [← hscale, ← angularIntegral_fourierInv, ← angularIntegral_fourierInv]
    apply Complex.ext
    · have hn : 0 < (2 * Real.pi) ^ (-3 / 2 : ℝ) := by positivity
      exact mul_left_cancel₀ hn.ne' (congrFun he y)
    · rw [angularIntegral_real hf, angularIntegral_real hg]
  have hL : (𝓕⁻ (hf₂.toLp f) : FourierLp) = 𝓕⁻ (hg₂.toLp g) := by
    apply Lp.ext
    exact (fourierInv_ae_eq_Lp hf₁ hf₂).symm.trans ((EventuallyEq.of_eq hm).trans
      (fourierInv_ae_eq_Lp hg₁ hg₂))
  have heq : hf₂.toLp f = hg₂.toLp g := (Lp.fourierTransformₗᵢ Space3 ℂ).symm.injective hL
  exact hf₂.coeFn_toLp.symm.trans (heq ▸ hg₂.coeFn_toLp)

private def velocitySpectrum (y : Amp) (k : Space3) : ℂ :=
  (-Complex.I / Real.sqrt 2) * (y k sc - realMate y k sc)

private theorem velocitySpectrum_real (y : Amp) (k : Space3) :
    conj (velocitySpectrum y (-k)) = velocitySpectrum y k := by
  simp only [velocitySpectrum, realMate, neg_neg, map_mul, map_div₀, map_sub, map_neg,
    Complex.conj_ofReal, Complex.conj_I, Complex.conj_conj, neg_neg]
  ring

private theorem velocitySpectrum_inv (y : Amp) : inverseReal (velocitySpectrum y) = velocity y sc := by
  unfold velocity
  congr 1
  funext k
  unfold velocitySpectrum
  ring

private theorem velocitySpectrum_integrable {y : Amp} (hy : X 2 y) :
    Integrable (velocitySpectrum y) := by
  have hw : MemLp (energyFourierWeight 2 velocityFourierWeight) 2 volume := by
    have h := (velocityDerivative_spectrum (m := 2) (a := []) (y := 0)
      (by decide) x_zero sc).1
    simpa only [spatialWeight, List.foldr_nil] using h
  change Integrable (fun k => (-Complex.I / (Real.sqrt 2 : ℂ)) * (y k sc - realMate y k sc))
  simpa only [velocityFourierWeight, neg_one_smul, sub_eq_add_neg] using
    spectrum_integrable hy hw (-1) sc

private theorem velocitySpectrum_memLp {y : Amp} (hy : X 2 y) : MemLp (velocitySpectrum y) 2 volume := by
  have hy₀ := (lower_X (by decide : 0 ≤ 2) hy).1
  have h : MemLp (fun k => y k sc) 2 volume := by
    simpa only [xWeight, weightedAmp, pow_zero, one_smul] using hy₀.1 sc
  have hneg := h.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure Space3))
  have hr : MemLp (fun k => realMate y k sc) 2 volume := hneg.star
  exact (h.sub hr).const_mul (-Complex.I / (Real.sqrt 2 : ℂ))

private theorem phaseVelocity_fourier (P : Phase) :
    ⇑(scaleDrop 1 P sc) =ᵐ[volume] fun k => ScalarModel.bracket k ^ 2 • scalarRep P k sc := by
  have he : scaleDrop 1 P sc = coordinates 2 (scalarRep P) sc := by
    rw [coordinates_lower (scalarRep_X P), coordinates_scalarRep]
    apply scalar_mulPhase_congr
    simp [scalarPhase]
  rw [he, coordinates, dite_eq_left ((lower_X (by decide : 2 ≤ 3) (scalarRep_X P)).1.1 sc)]
  exact ((lower_X (by decide : 2 ≤ 3) (scalarRep_X P)).1.1 sc).coeFn_toLp

private theorem transform_real (f : Test) (k : Space3) : conj (transform f (-k)) = transform f k :=
  congrFun (congrFun (fourierSlice_mate ((0, f) : Slice)) k) sc

private theorem transform_integrable (f : Test) : Integrable (transform f) := by
  rw [← funext (transformSchwartz_apply f)]
  exact (transformSchwartz f).integrable

private theorem transform_memLp (f : Test) : MemLp (transform f) 2 volume := by
  rw [← funext (transformSchwartz_apply f)]
  exact (transformSchwartz f).memLp 2 volume

/-- Fourier recovery of the scalar gradient from zero configuration rate and
the prescribed Schwartz momentum force. -/
private theorem recover_scalar_coordinates (P : Phase) (F : Test)
    (h₁ : ∀ x, velocityEvaluation 2 sc x (scaleDrop 1 P) = 0)
    (h₂ : ∀ x, velocityEvaluation 2 sc x (scaleHamiltonian P) = F x) :
    ⇑(scaleDrop 1 P sc) =ᵐ[volume]
      fun k => -(ScalarModel.bracket k ^ 2 : ℂ) * transform F k / ((Real.sqrt 2 : ℂ) * (‖k‖ : ℂ)) := by
  let y := scalarRep P
  let Y := vectorField y
  have hy := (lower_X (by decide : 2 ≤ 3) (scalarRep_X P)).1
  have hY := (vectorField_bound_of_spatial 2
    (fun i => (spatialAxis_bound 2 i (scalarRep_X P)).1)).1
  have eq₀ : inverseReal (velocitySpectrum y) = inverseReal (0 : Space3 → ℂ) := by
    funext x
    rw [velocitySpectrum_inv, scalarRep_velocity, h₁]
    simp [inverseReal]
  have eqF : inverseReal (velocitySpectrum Y) = inverseReal (transform F) := by
    funext x
    rw [velocitySpectrum_inv, scalarRep_momentum, h₂, mixedScalar_inverseReal_transform]
  have h₀ := inverseReal_inj (velocitySpectrum_integrable hy) (integrable_zero _ _ _)
    (velocitySpectrum_memLp hy) MemLp.zero (velocitySpectrum_real y) (by simp) eq₀
  have hF := inverseReal_inj (velocitySpectrum_integrable hY) (transform_integrable F)
    (velocitySpectrum_memLp hY) (transform_memLp F) (velocitySpectrum_real Y) (transform_real F) eqF
  have ha (k : Space3) :
      velocitySpectrum Y k = -(‖k‖ : ℂ) * (y k sc + realMate y k sc) / Real.sqrt 2 := by
    simp only [velocitySpectrum, Y, vectorField, realMate, norm_neg, map_mul, map_neg,
      Complex.conj_I, neg_neg, Complex.conj_ofReal, div_eq_mul_inv]
    linear_combination (‖k‖ : ℂ) * (y k sc + conj (y (-k) sc)) *
      (Real.sqrt 2 : ℂ)⁻¹ * Complex.I_sq
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hs₂ : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  have hn : ∀ᵐ k : Space3 ∂volume, k ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [phaseVelocity_fourier P, h₀, hF, hn] with k hk hz hF hkn
  have hmat : realMate y k sc = y k sc := by
    have hh : -Complex.I / (Real.sqrt 2 : ℂ) ≠ 0 := div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hs
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hh)).symm
  have hnorm : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hkn)
  rw [ha, hmat] at hF
  rw [hk, Complex.real_smul]
  have hh : y k sc = -transform F k / ((Real.sqrt 2 : ℂ) * (‖k‖ : ℂ)) := by
    field_simp [hs, hnorm] at hF ⊢
    linear_combination -(Real.sqrt 2 : ℂ) / 2 * hF - (transform F k / 2) * hs₂
  change (ScalarModel.bracket k ^ 2 : ℝ) * y k sc = _
  rw [hh]
  push_cast
  ring

/-- The scalar slot of the actual order-two mixed vacuum gradient is the
angular Fourier transform of its momentum force with the Hamiltonian
multiplier inverted away from zero. -/
theorem stationaryMixedScalarGradient_fourier {c : Constants} {B : StationaryEnergy c}
    (G : PhaseGradient B) (q p : TT) (f g : Test) :
    let z : Label := ((q, 0), (p, 0))
    let w : Label := ((0, f), (0, g))
    ⇑(mixedVacuumGradient (G.gradScale 0)
      (coordinates 2 (energyData c z)) (coordinates 2 (energyData c w)) sc) =ᵐ[volume]
      fun k => -(ScalarModel.bracket k ^ 2 : ℂ) * transform (mixedScalarForceTest c q f) k /
        ((Real.sqrt 2 : ℂ) * (‖k‖ : ℂ)) := by
  intro z w
  rw [← mixedVacuumGradient_scaleDrop G z w]
  exact recover_scalar_coordinates _ _ (fun x => (stationaryMixedScalarGradient G q p f g x).1)
    (fun x => (stationaryMixedScalarGradient G q p f g x).2.trans
      (congrFun (mixedScalarForceTest_eq c q p f g) x).symm)

/-- The actual mixed scalar gradient preserves the separated output annulus
in the canonical order-two Fourier coordinates. -/
theorem stationaryMixedScalarGradient_fourier_annulus {c : Constants} {B : StationaryEnergy c}
    (G : PhaseGradient B) (q p : TT) (f g : Test) {a b d : ℝ}
    (hq : ∀ i j k, a < ‖k‖ → transform (q.val i j) k = 0)
    (hf : ∀ k, ‖k‖ ∉ Icc b d → transform f k = 0) :
    let z : Label := ((q, 0), (p, 0))
    let w : Label := ((0, f), (0, g))
    ∀ᵐ k ∂volume, ‖k‖ ∉ Icc (b - a) (a + d) →
      mixedVacuumGradient (G.gradScale 0) (coordinates 2 (energyData c z))
        (coordinates 2 (energyData c w)) sc k = 0 := by
  intro z w
  filter_upwards [stationaryMixedScalarGradient_fourier G q p f g] with k hk hout
  rw [hk, mixedScalarForceTest_transform_annulus c q f hq hf hout, mul_zero, zero_div]

end QG.Scalar.Fields
