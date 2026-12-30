import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTomitaSpectrum
import QG.Spectral.Continuous
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! Involutivity of the polar factor of a standard real-space Tomita graph. -/

noncomputable section

open Filter MeasureTheory Set QG.Recognition QG.Spectral QG.ScalarModel
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

open private anti_inner from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTomitaSpectrum
open private boundedAdd from QG.Spectral.Continuous

variable {Y : Hilbert}

private theorem positive_of_symbol (K : Spectrum Y) (f : ℝ → ℝ)
    (hf : IsBoundedBorel (fun t => (f t : ℂ))) (hpos : ∀ t, 0 ≤ f t) :
    0 ≤ K.bounded (fun t => (f t : ℂ)) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro v
  rw [← inner_conj_symm, boundedDiag K hf, integral_complex_ofReal]
  simp only [Complex.conj_ofReal]
  exact ⟨rfl, integral_nonneg hpos⟩

private theorem positive_denseRange_of_symbol (K : Spectrum Y) (f : ℝ → ℝ)
    (hfm : Measurable f) (hf : IsBoundedBorel (fun t => (f t : ℂ))) (hpos : ∀ t, 0 < f t) :
    DenseRange (K.bounded (fun t => (f t : ℂ))) := by
  let g (t : ℝ) : ℂ := ((f t)⁻¹ : ℝ)
  have hg : Measurable g := Complex.continuous_ofReal.measurable.comp hfm.inv
  have hd : Dense ((K.mult g).domain : Set Y.E) :=
    (K.real (fun t => (f t)⁻¹) hfm.inv).dense_domain
  apply hd.mono
  intro v hv
  obtain ⟨u,hu⟩ := graphExists.mp hv
  have hprod : (fun t => (f t : ℂ)) * g = 1 := by
    funext t
    change (f t : ℂ) * ((f t)⁻¹ : ℝ) = 1
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hpos t).ne', Complex.ofReal_one]
  have h := (graphProduct hg hf.1 hu).mpr (hprod ▸ graphOne K v)
  exact ⟨u,graphUnique (graphBounded K hf u) h⟩

private theorem positive_square_inner {A : Op Y} (hA : 0 ≤ A) (v w : Y.E) :
    ⟪v,(A*A) w⟫_ℂ = ⟪A v,A w⟫_ℂ := by
  let := Y.complete
  have hsa := ((ContinuousLinearMap.nonneg_iff_isPositive).mp hA).isSelfAdjoint.adjoint_eq
  change ⟪v,A (A w)⟫_ℂ = _
  rw [← hsa, ContinuousLinearMap.adjoint_inner_right, hsa]

private theorem involutive_of_positive_flip
    (A B : Op Y) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (J Q : Y.E ≃ₛₗᵢ[starRingEnd ℂ] Y.E)
    (hQ : Function.Involutive Q) (hRow : ∀ v, B (Q v) = J (A v))
    (hDense : DenseRange A) :
    Function.Involutive J := by
  let C : Op Y :=
    { toFun := fun v => Q (B (Q v))
      map_add' := fun v w => by simp only [map_add]
      map_smul' := fun z v => by simp only [RingHom.id_apply, map_smulₛₗ, Complex.conj_conj]
      cont := Q.continuous.comp (B.continuous.comp Q.continuous) }
  have hC : 0 ≤ C := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
    intro v
    have hb := (ContinuousLinearMap.isPositive_iff_complex B).mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hB) (Q v)
    have hInner : ⟪C v,v⟫_ℂ = conj ⟪B (Q v),Q v⟫_ℂ := by
      change ⟪Q (B (Q v)),v⟫_ℂ = _
      rw [← anti_inner Q, hQ]
    rw [hInner, ← hb.1]
    simp only [Complex.conj_ofReal]
    exact ⟨rfl, hb.2⟩
  have hSq : C*C = A*A := by
    ext v
    apply ext_inner_left ℂ
    intro w
    rw [positive_square_inner hC, positive_square_inner hA]
    change ⟪Q (B (Q w)),Q (B (Q v))⟫_ℂ = _
    rw [anti_inner Q, hRow, hRow, anti_inner J,
      Complex.conj_conj]
  let := Y.complete
  have hCA : C = A :=
    (CFC.sqrt_unique hSq hC).symm.trans (CFC.sqrt_mul_self A hA)
  have hJQ (v : Y.E) : J (A v) = Q (A v) := by
    calc
      _ = B (Q v) := (hRow v).symm
      _ = Q (C v) := (hQ _).symm
      _ = Q (A v) := by rw [hCA]
  have he (v : Y.E) : J v = Q v :=
    hDense.induction (fun _ ⟨u, hu⟩ => hu ▸ hJQ u)
      (isClosed_eq J.continuous Q.continuous) v
  intro v
  rw [he, he, hQ]

private theorem tomita_modular_involution_of_positive_symbol
    (K : Spectrum Y) (S : Submodule ℝ Y.E) (f : ℝ → ℝ)
    (hf : Measurable f) (hfPos : ∀ t, 0 < f t) (J : Y.E ≃ₛₗᵢ[starRingEnd ℂ] Y.E)
    (hPol : ∀ v a : Y.E, (v,a) ∈ tomitaGraph S ↔
      Graph (K.mult (fun t => (f t : ℂ))) v (J.symm a)) :
    Function.Involutive J := by
  let d (t : ℝ) := Real.sqrt (1 + f t ^ 2)
  let a (t : ℝ) := f t / d t
  let b (t : ℝ) := (d t)⁻¹
  let aC (t : ℝ) : ℂ := a t
  let bC (t : ℝ) : ℂ := b t
  let fC (t : ℝ) : ℂ := f t
  have hd : ∀ t, 0 < d t := fun _ => Real.sqrt_pos.2 (by positivity)
  have hdSq (t : ℝ) : d t ^ 2 = 1 + f t ^ 2 :=
    Real.sq_sqrt (by positivity)
  have ha (t : ℝ) : 0 < a t := div_pos (hfPos t) (hd t)
  have hb (t : ℝ) : 0 < b t := inv_pos.2 (hd t)
  have hss (t : ℝ) : a t ^ 2 + b t ^ 2 = 1 := by
    dsimp [a,b]
    field_simp [(hd t).ne']
    nlinarith only [hdSq t]
  have hfm : Measurable fC := Complex.continuous_ofReal.measurable.comp hf
  have hdm : Measurable d := Real.continuous_sqrt.measurable.comp
    (measurable_const.add (hf.pow_const 2))
  have ham : Measurable a := hf.div hdm
  have hbm : Measurable b := hdm.inv
  have haBB : IsBoundedBorel aC := ⟨Complex.continuous_ofReal.measurable.comp ham, 1, fun t => by
    change ‖(a t : ℂ)‖ ≤ 1
    rw [Complex.norm_of_nonneg (ha t).le]
    nlinarith only [hss t, sq_nonneg (b t), (ha t).le]⟩
  have hbBB : IsBoundedBorel bC := ⟨Complex.continuous_ofReal.measurable.comp hbm, 1, fun t => by
    change ‖(b t : ℂ)‖ ≤ 1
    rw [Complex.norm_of_nonneg (hb t).le]
    nlinarith only [hss t, sq_nonneg (a t), (hb t).le]⟩
  have hprod : fC * bC = aC := by
    funext t
    change (f t : ℂ) * ((d t)⁻¹ : ℝ) = (f t/d t : ℝ)
    rw [div_eq_mul_inv, Complex.ofReal_mul]
  have hsum : aC * aC + bC * bC = 1 := by
    funext t
    change (a t : ℂ) * a t + (b t : ℂ) * b t = 1
    exact_mod_cast (show a t * a t + b t * b t = 1 by simpa only [pow_two] using hss t)
  let A := K.bounded aC
  let B := K.bounded bC
  have hAP : 0 ≤ A := positive_of_symbol K a haBB (fun t => (ha t).le)
  have hBP : 0 ≤ B := positive_of_symbol K b hbBB (fun t => (hb t).le)
  have hsumA (v : Y.E) : A (A v) + B (B v) = v := by
    change K.bounded aC (K.bounded aC v) + K.bounded bC (K.bounded bC v) = _
    rw [boundedMul K haBB haBB, boundedMul K hbBB hbBB,
      ← boundedAdd K (bbMul haBB haBB) (bbMul hbBB hbBB), hsum, boundedOne]
  have hNorm (v : Y.E) : ‖A v‖^2 + ‖B v‖^2 = ‖v‖^2 := by
    have h := congrArg (fun u : Y.E => (⟪v,u⟫_ℂ).re) (hsumA v)
    change (⟪v,(A*A) v+(B*B) v⟫_ℂ).re = _ at h
    rw [inner_add_right, Complex.add_re, positive_square_inner hAP,
      positive_square_inner hBP] at h
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) (x := A v),
      norm_sq_eq_re_inner (𝕜 := ℂ) (x := B v), norm_sq_eq_re_inner (𝕜 := ℂ) (x := v)]
    exact h
  have hAB (v : Y.E) : A (B v) = B (A v) := by
    change K.bounded aC (K.bounded bC v) = K.bounded bC (K.bounded aC v)
    rw [boundedMul K haBB hbBB, boundedMul K hbBB haBB, mul_comm aC bC]
  have hR (v : Y.E) : Graph (K.mult fC) (B v) (A v) := by
    apply (graphProduct hbBB.1 hfm (graphBounded K hbBB v)).mpr
    rw [hprod]
    exact graphBounded K haBB v
  have hRcomm (v r : Y.E) (hr : Graph (K.mult fC) v r) : B r = A v := by
    have h := boundedAfterGraph hfm hbBB hr
    rw [mul_comm, hprod] at h
    exact graphUnique h (graphBounded K haBB v)
  let Q₀ : Y.E →ₛₗ[starRingEnd ℂ] Y.E :=
    { toFun := fun v => B (J (A v)) + A (J.symm (B v))
      map_add' := fun v w => by simp only [map_add]; abel
      map_smul' := fun z v => by
        simp only [map_smul, map_smulₛₗ, smul_add] }
  have hFlip (v : Y.E) :
      B (Q₀ v) = J (A v) ∧ A (Q₀ v) = J.symm (B v) := by
    have hT : (B v,J (A v)) ∈ tomitaGraph S :=
      (hPol _ _).mpr (by simpa only [J.symm_apply_apply] using hR v)
    have hr : Graph (K.mult fC) (J (A v)) (J.symm (B v)) :=
      (hPol _ _).mp (tomitaGraph_involution hT)
    have hc := hRcomm _ _ hr
    change B (B (J (A v)) + A (J.symm (B v))) = J (A v) ∧
      A (B (J (A v)) + A (J.symm (B v))) = J.symm (B v)
    constructor
    · rw [map_add, ← hAB, hc, add_comm, hsumA]
    · rw [map_add, hAB, ← hc, add_comm, hsumA]
  have hQinv (v : Y.E) : Q₀ (Q₀ v) = v := by
    change B (J (A (Q₀ v))) + A (J.symm (B (Q₀ v))) = v
    rw [(hFlip v).1, (hFlip v).2, J.apply_symm_apply, J.symm_apply_apply, add_comm, hsumA]
  have hQI (v : Y.E) : ‖Q₀ v‖ = ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← hNorm (Q₀ v), (hFlip v).1, (hFlip v).2, J.norm_map, J.symm.norm_map, add_comm, hNorm]
  let Q₁ : Y.E →ₛₗᵢ[starRingEnd ℂ] Y.E := ⟨Q₀,hQI⟩
  let Q := LinearIsometryEquiv.ofSurjective Q₁ (fun v => ⟨Q₀ v,hQinv v⟩)
  exact involutive_of_positive_flip A B hAP hBP J Q hQinv (fun v => (hFlip v).1)
    (positive_denseRange_of_symbol K a ham haBB ha)

/-- A polar factor for the exact real-space Tomita graph and the physical
modular half-power is involutive. -/
theorem tomita_logitPolar_involutive (KR : Spectrum Y) (S : Submodule ℝ Y.E)
    (J : Y.E ≃ₛₗᵢ[starRingEnd ℂ] Y.E)
    (hPol : ∀ v a : Y.E, (v,a) ∈ tomitaGraph S ↔
      Graph (KR.mult (fun t => (Real.exp (-t/2) : ℂ))) v (J.symm a)) :
    Function.Involutive J :=
  tomita_modular_involution_of_positive_symbol KR S (fun t => Real.exp (-t/2))
    (by fun_prop) (fun _ => Real.exp_pos _) J hPol

end QG.Scalar.Laboratory.Enlargement
