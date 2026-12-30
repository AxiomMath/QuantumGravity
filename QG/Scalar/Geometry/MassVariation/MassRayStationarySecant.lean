import QG.Scalar.Geometry.MassVariation.MassRayWeakHessianPairing

/-! The physical auxiliary secant and its weak inverse estimate. -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology BoundedContinuousFunction ENNReal

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 850000


open private coordinates_values coordinates_rates planeInputs_continuous_of_smooth_direction from
  QG.Scalar.Geometry.MassVariation.MassRayWeakHessianPairing

private theorem canonicalKernel_continuous_of_plane {c : Constants} {y : Amp} {a v w : Aux}
    (hr : Energy.RegularPoint c y a) (h : Continuous (planeInputs c y a v w))
    (i j : AuxiliaryJet) : Continuous (canonicalHessianKernel c y a i j) := by
  let Z (x : Space3) := ((baseDensityValues c y a x).coords, (baseDensityRates c y a x).coords)
  have hZ : Continuous Z := h.fst.prodMk h.snd.fst
  apply continuous_iff_continuousAt.mpr
  intro x
  have hx : 0 < (DensityValues.ofCoords (Z x).1).metric.det := by
    simp only [Z, coordinates_values]
    exact (hr.positive x).det_pos
  have hG := densityJetCoefficient_continuousAt_coords c (Z x) hx i j
  change ContinuousAt (fun r => densityJetCoefficient c (baseDensityValues c y a r)
    (baseDensityRates c y a r) i j) x
  simpa only [Function.comp_def, Z, coordinates_values, coordinates_rates] using hG.comp hZ.continuousAt

/-- A uniform multiplier-operator estimate on the actual auxiliary
segment proves the directional weak secant test. The direction is the
physical difference of the original represented endpoints. -/
theorem controlsStationarySecant_of_hessianOperator {c : Constants} {y : Amp} {a b : Aux}
    (hy : SmoothEnergy y) (T : WeakAuxiliary →L[ℝ] WeakAuxiliary) (ε : ℝ)
    (u v : AuxiliarySlot → ScalarCompletion 6)
    (hu : ∀ i x, dirichletValue 4 (u i) x = auxiliarySlot a i x)
    (hv : ∀ i x, dirichletValue 4 (v i) x = auxiliarySlot b i x)
    (hs : ∀ f ∈ auxFields (b - a), ContDiff ℝ 2 f)
    (hsegment : ∀ t ∈ Icc (0 : ℝ) 1, let A := (1-t) • a + t • b
      Energy.RegularPoint c y A ∧ (∀ f ∈ auxFields A, ContDiff ℝ 2 f) ∧
      ∃ K : WeakHessianCoefficients,
        (∀ i j, K.kernel i j =ᵐ[volume] canonicalHessianKernel c y A i j) ∧
        ‖weakHessianOperator K - T‖ ≤ ε) :
    ControlsStationarySecant c y a b T (weakAuxiliaryOfStrong v - weakAuxiliaryOfStrong u) ε := by
  intro t ht w hw
  let A := (1-t) • a + t • b
  let Δ := weakAuxiliaryOfStrong v - weakAuxiliaryOfStrong u
  obtain ⟨hr, ha, K, hK, hbound⟩ := hsegment t ht
  have hrep (q : AuxiliarySlot) (x : Space3) :
      dirichletValue 4 ((v - u) q) x = auxiliarySlot (b - a) q x := by
    simp only [Pi.sub_apply, map_sub, BoundedContinuousFunction.sub_apply, hv, hu]
    cases q with
    | mk k i => cases k <;> cases i <;> rfl
  have hpair := weakHessianOperator_apply_strong_test K (canonicalHessianKernel c y A)
    (canonicalKernel_continuous_of_plane hr (planeInputs_continuous_of_smooth_direction hr hy ha hs hw))
    hK (v-u) (b-a) hrep w hw
  rw [map_sub, strongAuxiliaryForget_apply v, strongAuxiliaryForget_apply u] at hpair
  have hd := weakVariation_hasDerivAt_auxiliary hr hy ha hs hw
  rw [← hpair] at hd
  have hshift : HasDerivAt (fun s : ℝ => s-t) 1 t := (hasDerivAt_id' t).sub_const t
  have hs' := hd.comp_of_eq t hshift (sub_self t).symm
  rw [mul_one] at hs'
  have heq (s : ℝ) : A + (s-t) • (b-a) = (1-s) • a + s • b := by
    simp only [A, smul_sub, sub_smul, one_smul]
    abel
  have hfEq : (fun s : ℝ => weakVariation c y (A + (s-t) • (b-a)) (testAux w)) =
      (fun s => weakVariation c y ((1-s) • a + s • b) (testAux w)) :=
    funext fun s => congrArg (fun B => weakVariation c y B (testAux w)) (heq s)
  change HasDerivAt (fun s : ℝ => weakVariation c y (A + (s-t) • (b-a)) (testAux w)) _ t at hs'
  rw [hfEq] at hs'
  have hsub := hs'.sub ((hasDerivAt_id' t).mul_const ⟪T Δ, includeWeakAux w⟫_ℝ)
  simp only [one_mul] at hsub
  refine ⟨⟪weakHessianOperator K Δ, includeWeakAux w⟫_ℝ - ⟪T Δ, includeWeakAux w⟫_ℝ,
    ?_, hsub.hasDerivWithinAt⟩
  rw [← inner_sub_left, ← sub_apply]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (((weakHessianOperator K - T).le_opNorm Δ).trans
      (mul_le_mul_of_nonneg_right hbound (norm_nonneg Δ))) (norm_nonneg _))

end QG.Scalar.Geometry.Dirichlet

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry

open private kernelOperatorBound kernelOperatorBound_nonneg norm_kernelLinearOperator from
  QG.Scalar.Geometry.MassVariation.MassRayKernelOperator

local instance secantCoefficientExponent (i j : AuxiliaryJet) : Fact (1 ≤ coefficientExponent i j) :=
  ⟨by
    rcases i with i | i <;> rcases j with j | j <;> norm_num [coefficientExponent]
    rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top
      (ENNReal.div_ne_top (by norm_num) (by norm_num))]
    norm_num [ENNReal.toReal_div]⟩

/-- The actual bilinear Hessian operator differs by at most its fixed
multiplier-map norm times the entrywise spatial Lebesgue tolerance. -/
theorem weakHessianOperator_sub_le_of_kernelBound (K L : WeakHessianCoefficients)
    {A B : AuxiliaryKernel} {ε : ℝ} (hε : 0 ≤ ε)
    (hK : ∀ i j, K.kernel i j =ᵐ[volume] A i j)
    (hL : ∀ i j, L.kernel i j =ᵐ[volume] B i j)
    (hbound : AuxiliaryKernelBound (A - B) ε) :
    ‖weakHessianOperator K - weakHessianOperator L‖ ≤
      ((Fintype.card AuxiliaryJet : ℝ)^2 * testSobolevConstant^2) * ε := by
  have hn : ‖K - L‖ ≤ ε := by
    apply (pi_norm_le_iff_of_nonneg hε).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hε).mpr
    intro j
    change ‖K i j - L i j‖ ≤ ε
    have he : (⇑(K i j - L i j)) =ᵐ[volume] A i j - B i j := by
      filter_upwards [Lp.coeFn_sub (K i j) (L i j), hK i j, hL i j] with x h₁ h₂ h₃
      simp only [h₁, Pi.sub_apply, WeakHessianCoefficients.kernel] at h₂ h₃ ⊢
      rw [h₂, h₃]
    rw [Lp.norm_def, eLpNorm_congr_ae he, toReal_eLpNorm]
    exact (hbound i j).2
  rw [← map_sub]
  exact (norm_kernelLinearOperator _).trans (mul_le_mul_of_nonneg_left hn kernelOperatorBound_nonneg)

end QG.Scalar.Geometry.Dirichlet

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical

open private regularPoint_of_smooth_fields from QG.Canonical.RegularPoint

private theorem auxFields_contDiff_combination {a b : Aux}
    (ha : ∀ f ∈ auxFields a, ∀ n : ℕ, ContDiff ℝ n f)
    (hb : ∀ f ∈ auxFields b, ∀ n : ℕ, ContDiff ℝ n f) (s t : ℝ) :
    ∀ f ∈ auxFields (s • a + t • b), ∀ n : ℕ, ContDiff ℝ n f := by
  intro f hf n
  have h (q : AuxiliarySlot) : ContDiff ℝ n (s • auxiliarySlot a q + t • auxiliarySlot b q) :=
    ((ha _ (auxiliarySlot_mem a q) n).const_smul s).add ((hb _ (auxiliarySlot_mem b q) n).const_smul t)
  simp only [auxFields, List.mem_append, List.mem_cons, List.mem_ofFn, List.not_mem_nil, or_false] at hf
  rcases hf with ((rfl | rfl) | ⟨i,rfl⟩) | ⟨i,rfl⟩
  · exact h (false,none)
  · exact h (true,none)
  · exact h (false,some i)
  · exact h (true,some i)

/-- On the common input the affine segment between the two smooth
stationary auxiliary endpoints preserves the positive spatial metric
and lapse and has regular canonical coefficients. -/
theorem stationary_auxiliary_segment_regular {c : Constants} {y : Amp} {a b : Aux}
    (hy : SmoothEnergy y) (ha : Energy.Stationary c y 0 a) (hb : Energy.Stationary c y 0 b)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : let A := (1-t) • a + t • b
    Energy.RegularPoint c y A ∧ ∀ f ∈ auxFields A, ∀ n : ℕ, ContDiff ℝ n f := by
  let A := (1-t) • a + t • b
  have hA : ∀ f ∈ auxFields A, ∀ n : ℕ, ContDiff ℝ n f :=
    auxFields_contDiff_combination (fun f hf => (ha.regular f hf).1)
      (fun f hf => (hb.regular f hf).1) (1-t) t
  refine ⟨regularPoint_of_smooth_fields hy hA ?_, hA⟩
  intro x
  have hmetric : spatialMetric c y A x =
      (1-t) • spatialMetric c y a x + t • spatialMetric c y b x := by
    ext i j
    change (1 + ((1-t) * a.1.1 x + t * b.1.1 x)) * kr i j + c.kappa * position y (tt i j) x =
      (1-t) * ((1 + a.1.1 x) * kr i j + c.kappa * position y (tt i j) x) +
        t * ((1 + b.1.1 x) * kr i j + c.kappa * position y (tt i j) x)
    ring
  have hlapse : 1 + A.2.1 x = (1-t) * (1 + a.2.1 x) + t * (1 + b.2.1 x) := by
    change 1 + ((1-t) * a.2.1 x + t * b.2.1 x) = _
    ring
  have hlt : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have ha' := ha.margins x
  have hb' := hb.margins x
  rw [hmetric, hlapse]
  by_cases h : 0 < t
  · exact ⟨Matrix.PosDef.posSemidef_add (ha'.1.posSemidef.smul hlt) (hb'.1.smul h),
      add_pos_of_nonneg_of_pos (mul_nonneg hlt ha'.2.1.le) (mul_pos h hb'.2.1)⟩
  · obtain rfl : t = 0 := le_antisymm (not_lt.mp h) ht.1
    simp only [sub_zero, one_smul, zero_smul, add_zero, one_mul, zero_mul]
    exact ⟨ha'.1, ha'.2.1⟩

end QG.Scalar.Geometry.Dirichlet

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical

/-- Two completed auxiliary fields with vanishing compact weak
variations agree under the actual segment multiplier bound. Only
C² regularity is needed on this segment. -/
theorem weak_auxiliary_eq_of_segment_kernelBound {c : Constants} {y : Amp} {a b : Aux}
    (hy : SmoothEnergy y)
    (ha : ∀ w : TestAux, compactAux w → weakVariation c y a (testAux w) = 0)
    (hb : ∀ w : TestAux, compactAux w → weakVariation c y b (testAux w) = 0)
    (u v : AuxiliarySlot → ScalarCompletion 6)
    (hu : ∀ i x, dirichletValue 4 (u i) x = auxiliarySlot a i x)
    (hv : ∀ i x, dirichletValue 4 (v i) x = auxiliarySlot b i x)
    (hd : ∀ f ∈ auxFields (b-a), ContDiff ℝ 2 f)
    (T : WeakAuxiliary ≃L[ℝ] WeakAuxiliary) (L : WeakHessianCoefficients) (B : AuxiliaryKernel)
    (hT : T.toContinuousLinearMap = weakHessianOperator L)
    (hL : ∀ i j, L.kernel i j =ᵐ[volume] B i j)
    {C ε : ℝ} (hInv : ∀ z, ‖T.symm z‖ ≤ C * ‖z‖) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hSmall : C * (((Fintype.card AuxiliaryJet : ℝ)^2 * testSobolevConstant^2) * ε) < 1)
    (hsegment : ∀ t ∈ Icc (0 : ℝ) 1, let A := (1-t) • a + t • b
      Energy.RegularPoint c y A ∧ (∀ f ∈ auxFields A, ContDiff ℝ 2 f) ∧
      ∃ K : WeakHessianCoefficients,
        (∀ i j, K.kernel i j =ᵐ[volume] canonicalHessianKernel c y A i j) ∧
        AuxiliaryKernelBound (canonicalHessianKernel c y A - B) ε) : a = b := by
  have h := controlsStationarySecant_of_hessianOperator hy T.toContinuousLinearMap
    (((Fintype.card AuxiliaryJet : ℝ)^2 * testSobolevConstant^2) * ε) u v hu hv hd
    (fun t ht => by
      obtain ⟨hr,hA,K,hK,hb⟩ := hsegment t ht
      refine ⟨hr,hA,K,hK,?_⟩
      rw [hT]
      exact weakHessianOperator_sub_le_of_kernelBound K L hε hK hL hb)
  have hz := weak_zero_secant_unique ha hb T hInv hC hSmall _ h
  exact (auxiliary_eq_of_weakAuxiliaryOfStrong_eq hv hu (sub_eq_zero.mp hz)).symm

/-- Two represented stationary solutions on the same physical input
coincide if the actual Hessian kernels on their whole auxiliary segment
stay within the inverse tolerance in the three spatial multiplier norms. -/
theorem stationary_auxiliary_eq_of_segment_kernelBound {c : Constants} {y : Amp} {a b : Aux}
    (hy : SmoothEnergy y) (ha : Energy.Stationary c y 0 a) (hb : Energy.Stationary c y 0 b)
    (u v : AuxiliarySlot → ScalarCompletion 6)
    (hu : ∀ i x, dirichletValue 4 (u i) x = auxiliarySlot a i x)
    (hv : ∀ i x, dirichletValue 4 (v i) x = auxiliarySlot b i x)
    (T : WeakAuxiliary ≃L[ℝ] WeakAuxiliary) (L : WeakHessianCoefficients) (B : AuxiliaryKernel)
    (hT : T.toContinuousLinearMap = weakHessianOperator L)
    (hL : ∀ i j, L.kernel i j =ᵐ[volume] B i j)
    {C ε : ℝ} (hInv : ∀ z, ‖T.symm z‖ ≤ C * ‖z‖) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hSmall : C * (((Fintype.card AuxiliaryJet : ℝ)^2 * testSobolevConstant^2) * ε) < 1)
    (hsegment : ∀ t ∈ Icc (0 : ℝ) 1, let A := (1-t) • a + t • b
      ∃ K : WeakHessianCoefficients,
        (∀ i j, K.kernel i j =ᵐ[volume] canonicalHessianKernel c y A i j) ∧
        AuxiliaryKernelBound (canonicalHessianKernel c y A - B) ε) : a = b := by
  have hd : ∀ f ∈ auxFields (b-a), ContDiff ℝ 2 f := by
    intro f hf
    have he : b-a = (-1 : ℝ) • a + (1 : ℝ) • b := by simp [sub_eq_add_neg, add_comm]
    rw [he] at hf
    exact auxFields_contDiff_combination (fun f hf => (ha.regular f hf).1)
      (fun f hf => (hb.regular f hf).1) _ _ f hf 2
  exact weak_auxiliary_eq_of_segment_kernelBound hy (stationary_compact_weak_zero ha hy)
    (stationary_compact_weak_zero hb hy) u v hu hv hd T L B hT hL hInv hC hε hSmall
    (fun t ht => by
      obtain ⟨hr,hA⟩ := stationary_auxiliary_segment_regular hy ha hb ht
      exact ⟨hr, fun f hf => hA f hf 2, hsegment t ht⟩)

end QG.Scalar.Geometry.Dirichlet
