import QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionVectorCoherent
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! A dimension-independent bound for the vector-valued coherent correction. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace QG.Scalar.Fields

open ScalarModel Boson
open QG.Scalar.Geometry NativeAntiWickCoherent PhysicalCorrectionLabelProduct
open PhysicalCorrectionVectorCoherent PhysicalCorrectionCappedRemoval
open private expSpan resolution resolution_span projection_idem diag_integral
  from QG.Scalar.Geometry.CalibrationNative.NativeAntiWickOperator
open private column_integrable from QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionVectorCoherent

variable {H : Hilbert} (S : Sectors H) (P : DS.Modes)

private theorem vectorCoherent_product_resolution {ι : Type*} (I : Finset ι)
    (f : ι → OneParticleLabel) (u : ι → H.E)
    (hu : ∀ i ∈ I, u i ∈ expSpan (S.fock 1)) :
    let p (z : MeshSpace P) := regularCoherentProjection S P z
    let w (z : MeshSpace P) := ∑ i ∈ I, pure S (f i) (p z (u i))
    let w₀ := ∑ i ∈ I, pure S (f i) (u i)
    Integrable (fun z => ‖w z‖ ^ 2) ∧
      (∫ z, ‖w z‖ ^ 2) = Real.pi ^ P.d * ‖w₀‖ ^ 2 := by
  classical
  intro p w w₀
  let J (i k : ι) (z : MeshSpace P) := ⟪f i, f k⟫_ℂ * ⟪u i, p z (u k)⟫_ℂ
  have hJ (i hi k hk) := resolution_span (S.fock 1) P (u i) (u k) (hu i hi) (hu k hk)
  have hIdem (z : MeshSpace P) (v : H.E) : p z (p z v) = p z v :=
    projection_idem (S.fock 1) P z v
  have hEntry (z : MeshSpace P) (i k : ι) :
      ⟪p z (u i), p z (u k)⟫_ℂ = ⟪u i, p z (u k)⟫_ℂ := by
    have hAdj : (p z).adjoint = p z := (regularCoherentProjection_selfAdjoint S P z).adjoint_eq
    rw [← (p z).adjoint_inner_right, hAdj, hIdem]
  have hSq (z : MeshSpace P) : ((‖w z‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ I, ∑ k ∈ I, J i k z := by
    rw [Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K]
    simp only [w, sum_inner, inner_sum, pure_inner, hEntry, J]
    exact Finset.sum_comm
  have hIntegrable (i : ι) (hi : i ∈ I) (k : ι) (hk : k ∈ I) : Integrable (J i k) :=
    (hJ i hi k hk).1.const_mul _
  have hSum : Integrable (fun z => ∑ i ∈ I, ∑ k ∈ I, J i k z) :=
    integrable_finsetSum I fun i hi => integrable_finsetSum I fun k hk => hIntegrable i hi k hk
  have hInt (i : ι) (hi : i ∈ I) (k : ι) (hk : k ∈ I) :
      (∫ z, J i k z) = (Real.pi : ℂ)^P.d * ⟪pure S (f i) (u i), pure S (f k) (u k)⟫_ℂ := by
    dsimp only [J]
    have he := (hJ i hi k hk).2
    change (∫ z : MeshSpace P, ⟪u i, p z (u k)⟫_ℂ) = _ at he
    rw [integral_const_mul, he, pure_inner, mul_left_comm]
  have hEq : (∫ z, ((‖w z‖ ^ 2 : ℝ) : ℂ)) = (Real.pi : ℂ)^P.d * ((‖w₀‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hSq]
    rw [integral_finsetSum I (fun i hi => integrable_finsetSum I fun k hk => hIntegrable i hi k hk)]
    rw [Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K]
    simp only [w₀, sum_inner, inner_sum, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i hi => by
      rw [integral_finsetSum I (fun k hk => hIntegrable i hi k hk)]
      exact Finset.sum_congr rfl fun k hk => hInt i hi k hk
  refine ⟨?_, ?_⟩
  · have h := hSum.re
    simp_rw [← hSq, RCLike.re_to_complex, Complex.ofReal_re] at h
    exact h
  · exact_mod_cast hEq

private theorem vectorCoherent_product_bound {ι : Type*} (I : Finset ι)
    (f : ι → OneParticleLabel) (u : ι → H.E)
    (hu : ∀ i ∈ I, u i ∈ expSpan (S.fock 1)) {v : H.E} (hv : v ∈ expSpan (S.fock 1))
    {g : MeshSpace P → OneParticleLabel} (hg : Integrable g) {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ z, ‖g z‖ ≤ C) :
    let w₀ := ∑ i ∈ I, pure S (f i) (u i)
    ‖⟪w₀, vectorIntegral S P g hg v⟫_ℂ‖ ≤ C * (‖w₀‖ * ‖v‖) := by
  classical
  intro w₀
  let p (z : MeshSpace P) := regularCoherentProjection S P z
  let w (z : MeshSpace P) := ∑ i ∈ I, pure S (f i) (p z (u i))
  have hEq (z : MeshSpace P) : ⟪w₀, column S P g v z⟫_ℂ = ⟪w z, column S P g v z⟫_ℂ := by
    simp only [w₀, w, column, insertLabel_apply, sum_inner, pure_inner]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    have hAdj : (p z).adjoint = p z := (regularCoherentProjection_selfAdjoint S P z).adjoint_eq
    have hIdem : p z (p z v) = p z v := projection_idem (S.fock 1) P z v
    rw [← (p z).adjoint_inner_right, hAdj, hIdem]
  have hwC : Continuous w := continuous_finsetSum I fun i _ =>
    (insertLabel S (f i)).continuous.comp (regularCoherentProjection_continuous S P (u i))
  have hvC : Continuous (fun z => p z v) := regularCoherentProjection_continuous S P v
  obtain ⟨hwI, hwSq⟩ := vectorCoherent_product_resolution S P I f u hu
  obtain ⟨hvI, hvSq⟩ := diag_integral (S.fock 1) P v hv
  change Integrable (fun z : MeshSpace P => ‖w z‖^2) volume at hwI
  change (∫ z : MeshSpace P, ‖w z‖^2) = _ at hwSq
  change Integrable (fun z : MeshSpace P => ‖p z v‖^2) volume at hvI
  change (∫ z : MeshSpace P, ‖p z v‖^2) = _ at hvSq
  have hfLP : MemLp (fun z => ‖w z‖) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hwC.norm.aestronglyMeasurable).mpr ?_
    simpa only [norm_norm] using hwI
  have hvLP : MemLp (fun z => ‖p z v‖) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hvC.norm.aestronglyMeasurable).mpr ?_
    simpa only [norm_norm] using hvI
  have hp : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hProd : Integrable (fun z => ‖w z‖ * ‖p z v‖) :=
    hfLP.integrable_mul hvLP
  have hCS : (∫ z, ‖w z‖ * ‖p z v‖) ≤ (Real.pi ^ P.d) * (‖w₀‖ * ‖v‖) := by
    have h := integral_mul_norm_le_Lp_mul_Lq hp
      (by simpa using hfLP : MemLp (fun z => ‖w z‖) (ENNReal.ofReal 2) volume)
      (by simpa using hvLP : MemLp (fun z => ‖p z v‖) (ENNReal.ofReal 2) volume)
    simp only [norm_norm, Real.rpow_two] at h
    rw [hwSq, hvSq, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
    refine h.trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    linear_combination (‖w₀‖ * ‖v‖) * Real.sq_sqrt (by positivity : 0 ≤ Real.pi ^ P.d)
  let k : ℝ := Real.pi ^ P.d
  have hk : 0 < k := by dsimp only [k]; positivity
  rw [vectorIntegral_entry S P hg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk.le)]
  apply (inv_mul_le_iff₀ hk).mpr
  calc
    _ ≤ ∫ z, ‖⟪w₀, column S P g v z⟫_ℂ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, C * (‖w z‖ * ‖p z v‖) := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hProd.const_mul C)
      refine ae_of_all _ fun z => ?_
      change ‖⟪w₀, column S P g v z⟫_ℂ‖ ≤ C * (‖w z‖ * ‖p z v‖)
      rw [hEq, column, insertLabel_apply]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [pure_norm, mul_left_comm]
      exact mul_le_mul_of_nonneg_right (hG z) (by positivity)
    _ ≤ k * (C * (‖w₀‖ * ‖v‖)) := by
      rw [integral_const_mul, mul_left_comm k]
      exact mul_le_mul_of_nonneg_left hCS hC

/-- The vector coherent operator on the physical removal carrier is
bounded by the pointwise norm of its one-label symbol, with no rank or
phase-space volume factor. The phase space is the same Lebesgue measure
and normalization as the fitted energy. -/
theorem regularPhysicalCorrection_vectorIntegral_norm_le {g : MeshSpace P → OneParticleLabel}
    (hg : Integrable g) {C : ℝ} (hC : 0 ≤ C) (hG : ∀ z, ‖g z‖ ≤ C) :
    ‖vectorIntegral S P g hg‖ ≤ C := by
  classical
  let D := expSpan (S.fock 1)
  have hd : Dense (D : Set H.E) := (S.fock 1).total
  let F (p : OneParticleLabel × D) := pure S p.1 p.2
  let W := Submodule.span ℂ (range F)
  let K := W.topologicalClosure
  let V := vectorIntegral S P g hg
  have hMem (f : OneParticleLabel) (v : H.E) : pure S f v ∈ K := by
    have hClosed : IsClosed {v : H.E | insertLabel S f v ∈ K} :=
      W.isClosed_topologicalClosure.preimage (insertLabel S f).continuous
    apply hClosed.closure_subset_iff.mpr _ (hd v)
    intro u hu
    exact W.le_topologicalClosure (Submodule.subset_span ⟨(f, ⟨u, hu⟩), rfl⟩)
  have hCol (v : H.E) : V v ∈ K := by
    rw [vectorIntegral_apply S P hg]
    apply K.smul_mem
    have hProj (z : MeshSpace P) : K.starProjection (column S P g v z) = column S P g v z :=
      K.starProjection_eq_self_iff.mpr (hMem (g z) (regularCoherentProjection S P z v))
    apply K.starProjection_eq_self_iff.mp
    change ((K.starProjection).restrictScalars ℝ) (∫ z, column S P g v z) = _
    rw [← ContinuousLinearMap.integral_comp_comm _ (column_integrable S P hg v)]
    exact integral_congr_ae (ae_of_all _ hProj)
  have hBound (v : H.E) (hv : v ∈ D) : ‖V v‖ ≤ C * ‖v‖ := by
    have hClosed : IsClosed {w : RemovalSpace | ‖⟪w, V v⟫_ℂ‖ ≤ C * (‖w‖ * ‖v‖)} :=
      isClosed_le (continuous_id.inner continuous_const).norm (by fun_prop)
    have hw (w : RemovalSpace) (hw : w ∈ W) :
        ‖⟪w, V v⟫_ℂ‖ ≤ C * (‖w‖ * ‖v‖) := by
      obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw
      let f (p : OneParticleLabel × D) := a p • p.1
      let u (p : OneParticleLabel × D) : H.E := p.2
      have he : Finsupp.linearCombination ℂ F a = ∑ i ∈ a.support, pure S (f i) (u i) := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        apply Finset.sum_congr rfl
        intro i _
        change a i • (insertLabel S i.1) (u i) = (insertLabel S (a i • i.1)) (u i)
        rw [map_smul]
        rfl
      change ‖⟪Finsupp.linearCombination ℂ F a, V v⟫_ℂ‖ ≤
        C * (‖Finsupp.linearCombination ℂ F a‖ * ‖v‖)
      rw [he]
      exact vectorCoherent_product_bound S P a.support f u (fun i _ => i.2.property) hv hg hC hG
    have hDiag := hClosed.closure_subset_iff.mpr hw (hCol v)
    change ‖⟪V v, V v⟫_ℂ‖ ≤ C * (‖V v‖ * ‖v‖) at hDiag
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at hDiag
    by_cases hz : ‖V v‖ = 0
    · rw [hz]
      exact mul_nonneg hC (norm_nonneg _)
    · apply (le_of_mul_le_mul_right ?_ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)))
      nlinarith only [hDiag]
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  have hClosed : IsClosed {v : H.E | ‖V v‖ ≤ C * ‖v‖} :=
    isClosed_le V.continuous.norm (by fun_prop)
  exact hClosed.closure_subset_iff.mpr hBound (hd v)

end QG.Scalar.Fields
