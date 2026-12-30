import QG.Scalar.Measurements.Area.Multipoles.SolidHarmonicBasis
import QG.Scalar.Geometry.Radial.Mesh.RadialStageData
import Mathlib.Analysis.Fourier.AddCircle

/-! Product Parseval for log-frequency and the canonical spherical harmonics. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Scalar.Laboratory

open private memLp_angularIntegral from QG.Scalar.Geometry.Radial.Mesh.RadialStageData

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 850000

local instance : IsFiniteMeasure solid :=
  inferInstanceAs (IsFiniteMeasure (volume : Measure Space3).toSphere)

local instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

/-- The indexed scalar multiplets with one integer log frequency per mode. -/
abbrev RadialMeshIndex := ℤ × SolidHarmonicIndex

abbrev radialMeshMeasure (T : ℝ) [Fact (0 < T)] :
    Measure (Angle × AddCircle T) := solid.prod AddCircle.haarAddCircle

def radialMeshProductMode {T : ℝ} (i : RadialMeshIndex) : C(Angle × AddCircle T, ℂ) where
  toFun p := (solidHarmonic i.2 p.1 : ℂ) * fourier i.1 p.2
  continuous_toFun :=
    (Complex.continuous_ofReal.comp ((solidHarmonic i.2).continuous.comp continuous_fst)).mul
      ((fourier i.1).continuous.comp continuous_snd)

private theorem solid_inner (i j : SolidHarmonicIndex) :
    (∫ n : Angle, (solidHarmonic i n : ℂ) * (solidHarmonic j n : ℂ) ∂solid) =
      if i = j then 1 else 0 := by
  classical
  have h := (orthonormal_iff_ite.mp solidHarmonicLp_orthonormal) i j
  change ⟪ContinuousMap.toLp 2 solid ℝ (solidHarmonic i),
    ContinuousMap.toLp 2 solid ℝ (solidHarmonic j)⟫_ℝ = _ at h
  rw [solid_inner_toLp] at h
  simp_rw [← Complex.ofReal_mul]
  rw [integral_complex_ofReal]
  rw [h]
  split_ifs <;> norm_num

private theorem product_orthonormal {T : ℝ} [Fact (0 < T)] :
    Orthonormal ℂ (fun i => ContinuousMap.toLp 2 (radialMeshMeasure T) ℂ (radialMeshProductMode i)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [ContinuousMap.inner_toLp]
  simp only [mul_comm]
  change (∫ p, conj (radialMeshProductMode i p) * radialMeshProductMode j p
    ∂radialMeshMeasure T) = _
  have hs (p : Angle × AddCircle T) :
      conj (radialMeshProductMode i p) * radialMeshProductMode j p =
        ((solidHarmonic i.2 p.1 : ℂ) * (solidHarmonic j.2 p.1 : ℂ)) *
          (conj (fourier i.1 p.2) * fourier j.1 p.2) := by
    simp only [radialMeshProductMode, ContinuousMap.coe_mk, map_mul, Complex.conj_ofReal]
    ring
  simp_rw [hs]
  change (∫ p, ((fun n : Angle => (solidHarmonic i.2 n : ℂ) * (solidHarmonic j.2 n : ℂ)) p.1) *
    ((fun t : AddCircle T => conj (fourier i.1 t) * fourier j.1 t) p.2)
      ∂solid.prod AddCircle.haarAddCircle) = _
  rw [integral_prod_mul (μ := solid) (ν := AddCircle.haarAddCircle)
    (fun n : Angle => (solidHarmonic i.2 n : ℂ) * (solidHarmonic j.2 n : ℂ))
    (fun t : AddCircle T => conj (fourier i.1 t) * fourier j.1 t), solid_inner]
  have h := (orthonormal_iff_ite.mp (@orthonormal_fourier T _)) i.1 j.1
  rw [show (@fourierLp T _ 2 _ i.1) = ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (fourier i.1)
      by rfl, show (@fourierLp T _ 2 _ j.1) = ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (fourier j.1)
      by rfl, ContinuousMap.inner_toLp] at h
  simp only [mul_comm] at h
  change (∫ t : AddCircle T, conj (fourier i.1 t) * fourier j.1 t ∂AddCircle.haarAddCircle) = _ at h
  rw [h]
  by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;>
    simp [h₁, h₂, Prod.ext_iff]

private theorem ae_zero_of_solid_coefficients {f : Angle → ℂ} (hf : MemLp f 2 solid)
    (h : ∀ i : SolidHarmonicIndex,
      (∫ n, (solidHarmonic i n : ℂ) * f n ∂solid) = 0) : f =ᵐ[solid] 0 := by
  have hr : MemLp (fun n => (f n).re) 2 solid := hf.re
  have hi : MemLp (fun n => (f n).im) 2 solid := hf.im
  have hInt (i : SolidHarmonicIndex) :
      Integrable (fun n => (solidHarmonic i n : ℂ) * f n) solid := by
    have ht : MemLp (fun n => (solidHarmonic i n : ℂ)) ∞ solid := by
      refine memLp_top_of_bound
        (Complex.continuous_ofReal.comp (solidHarmonic i).continuous).aestronglyMeasurable
        ‖solidHarmonic i‖ (.of_forall fun n => ?_)
      rw [Complex.norm_real]
      exact ContinuousMap.norm_coe_le_norm (solidHarmonic i) n
    have hm := ht.mono_exponent (show (2 : ℝ≥0∞) ≤ ∞ by simp)
    exact hm.integrable_mul hf
  have hR : hr.toLp _ = 0 := by
    apply solidHarmonicHilbertBasis.repr.injective
    apply lp.ext
    funext i
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply, solidHarmonicHilbertBasis_apply,
      L2.inner_def]
    have hEq : (∫ n, ⟪solidHarmonicLp i n, hr.toLp (fun n => (f n).re) n⟫_ℝ ∂solid) =
        (∫ n, (solidHarmonic i n : ℂ) * f n ∂solid).re := by
      change _ = RCLike.re (∫ n, (solidHarmonic i n : ℂ) * f n ∂solid)
      rw [← integral_re (hInt i)]
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) solid (solidHarmonic i),
        hr.coeFn_toLp] with n hn hn'
      rw [show solidHarmonicLp i n = solidHarmonic i n from hn, hn']
      simp [mul_comm]
    rw [hEq, h]
    rfl
  have hI : hi.toLp _ = 0 := by
    apply solidHarmonicHilbertBasis.repr.injective
    apply lp.ext
    funext i
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply, solidHarmonicHilbertBasis_apply,
      L2.inner_def]
    have hEq : (∫ n, ⟪solidHarmonicLp i n, hi.toLp (fun n => (f n).im) n⟫_ℝ ∂solid) =
        (∫ n, (solidHarmonic i n : ℂ) * f n ∂solid).im := by
      change _ = RCLike.im (∫ n, (solidHarmonic i n : ℂ) * f n ∂solid)
      rw [← integral_im (hInt i)]
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) solid (solidHarmonic i),
        hi.coeFn_toLp] with n hn hn'
      rw [show solidHarmonicLp i n = solidHarmonic i n from hn, hn']
      simp [mul_comm]
    rw [hEq, h]
    rfl
  filter_upwards [hr.coeFn_toLp.symm.trans (hR ▸ Lp.coeFn_zero ℝ 2 solid),
    hi.coeFn_toLp.symm.trans (hI ▸ Lp.coeFn_zero ℝ 2 solid)] with n hrn hin
  exact Complex.ext hrn hin

private theorem lp_product_inner {T : ℝ} [Fact (0 < T)]
    {f : Angle × AddCircle T → ℂ} (hf : MemLp f 2 (radialMeshMeasure T)) (i : RadialMeshIndex) :
    ⟪ContinuousMap.toLp 2 (radialMeshMeasure T) ℂ (radialMeshProductMode i), hf.toLp f⟫_ℂ =
      ∫ p, conj (radialMeshProductMode i p) * f p ∂radialMeshMeasure T := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
    (radialMeshMeasure T) (radialMeshProductMode i), hf.coeFn_toLp] with p hp hp'
  rw [hp, hp', RCLike.inner_apply']

private theorem radialMeshProduct_complete {T : ℝ} [Fact (0 < T)]
    (f : Lp ℂ 2 (radialMeshMeasure T))
    (h : ∀ i : RadialMeshIndex,
      ⟪ContinuousMap.toLp 2 (radialMeshMeasure T) ℂ (radialMeshProductMode i), f⟫_ℂ = 0) :
    f = 0 := by
  have hf := Lp.memLp f
  let g := hf.aestronglyMeasurable.mk f
  have hgEq : (f : Angle × AddCircle T → ℂ) =ᵐ[radialMeshMeasure T] g :=
    hf.aestronglyMeasurable.ae_eq_mk
  have hgM : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hg : MemLp g 2 (radialMeshMeasure T) := (memLp_congr_ae hgEq).mp hf
  have hfg : hg.toLp g = f := Lp.ext (hg.coeFn_toLp.trans hgEq.symm)
  let u (i : SolidHarmonicIndex) (p : Angle × AddCircle T) :=
    (solidHarmonic i p.1 : ℂ) * g p
  have hu (i) : MemLp (u i) 2 (radialMeshMeasure T) := by
    refine hg.of_le_mul (c := ‖solidHarmonic i‖) ?_ (.of_forall fun p => ?_)
    · exact ((Complex.continuous_ofReal.comp (solidHarmonic i).continuous).comp
        continuous_fst).aestronglyMeasurable.mul hg.aestronglyMeasurable
    · dsimp only [u]
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _)
  let a (i : SolidHarmonicIndex) (t : AddCircle T) := ∫ n, u i (n,t) ∂solid
  have ha (i) : MemLp (a i) 2 AddCircle.haarAddCircle := memLp_angularIntegral (hu i)
  have hc (i) (j : ℤ) : fourierCoeff ((ha i).toLp (a i)) j = 0 := by
    have hJ := h (j,i)
    rw [← hfg, lp_product_inner] at hJ
    rw [fourierCoeff_congr_ae (ha i).coeFn_toLp, fourierCoeff]
    have hIn : Integrable (fun p => conj (radialMeshProductMode (j,i) p) * g p)
        (radialMeshMeasure T) := by
      have hφ : MemLp (fun p => radialMeshProductMode (j,i) p) 2 (radialMeshMeasure T) :=
        (memLp_top_of_bound (radialMeshProductMode (j,i)).continuous.aestronglyMeasurable
          ‖radialMeshProductMode (T := T) (j,i)‖
          (.of_forall fun p => ContinuousMap.norm_coe_le_norm _ p)).mono_exponent (by simp)
      exact hφ.star.integrable_mul hg
    rw [integral_prod_symm _ hIn] at hJ
    convert hJ using 1
    apply integral_congr_ae
    refine .of_forall fun t => ?_
    simp only [smul_eq_mul, a, ← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun n => by
      simp only [u, radialMeshProductMode, ContinuousMap.coe_mk, map_mul, Complex.conj_ofReal, fourier_neg]
      ring
  have hA (i) : a i =ᵐ[AddCircle.haarAddCircle] 0 := by
    have hz : (ha i).toLp (a i) = 0 := by
      apply fourierBasis.repr.injective
      apply lp.ext
      funext j
      rw [map_zero, lp.coeFn_zero, Pi.zero_apply, fourierBasis_repr, hc]
    exact (ha i).coeFn_toLp.symm.trans (hz ▸ Lp.coeFn_zero ℂ 2 AddCircle.haarAddCircle)
  have hSect : ∀ᵐ t ∂(AddCircle.haarAddCircle : Measure (AddCircle T)),
      (fun n => g (n,t)) =ᵐ[solid] 0 := by
    have hs := (hg.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).prod_left_ae
    filter_upwards [ae_all_iff.mpr hA, hs] with t ht hs
    have hm : AEStronglyMeasurable (fun n : Angle => g (n,t)) solid :=
      (hgM.comp_measurable (measurable_id.prodMk (measurable_const (a := t)))).aestronglyMeasurable
    have hb : MemLp (fun n => g (n,t)) 2 solid :=
      (memLp_norm_iff hm).mp ((memLp_two_iff_integrable_sq hm.norm).mpr hs)
    exact ae_zero_of_solid_coefficients hb ht
  have hSwap : ∀ᵐ p ∂(AddCircle.haarAddCircle : Measure (AddCircle T)).prod solid, g p.swap = 0 :=
    (Measure.ae_prod_iff_ae_ae ((hgM.measurable.comp measurable_swap) (measurableSet_singleton 0))).mpr hSect
  have hZero : g =ᵐ[radialMeshMeasure T] 0 := by
    have he := (Measure.measurePreserving_swap (μ := solid) (ν := (AddCircle.haarAddCircle :
      Measure (AddCircle T)))).quasiMeasurePreserving.ae hSwap
    exact he.mono fun p hp => by
      change g p = (0 : ℂ)
      simpa only [Prod.swap_swap] using hp
  exact Lp.ext (hgEq.trans (hZero.trans (Lp.coeFn_zero ℂ 2 (radialMeshMeasure T)).symm))

/-- The complex Hilbert basis consists of the actual normalized canonical
spherical harmonics multiplied by normalized-Haar log Fourier modes. -/
def radialMeshProductBasis (T : ℝ) [Fact (0 < T)] :
    HilbertBasis RadialMeshIndex ℂ (Lp ℂ 2 (radialMeshMeasure T)) :=
  HilbertBasis.mkOfOrthogonalEqBot product_orthonormal (by
    apply le_antisymm
    · intro f hf
      exact radialMeshProduct_complete f
        (fun i => ((Submodule.mem_orthogonal _ _).mp hf) _ (Submodule.subset_span (mem_range_self i)))
    · exact bot_le)


theorem radialMeshProductBasis_apply {T : ℝ} [Fact (0 < T)] (i : RadialMeshIndex) :
    radialMeshProductBasis T i =
      ContinuousMap.toLp 2 (radialMeshMeasure T) ℂ (radialMeshProductMode i) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) i

theorem radialMeshProduct_repr {T : ℝ} [Fact (0 < T)]
    {f : Angle × AddCircle T → ℂ} (hf : MemLp f 2 (radialMeshMeasure T)) (i : RadialMeshIndex) :
    (radialMeshProductBasis T).repr (hf.toLp f) i =
      ∫ p, conj (radialMeshProductMode i p) * f p ∂radialMeshMeasure T := by
  rw [HilbertBasis.repr_apply_apply, radialMeshProductBasis_apply]
  exact lp_product_inner hf i

end QG.Scalar.Geometry
