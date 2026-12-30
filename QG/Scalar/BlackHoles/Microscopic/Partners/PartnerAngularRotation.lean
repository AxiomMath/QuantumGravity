import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerEncodedWords
import QG.Scalar.Measurements.Area.Multipoles.SolidHarmonicBasis
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Orthogonal component action and the spin-zero column for the two angular ports. -/

noncomputable section

open Filter MeasureTheory Matrix QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PartnerPorts QG.Scalar.Barriers QG.Scalar.Laboratory
open scoped Classical BigOperators InnerProductSpace ContDiff Laplacian Pointwise

namespace QG.Scalar.Microscopic

local instance : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

local instance : solid.IsOpenPosMeasure := by
  unfold solid
  infer_instance

local instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

private theorem angularLaplacian_eq_grad2 {f : Function3} (hf : ContDiff ℝ 2 f)
    (x : Space3) : Δ f x = grad2 f x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun Axis ℝ), grad2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ f) x (axis i) (axis i) =
    fderiv ℝ (fun y => fderiv ℝ f y (axis i)) x (axis i)
  rw [fderiv_clm_apply ((hf.fderiv_right (m := 1) (by norm_num)).differentiable
    (by norm_num) x) (differentiableAt_const _)]
  simp

private theorem angularGrad2_comp (e : Space3 ≃ₗᵢ[ℝ] Space3) {f : Function3}
    (hf : ContDiff ℝ 2 f) (x : Space3) : grad2 (f ∘ e) x = grad2 f (e x) := by
  have hcomp : ContDiff ℝ 2 (f ∘ e) := hf.comp e.toContinuousLinearEquiv.contDiff
  rw [← angularLaplacian_eq_grad2 hcomp, ← angularLaplacian_eq_grad2 hf]
  let b := EuclideanSpace.basisFun Axis ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (b.map e)]
  change (∑ i, iteratedFDeriv ℝ 2 (f ∘ e.toContinuousLinearEquiv.toContinuousLinearMap) x
    ![b i, b i]) = _
  rw [e.toContinuousLinearEquiv.toContinuousLinearMap.iteratedFDeriv_comp_right hf x (by simp)]
  simp only [OrthonormalBasis.map_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  funext j
  fin_cases j <;> rfl

private def angularSphereMap (e : Space3 ≃ₗᵢ[ℝ] Space3) (n : Angle) : Angle :=
  ⟨e n.val, mem_sphere_zero_iff_norm.mpr (e.norm_map n.val ▸
    mem_sphere_zero_iff_norm.mp n.property)⟩

private theorem angularSphereMap_measurePreserving (e : Space3 ≃ₗᵢ[ℝ] Space3) :
    MeasurePreserving (angularSphereMap e) solid solid := by
  have hm : Measurable (angularSphereMap e) :=
    (e.continuous.measurable.comp measurable_subtype_coe).subtype_mk
  refine ⟨hm, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply hm hS]
  unfold solid
  rw [Measure.toSphere_apply' _ (hm hS), Measure.toSphere_apply' _ hS]
  congr 1
  have hcone : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (angularSphereMap e ⁻¹' S)) =
      e ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' S)) := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨r, hr, e n.val, ⟨angularSphereMap e n, hn, rfl⟩, (e.map_smul r n.val).symm⟩
    · rintro ⟨r, hr, _, ⟨n, hn, rfl⟩, hx⟩
      let m := angularSphereMap e.symm n
      have hmn : angularSphereMap e m = n := Subtype.ext (e.apply_symm_apply n.val)
      have hmS : m ∈ angularSphereMap e ⁻¹' S := by simpa only [Set.mem_preimage, hmn] using hn
      exact ⟨r, hr, m.val, ⟨m, hmS, rfl⟩,
        e.injective (by rw [e.map_smul]; exact (congrArg (r • ·) (congrArg Subtype.val hmn)).trans hx)⟩
  rw [hcone]
  exact MeasurePreserving.measure_preimage_equiv (f := e.toMeasurableEquiv) e.measurePreserving _

private def angularRestriction (f : Function3) (hf : Continuous f) : C(Angle, ℝ) :=
  ⟨fun n => f n.val, hf.comp continuous_subtype_val⟩

private theorem angularRestriction_injective_toLp {f g : C(Angle, ℝ)}
    (h : ContinuousMap.toLp 2 solid ℝ f = ContinuousMap.toLp 2 solid ℝ g) : f = g := by
  have hae : (f : Angle → ℝ) =ᵐ[solid] g :=
    (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) solid f).symm.trans
      (h ▸ ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) solid g)
  exact ContinuousMap.coe_injective (Measure.eq_of_ae_eq hae f.continuous g.continuous)

private theorem angularHomogeneous_eq_of_sphere {l : ℕ} {f g : Function3}
    (hf : ∀ (a : ℝ) p, f (a • p) = a ^ l * f p)
    (hg : ∀ (a : ℝ) p, g (a • p) = a ^ l * g p)
    (hs : ∀ n : Angle, f n.val = g n.val) (p : Space3) : f p = g p := by
  by_cases hp : p = 0
  · let n : Angle := ⟨axis 0, mem_sphere_zero_iff_norm.mpr (by simp [axis])⟩
    rw [hp, ← zero_smul ℝ n.val, hf, hg, hs n]
  · let n : Angle := ⟨‖p‖⁻¹ • p, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)])⟩
    have he : p = ‖p‖ • n.val := by
      rw [show n.val = ‖p‖⁻¹ • p by rfl, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp), one_smul]
    conv_lhs => rw [he, hf]
    conv_rhs => rw [he, hg]
    rw [hs n]

private theorem angularCanonical_span {l : ℕ} {f : Function3}
    (hf : ContDiff ℝ 2 f) (h0 : grad2 f = 0)
    (hl : ∀ (a : ℝ) p, f (a • p) = a ^ l * f p) :
    ∃ v : Fin (2*l+1) → ℝ, ∀ p, f p = ∑ j, v j * modes.Y l j p := by
  let T : C(Angle, ℝ) →L[ℝ] Lp ℝ 2 solid := ContinuousMap.toLp 2 solid ℝ
  let F := angularRestriction f hf.continuous
  let B := solidHarmonicHilbertBasis
  let v : Fin (2*l+1) → ℝ := fun j => B.repr (T F) ⟨l,j⟩
  let G : C(Angle, ℝ) := ∑ j : Fin (2*l+1), v j • solidHarmonic ⟨l,j⟩
  have hLp : T F = T G := by
    apply B.repr.injective
    apply lp.ext
    funext i
    have hG :
        T G = ∑ j, v j • B ⟨l,j⟩ := by
      simp only [G, map_sum, map_smul, B, solidHarmonicHilbertBasis_apply, T, solidHarmonicLp]
    rw [hG, map_sum]
    obtain ⟨k, i⟩ := i
    have hsum : (∑ j, B.repr (v j • B ⟨l,j⟩)) ⟨k,i⟩ =
        ∑ j, v j * (if (⟨l,j⟩ : SolidHarmonicIndex) = ⟨k,i⟩ then 1 else 0) := by
      simp only [lp.coeFn_sum, Finset.sum_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, B.repr_self, lp.single_apply, Pi.single_apply, eq_comm]
    rw [hsum]
    by_cases hk : k = l
    · subst k
      simp [v]
    · have hz : B.repr (T F) ⟨k,i⟩ = 0 := by
        rw [B.repr_apply_apply]
        change ⟪solidHarmonicHilbertBasis ⟨k,i⟩, T F⟫_ℝ = 0
        rw [solidHarmonicHilbertBasis_apply]
        change ⟪T (solidHarmonic ⟨k,i⟩), T F⟫_ℝ = 0
        rw [solid_inner_toLp]
        simp only [solidHarmonic_apply, F, angularRestriction, ContinuousMap.coe_mk]
        exact solid_orthogonal (modes.smooth k i 2) hf (modes.harmonic k i) h0
          (modes.homogeneous k i) hl hk
      rw [hz]
      exact (Finset.sum_eq_zero fun j _ => by
        have hne : (⟨l,j⟩ : SolidHarmonicIndex) ≠ ⟨k,i⟩ :=
          fun h => hk ((congrArg Sigma.fst h).symm)
        simp [hne]).symm
  have hmap := angularRestriction_injective_toLp hLp
  refine ⟨v, angularHomogeneous_eq_of_sphere hl (fun a p => ?_) (fun n => ?_)⟩
  · simp only [modes.homogeneous, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simpa only [F, G, angularRestriction, ContinuousMap.coe_mk, ContinuousMap.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, solidHarmonic_apply] using
      congrArg (fun C : C(Angle, ℝ) => C n) hmap

private theorem angularIntegrable_pair {f g : Function3}
    (hf : Continuous f) (hg : Continuous g) :
    Integrable (fun n : Angle => f n.val * g n.val) solid :=
  ((hf.comp continuous_subtype_val).mul (hg.comp continuous_subtype_val)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem angularPairing_sum {l : ℕ} (H : Harmonics) (v : Fin (2*l+1) → ℝ)
    (j : Fin (2*l+1)) :
    (∫ n : Angle, (∑ k, v k * H.Y l k n.val) * H.Y l j n.val ∂solid) = v j := by
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, H.orthogonal]
    simp [Fin.val_inj]
  · intro k _
    exact (angularIntegrable_pair (H.smooth l k 0).continuous
      (H.smooth l j 0).continuous).const_mul _

private theorem angularPairing_eq {l : ℕ} (H : Harmonics) {f : Function3}
    {v : Fin (2*l+1) → ℝ} (h : ∀ p, f p = ∑ j, v j * H.Y l j p)
    (j : Fin (2*l+1)) :
    (∫ n : Angle, f n.val * H.Y l j n.val ∂solid) = v j := by
  simp_rw [h]
  exact angularPairing_sum H v j

private theorem angularOptical_span (H : Harmonics) {l : ℕ} {f : Function3}
    (hf : ContDiff ℝ 2 f) (h0 : grad2 f = 0)
    (hl : ∀ (a : ℝ) p, f (a • p) = a ^ l * f p) :
    ∃ v : Fin (2*l+1) → ℝ, ∀ p, f p = ∑ j, v j * H.Y l j p := by
  obtain ⟨v, hv⟩ := angularCanonical_span hf h0 hl
  choose coefficients hcoeff using fun i : Fin (2*l+1) => angularCanonical_span (H.smooth l i 2)
    (H.harmonic l i) (H.homogeneous l i)
  let A : Matrix (Fin (2*l+1)) (Fin (2*l+1)) ℝ := coefficients
  have hA (i : Fin (2*l+1)) (p : Space3) :
      H.Y l i p = ∑ j, A i j * modes.Y l j p := hcoeff i p
  have hrow (i j : Fin (2*l+1)) : (A * Aᵀ) i j = if i = j then 1 else 0 := by
    have hpair : ∀ k, (∫ n : Angle, H.Y l i n.val * modes.Y l k n.val ∂solid) = A i k :=
      angularPairing_eq modes (hA i)
    have h : (∫ n : Angle, H.Y l i n.val * H.Y l j n.val ∂solid) = (A * Aᵀ) i j := by
      simp_rw [hA j, Finset.mul_sum, mul_left_comm (H.Y l i _)]
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul, hpair, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
      · intro k _
        exact (angularIntegrable_pair (H.smooth l i 0).continuous
          (modes.smooth l k 0).continuous).const_mul _
    rw [← h, H.orthogonal]
    simp [Fin.val_inj]
  have horth : A * Aᵀ = 1 := Matrix.ext fun i j => by simpa [Matrix.one_apply] using hrow i j
  have horth' : Aᵀ * A = 1 := mul_eq_one_comm.mp horth
  refine ⟨fun j => (v ᵥ* Aᵀ) j, fun p => ?_⟩
  have hvec : (fun j => H.Y l j p) = A *ᵥ (fun k => modes.Y l k p) := funext (hA · p)
  change f p = (v ᵥ* Aᵀ) ⬝ᵥ fun j => H.Y l j p
  rw [hvec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, horth', Matrix.vecMul_one]
  exact hv p

/-- Matrix entries of the pullback on the given degree, using the literal solid-angle pairing. -/
def partnerAngularRotation (H : Harmonics) (l : ℕ) (e : Space3 ≃ₗᵢ[ℝ] Space3) :
    Matrix (Fin (2*l+1)) (Fin (2*l+1)) ℝ :=
  fun i j => ∫ n : Angle, H.Y l i (e n.val) * H.Y l j n.val ∂solid

/-- Evaluating all components at transformed momentum gives the real matrix action. -/
theorem partnerAngularRotation_read (H : Harmonics) (l : ℕ)
    (e : Space3 ≃ₗᵢ[ℝ] Space3) (i : Fin (2*l+1)) (p : Space3) :
    H.Y l i (e p) = ∑ j, partnerAngularRotation H l e i j * H.Y l j p := by
  let f : Function3 := H.Y l i ∘ e
  have hf : ContDiff ℝ 2 f := (H.smooth l i 2).comp e.toContinuousLinearEquiv.contDiff
  have h0 : grad2 f = 0 := by
    funext x
    rw [angularGrad2_comp e (H.smooth l i 2), H.harmonic]
    rfl
  have hl (a : ℝ) (x : Space3) : f (a • x) = a ^ l * f x := by
    simp [f, e.map_smul, H.homogeneous]
  obtain ⟨v, hv⟩ := angularOptical_span H hf h0 hl
  have hpair (j : Fin (2*l+1)) : partnerAngularRotation H l e i j = v j :=
    angularPairing_eq H hv j
  change f p = _
  simpa only [hpair] using hv p

/-- Row orthogonality for the exact optical rotation. -/
theorem partnerAngularRotation_mul_transpose (H : Harmonics) (l : ℕ)
    (e : Space3 ≃ₗᵢ[ℝ] Space3) :
    partnerAngularRotation H l e * (partnerAngularRotation H l e)ᵀ = 1 := by
  let R := partnerAngularRotation H l e
  ext i j
  have h : (∫ n : Angle, H.Y l i (e n.val) * H.Y l j (e n.val) ∂solid) = (R * Rᵀ) i j := by
    have hread : (fun n : Angle => H.Y l i (e n.val) * H.Y l j (e n.val)) =
        fun n => H.Y l i (e n.val) * ∑ k, R j k * H.Y l k n.val := by
      funext n
      rw [partnerAngularRotation_read H l e j]
    rw [hread]
    have hi : Continuous (H.Y l i ∘ e) := (H.smooth l i 0).continuous.comp e.continuous
    simp_rw [Finset.mul_sum, mul_left_comm (H.Y l i (e _))]
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul, Matrix.mul_apply, Matrix.transpose_apply, R,
        partnerAngularRotation, mul_comm]
    · intro k _
      exact (angularIntegrable_pair hi (H.smooth l k 0).continuous).const_mul _
  change (R * Rᵀ) i j = _
  rw [← h]
  let W (n : Angle) := H.Y l i n.val * H.Y l j n.val
  change (∫ n : Angle, W (angularSphereMap e n) ∂solid) = _
  have hMP := angularSphereMap_measurePreserving e
  have hW : Integrable W solid :=
    angularIntegrable_pair (H.smooth l i 0).continuous (H.smooth l j 0).continuous
  have hm : AEStronglyMeasurable W (Measure.map (angularSphereMap e) solid) := by
    rw [hMP.map_eq]
    exact hW.aestronglyMeasurable
  rw [← integral_map hMP.measurable.aemeasurable hm, hMP.map_eq]
  simp [W, H.orthogonal, Matrix.one_apply, Fin.val_inj]

/-- Column orthogonality uses the same square component matrix. -/
theorem partnerAngularRotation_transpose_mul (H : Harmonics) (l : ℕ)
    (e : Space3 ≃ₗᵢ[ℝ] Space3) :
    (partnerAngularRotation H l e)ᵀ * partnerAngularRotation H l e = 1 :=
  mul_eq_one_comm.mp (partnerAngularRotation_mul_transpose H l e)

theorem partnerAngularRotation_identity (H : Harmonics) (l : ℕ) :
    partnerAngularRotation H l (LinearIsometryEquiv.refl ℝ Space3) = 1 := by
  ext i j
  simp [partnerAngularRotation, H.orthogonal, Matrix.one_apply, Fin.val_inj]

/-- Matrix composition follows the Cartesian order of the two momentum maps. -/
theorem partnerAngularRotation_trans (H : Harmonics) (l : ℕ)
    (e f : Space3 ≃ₗᵢ[ℝ] Space3) :
    partnerAngularRotation H l (e.trans f) =
      partnerAngularRotation H l f * partnerAngularRotation H l e := by
  let R := partnerAngularRotation H l f
  let S := partnerAngularRotation H l e
  have hread (i : Fin (2*l+1)) (p : Space3) :
      H.Y l i ((e.trans f) p) = ∑ j, (R * S) i j * H.Y l j p := by
    change H.Y l i (f (e p)) = _
    rw [partnerAngularRotation_read H l f]
    simp_rw [partnerAngularRotation_read H l e, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rfl
  ext i j
  exact angularPairing_eq H (hread i) j

/-- The Cartesian convention is the same momentum action as in the sign-port packet. -/
def partnerAngularSpatial (R : Mat3) (hR : Rᵀ * R = 1) : Space3 ≃ₗᵢ[ℝ] Space3 := by
  let F := Matrix.toEuclideanLin R
  have hnorm (p : Space3) : ‖F p‖ = ‖p‖ := by
    change ‖WithLp.toLp 2 (R *ᵥ fun j => p j)‖ = ‖p‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [pow_two]
    let v : Fin 3 → ℝ := fun j => p j
    change (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = v ⬝ᵥ v
    calc
      _ = (v ᵥ* Rᵀ) ⬝ᵥ (R *ᵥ v) := by rw [Matrix.vecMul_transpose]
      _ = _ := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hR, Matrix.vecMul_one]
  have hi : Function.Injective F := by
    intro p q h
    have hz := hnorm (p - q)
    rw [map_sub, h, sub_self, norm_zero] at hz
    exact sub_eq_zero.mp (norm_eq_zero.mp hz.symm)
  exact { LinearEquiv.ofInjectiveEndo F hi with norm_map' := hnorm }

theorem partnerAngularSpatial_apply (R : Mat3) (hR : Rᵀ * R = 1) (p : Space3) :
    partnerAngularSpatial R hR p = WithLp.toLp 2 (R *ᵥ fun j => p j) := rfl

section ScalarPorts

variable {s : IdleLaw.Setting} {pairs : ℕ} (L : Layout s pairs)

private def angularPortRadial (c : Constants) (d : Mesh s) (slot : ℤ)
    (l line : ℕ) (ρ : ℝ) : ℂ :=
  (c.length ^ (3/2 : ℝ) : ℝ) * port d line slot ρ *
    ((ρ⁻¹ * c.length)^l : ℝ) / (ρ : ℂ)

private theorem angularScalarWave_factor (c : Constants) (H : Harmonics) (d : Mesh s)
    (slot : ℤ) (l line : ℕ) (i : Fin (2*l+1)) (p : Space3) :
    IdleLaw.wave c H d (scalarMode l i, line) slot p sc =
      angularPortRadial c d slot l line ‖c.length • p‖ * (H.Y l i p : ℂ) := by
  have hscalar (k : Space3) : angularFiber H (scalarMode l i) k sc = H.Y l i k := by
    unfold angularFiber
    rw [ite_eq_left (show (scalarMode l i).type = .scalar from rfl)]
    rfl
  simp only [IdleLaw.wave, dilate, mode, hscalar, smul_smul, H.homogeneous,
    Complex.ofReal_mul, angularPortRadial]
  ring

/-- Pointwise action on the original scalar wave at any individual frequency line. -/
theorem partnerAngularScalarWave_read (c : Constants) (H : Harmonics) (d : Mesh s)
    (slot : ℤ) (l line : ℕ) (e : Space3 ≃ₗᵢ[ℝ] Space3) (i : Fin (2*l+1)) (p : Space3) :
    IdleLaw.wave c H d (scalarMode l i, line) slot (e p) sc =
      ∑ j, (partnerAngularRotation H l e i j : ℂ) *
        IdleLaw.wave c H d (scalarMode l j, line) slot p sc := by
  simp_rw [angularScalarWave_factor c H d slot l line]
  rw [norm_smul, e.norm_map, ← norm_smul, partnerAngularRotation_read H l e i,
    Complex.ofReal_sum, Finset.mul_sum]
  simp only [Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Basis tensor wave at the two ordered scalar angular ports. -/
def partnerAngularPairWave (c : Constants) (H : Harmonics) (d : Mesh s) (slot : ℤ)
    (l : ℕ) (i j : Fin (2*l+1)) (p q : Space3) : ℂ :=
  IdleLaw.wave c H d (scalarMode l i, L.angularLines 0) slot p sc *
    IdleLaw.wave c H d (scalarMode l j, L.angularLines 1) slot q sc

/-- The tensor action on the literal equal-degree pair has the product of the two entries. -/
theorem partnerAngularPairWave_read (c : Constants) (H : Harmonics) (d : Mesh s)
    (slot : ℤ) (l : ℕ) (e : Space3 ≃ₗᵢ[ℝ] Space3) (i j : Fin (2*l+1)) (p q : Space3) :
    partnerAngularPairWave L c H d slot l i j (e p) (e q) =
      ∑ a, ∑ b, (partnerAngularRotation H l e i a : ℂ) *
        (partnerAngularRotation H l e j b : ℂ) *
        partnerAngularPairWave L c H d slot l a b p q := by
  unfold partnerAngularPairWave
  rw [partnerAngularScalarWave_read c H d slot l _ e i,
    partnerAngularScalarWave_read c H d slot l _ e j, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end ScalarPorts

/-- The normalized diagonal contraction of two copies of a real angular representation. -/
def partnerSpinZeroWeight (l : ℕ) : ℂ := (Real.sqrt (2*l+1 : ℝ) : ℂ)⁻¹

def partnerSpinZeroCoefficient (l : ℕ) (i j : Fin (2*l+1)) : ℂ :=
  if i = j then partnerSpinZeroWeight l else 0

private theorem partnerSpinZeroWeight_norm_sq (l : ℕ) :
    ‖partnerSpinZeroWeight l‖ ^ 2 = (2*l+1 : ℝ)⁻¹ := by
  rw [partnerSpinZeroWeight, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by positivity)]

private theorem partnerSpinZeroWeight_ne_zero (l : ℕ) : partnerSpinZeroWeight l ≠ 0 := by
  intro h
  have hs := partnerSpinZeroWeight_norm_sq l
  exact (ne_of_gt (show 0 < (2*l+1 : ℝ) by positivity))
    (by simpa [h] using hs.symm)

theorem partnerSpinZeroCoefficient_normalized (l : ℕ) :
    (∑ i, ∑ j, ‖partnerSpinZeroCoefficient l i j‖ ^ 2) = 1 := by
  have hrow (i : Fin (2*l+1)) :
      (∑ j, ‖partnerSpinZeroCoefficient l i j‖ ^ 2) = (2*l+1 : ℝ)⁻¹ := by
    rw [Finset.sum_eq_single i]
    · simp [partnerSpinZeroCoefficient, partnerSpinZeroWeight_norm_sq]
    · intro j _ hj
      simp [partnerSpinZeroCoefficient, Ne.symm hj]
    · simp
  simp_rw [hrow]
  simp [Finset.sum_const, nsmul_eq_mul, ne_of_gt (show 0 < (2*l+1 : ℝ) by positivity)]

private theorem angularRotation_column_sum (H : Harmonics) (l : ℕ)
    (e : Space3 ≃ₗᵢ[ℝ] Space3) (a b : Fin (2*l+1)) :
    (∑ i, (partnerAngularRotation H l e i a : ℂ) *
      (partnerAngularRotation H l e i b : ℂ)) = if a = b then 1 else 0 := by
  have h := congrArg (fun R : Matrix (Fin (2*l+1)) (Fin (2*l+1)) ℝ => (R a b : ℂ))
    (partnerAngularRotation_transpose_mul H l e)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] using h

/-- Exact coefficient intertwining for the trivial representation. -/
theorem partnerSpinZeroCoefficient_fixed (H : Harmonics) (l : ℕ)
    (e : Space3 ≃ₗᵢ[ℝ] Space3) (a b : Fin (2*l+1)) :
    (∑ i, ∑ j, partnerSpinZeroCoefficient l i j * (partnerAngularRotation H l e i a : ℂ) *
        (partnerAngularRotation H l e j b : ℂ)) = partnerSpinZeroCoefficient l a b := by
  let R := partnerAngularRotation H l e
  have hrow (i : Fin (2*l+1)) :
      (∑ j, partnerSpinZeroCoefficient l i j * (R i a : ℂ) * (R j b : ℂ)) =
        partnerSpinZeroWeight l * ((R i a : ℂ) * (R i b : ℂ)) := by
    rw [Finset.sum_eq_single i]
    · simp [partnerSpinZeroCoefficient, mul_assoc]
    · intro j _ hj
      simp [partnerSpinZeroCoefficient, Ne.symm hj]
    · simp
  change (∑ i, ∑ j, partnerSpinZeroCoefficient l i j * (R i a : ℂ) * (R j b : ℂ)) = _
  simp_rw [hrow]
  rw [← Finset.mul_sum, angularRotation_column_sum]
  by_cases hab : a = b <;> simp [partnerSpinZeroCoefficient, hab]

section SpinZeroPorts

variable {s : IdleLaw.Setting} {pairs : ℕ} (L : Layout s pairs)

/-- The normalized spin-zero contraction of the actual ordered scalar waves. -/
def partnerSpinZeroWave (c : Constants) (H : Harmonics) (d : Mesh s) (slot : ℤ)
    (l : ℕ) (p q : Space3) : ℂ :=
  ∑ i, partnerSpinZeroWeight l * partnerAngularPairWave L c H d slot l i i p q

/-- The ordered scalar spin-zero wave is fixed under the same orthogonal map in both ports. -/
theorem partnerSpinZeroWave_fixed (c : Constants) (H : Harmonics) (d : Mesh s)
    (slot : ℤ) (l : ℕ) (e : Space3 ≃ₗᵢ[ℝ] Space3) (p q : Space3) :
    partnerSpinZeroWave L c H d slot l (e p) (e q) =
      partnerSpinZeroWave L c H d slot l p q := by
  let R := partnerAngularRotation H l e
  let W := fun a b => partnerAngularPairWave L c H d slot l a b p q
  have hinner (a b : Fin (2*l+1)) :
      (∑ i, partnerSpinZeroWeight l * ((R i a : ℂ) * (R i b : ℂ) * W a b)) =
        (if a = b then partnerSpinZeroWeight l else 0) * W a b := by
    simp_rw [← mul_assoc, mul_assoc (partnerSpinZeroWeight l) (R _ a : ℂ)]
    rw [← Finset.sum_mul, ← Finset.mul_sum, angularRotation_column_sum]
    by_cases hab : a = b <;> simp [hab]
  unfold partnerSpinZeroWave
  simp_rw [partnerAngularPairWave_read L c H d slot l e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  change (∑ b, ∑ i, partnerSpinZeroWeight l * ((R i a : ℂ) * (R i b : ℂ) * W a b)) =
    partnerSpinZeroWeight l * W a a
  simp_rw [hinner, ite_mul, zero_mul]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- The two-particle occupation uses the actual, ordered angular lines. -/
def partnerAngularWord (l : ℕ) (i j : Fin (2*l+1)) : IdleLaw.Word :=
  Finsupp.single (scalarMode l i, L.angularLines 0) 1 +
    Finsupp.single (scalarMode l j, L.angularLines 1) 1

theorem partnerAngularWord_mem {l : ℕ} (hl : l ∈ Finset.Icc (2 * Jp s) (4 * Jp s))
    (i j : Fin (2*l+1)) : L.angularWord (partnerAngularWord L l i j) :=
  ⟨l, hl, i, j, rfl⟩

private theorem angularScalarMode_injective (l : ℕ) :
    Function.Injective (scalarMode l) := by
  intro i j h
  exact Fin.ext (congrArg (fun m : ModeIndex => m.component.val) h)

theorem partnerAngularWord_injective (l : ℕ) (hL : L.angularLines 0 ≠ L.angularLines 1) :
    Function.Injective (fun a : Fin (2*l+1) × Fin (2*l+1) =>
      partnerAngularWord L l a.1 a.2) := by
  intro a b hab
  have h₀ := congrArg (fun ν : IdleLaw.Word => ν (scalarMode l a.1, L.angularLines 0)) hab
  have h₁ := congrArg (fun ν : IdleLaw.Word => ν (scalarMode l a.2, L.angularLines 1)) hab
  apply Prod.ext
  · by_contra h
    simp [partnerAngularWord, hL, (angularScalarMode_injective l).ne h] at h₀
  · by_contra h
    simp [partnerAngularWord, hL.symm, (angularScalarMode_injective l).ne h] at h₁

/-- Put the spin-zero coefficients on the actual angular occupations. -/
def partnerSpinZeroColumn (l : ℕ) : IdleLaw.Word →₀ ℂ :=
  ∑ i : Fin (2*l+1), Finsupp.single (partnerAngularWord L l i i) (partnerSpinZeroWeight l)

theorem partnerSpinZeroColumn_read (l : ℕ) (hL : L.angularLines 0 ≠ L.angularLines 1)
    (i j : Fin (2*l+1)) :
    partnerSpinZeroColumn L l (partnerAngularWord L l i j) = partnerSpinZeroCoefficient l i j := by
  have he (k : Fin (2*l+1)) :
      partnerAngularWord L l k k = partnerAngularWord L l i j ↔ k = i ∧ k = j := by
    have h := (partnerAngularWord_injective L l hL).eq_iff
      (a := (k,k)) (b := (i,j))
    simpa only [Prod.mk.injEq] using h
  by_cases hij : i = j
  · subst j
    rw [partnerSpinZeroColumn, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · simp [partnerSpinZeroCoefficient]
    · intro k _ hk
      rw [Finsupp.single_apply, ite_eq_right (fun hw => hk ((he k).mp hw).1)]
    · simp
  · have hn (k : Fin (2*l+1)) : ¬(k = i ∧ k = j) := fun h => hij (h.1.symm.trans h.2)
    simp [partnerSpinZeroColumn, partnerSpinZeroCoefficient, Finsupp.finsetSum_apply,
      he, hij, hn]

/-- The diagonal component labels embed in the actual occupation coordinates. -/
def spinZeroWordEmbedding (l : ℕ) (hL : L.angularLines 0 ≠ L.angularLines 1) :
    Fin (2*l+1) ↪ IdleLaw.Word where
  toFun i := partnerAngularWord L l i i
  inj' := by
    intro i j h
    have heq := partnerAngularWord_injective L l hL
      (a₁ := (i,i)) (a₂ := (j,j)) h
    exact congrArg Prod.fst heq

theorem partnerSpinZeroColumn_support (l : ℕ) (hL : L.angularLines 0 ≠ L.angularLines 1) :
    (partnerSpinZeroColumn L l).support = Finset.univ.map (spinZeroWordEmbedding L l hL) := by
  ext w
  rw [Finsupp.mem_support_iff, Finset.mem_map]
  constructor
  · intro hw
    by_contra! h
    apply hw
    simp [partnerSpinZeroColumn, Finsupp.finsetSum_apply,
      show ∀ i : Fin (2*l+1), partnerAngularWord L l i i ≠ w from fun i => h i (Finset.mem_univ i)]
  · rintro ⟨i, _, rfl⟩
    change partnerSpinZeroColumn L l (partnerAngularWord L l i i) ≠ 0
    rw [partnerSpinZeroColumn_read L l hL, partnerSpinZeroCoefficient, ite_eq_left rfl]
    exact partnerSpinZeroWeight_ne_zero l

theorem partnerSpinZeroColumn_angularWord {l : ℕ}
    (hl : l ∈ Finset.Icc (2 * Jp s) (4 * Jp s)) (hL : L.angularLines 0 ≠ L.angularLines 1)
    {ν : IdleLaw.Word} (hν : ν ∈ (partnerSpinZeroColumn L l).support) : L.angularWord ν := by
  rw [partnerSpinZeroColumn_support L l hL, Finset.mem_map] at hν
  obtain ⟨i, _, rfl⟩ := hν
  exact partnerAngularWord_mem L hl i i

theorem partnerSpinZeroColumn_normalized (l : ℕ) (hL : L.angularLines 0 ≠ L.angularLines 1) :
    let u := partnerSpinZeroColumn L l
    (∑ w ∈ u.support, ‖u w‖ ^ 2) = 1 := by
  dsimp only
  rw [partnerSpinZeroColumn_support L l hL, Finset.sum_map]
  have hread (i : Fin (2*l+1)) :
      ‖partnerSpinZeroColumn L l (spinZeroWordEmbedding L l hL i)‖ ^ 2 =
        (2*l+1 : ℝ)⁻¹ := by
    change ‖partnerSpinZeroColumn L l (partnerAngularWord L l i i)‖ ^ 2 = _
    rw [partnerSpinZeroColumn_read L l hL, partnerSpinZeroCoefficient, ite_eq_left rfl,
      partnerSpinZeroWeight_norm_sq]
  simp_rw [hread]
  simp [Finset.sum_const, nsmul_eq_mul, ne_of_gt (show 0 < (2*l+1 : ℝ) by positivity)]

theorem partnerAngularLowestDegree_allowed :
    2 * Jp s ∈ Finset.Icc (2 * Jp s) (4 * Jp s) := by
  exact Finset.mem_Icc.mpr ⟨le_rfl, Nat.mul_le_mul_right _ (by decide)⟩

theorem partnerAngularLines_distinct (g : PartnerPortIntegers s)
    {code : ℕ} (hp : 0 < pairs) (hc : code < (codeBase s) ^ pairs) :
    (partnerPortLayout g hp hc).angularLines 0 ≠ (partnerPortLayout g hp hc).angularLines 1 := by
  have hb := g.band_pos
  change 2 * g.band ≠ 4 * g.band
  omega

/-- An explicit normalized spin-zero column in the prescribed degree interval of the concrete layout. -/
theorem partnerConcreteSpinZeroColumn (g : PartnerPortIntegers s)
    {code : ℕ} (hp : 0 < pairs) (hc : code < (codeBase s) ^ pairs) :
    let P := partnerPortLayout g hp hc
    let u := partnerSpinZeroColumn P (2 * Jp s)
    (∀ ν ∈ u.support, P.angularWord ν) ∧ (∑ ν ∈ u.support, ‖u ν‖ ^ 2) = 1 := by
  have hL := partnerAngularLines_distinct g hp hc
  exact ⟨fun _ hν => partnerSpinZeroColumn_angularWord _ partnerAngularLowestDegree_allowed hL hν,
    partnerSpinZeroColumn_normalized _ _ hL⟩

end SpinZeroPorts

end QG.Scalar.Microscopic
