import QG.Scalar.Geometry.Spacetime.SmoothLocalFlow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed

/-! The quadratic Gaussian width in the original grazing packet expansion. -/

noncomputable section
open Filter Matrix Metric Set
open scoped Matrix ContDiff Topology Matrix.Norms.Elementwise

set_option maxHeartbeats 850000

namespace QG.Scalar.Laboratory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def gaussianSymmetricPart (Z : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((2 : ℂ)⁻¹) • (Z + Zᵀ)

omit [Fintype ι] [DecidableEq ι] in
private theorem gaussianSymmetricPart_transpose (Z : Matrix ι ι ℂ) :
    (gaussianSymmetricPart Z)ᵀ = gaussianSymmetricPart Z := by
  simp [gaussianSymmetricPart, add_comm]

omit [Fintype ι] [DecidableEq ι] in
private theorem gaussianSymmetricPart_eq {Z : Matrix ι ι ℂ} (hZ : Zᵀ = Z) :
    gaussianSymmetricPart Z = Z := by
  ext i j
  simp [gaussianSymmetricPart, hZ]
  ring

/-- Coefficient of the quadratic term after removing the Gaussian factor
from the Weyl ordered quadratic Hamiltonian. -/
def grazingGaussianRate (A B C Z : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  -(A + B * Z + Z * Bᵀ + Z * C * Z)

omit [DecidableEq ι] in
private theorem grazingGaussianRate_transpose {A B C Z : Matrix ι ι ℂ}
    (hA : Aᵀ = A) (hC : Cᵀ = C) (hZ : Zᵀ = Z) :
    (grazingGaussianRate A B C Z)ᵀ = grazingGaussianRate A B C Z := by
  simp [grazingGaussianRate, transpose_mul, hA, hC, hZ, mul_assoc, add_assoc, add_left_comm, add_comm]

/-- Imaginary part of the complex symmetric Gaussian width, evaluated on
the original real Euclidean envelope variable. -/
def grazingGaussianImag (Z : Matrix ι ι ℂ) (v : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i, ∑ j, v i * (Z i j).im * v j

private theorem grazingGaussianImag_initial (v : EuclideanSpace ℝ ι) :
    grazingGaussianImag (Complex.I • (1 : Matrix ι ι ℂ)) v = ‖v‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,grazingGaussianImag]
  apply Finset.sum_congr rfl
  intro i _
  have h (j : ι) : v i * ((Complex.I • (1 : Matrix ι ι ℂ)) i j).im * v j =
      if j = i then v i ^ 2 else 0 := by
    by_cases hj : j = i
    · subst j
      simp [pow_two]
    · simp [hj,Ne.symm hj]
  rw [Finset.sum_congr rfl (fun j _ => h j),Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ i)]
  simp [Real.norm_eq_abs,sq_abs]

omit [DecidableEq ι] in
private theorem grazingGaussianImag_smul (Z : Matrix ι ι ℂ) (a : ℝ)
    (v : EuclideanSpace ℝ ι) : grazingGaussianImag Z (a • v) = a^2 * grazingGaussianImag Z v := by
  simp only [grazingGaussianImag, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private def gaussianEntry (i j : ι) : Matrix ι ι ℂ →L[ℝ] ℂ :=
  ({ toFun := fun M => M i j
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Matrix ι ι ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap

/-- A smooth quadratic Hamiltonian germ has a smooth symmetric complex
width on one signed time interval. Its imaginary quadratic form dominates
half the real Euclidean norm squared throughout that interval. The
initial width is exactly `iI`, as used in the physical packet. -/
theorem exists_grazingGaussianWidth {J : Set ℝ} (hJ : IsOpen J) (h0 : (0 : ℝ) ∈ J)
    {A B C : ℝ → Matrix ι ι ℂ}
    (hA : ContDiffOn ℝ ∞ A J) (hB : ContDiffOn ℝ ∞ B J) (hC : ContDiffOn ℝ ∞ C J)
    (hAs : ∀ t ∈ J, (A t)ᵀ = A t) (hCs : ∀ t ∈ J, (C t)ᵀ = C t) :
    ∃ T > 0, Ioo (-T) T ⊆ J ∧ ∃ Z : ℝ → Matrix ι ι ℂ,
      Z 0 = Complex.I • 1 ∧ ContDiffOn ℝ ∞ Z (Ioo (-T) T) ∧
      ∀ t ∈ Ioo (-T) T, (Z t)ᵀ = Z t ∧
        HasDerivAt Z (grazingGaussianRate (A t) (B t) (C t) (Z t)) t ∧
        ∀ v, (1/2 : ℝ) * ‖v‖^2 ≤ grazingGaussianImag (Z t) v := by
  let E := ℝ × Matrix ι ι ℂ
  let U : Set E := J ×ˢ univ
  let z₀ : Matrix ι ι ℂ := Complex.I • 1
  let f (p : E) : E :=
    (1,grazingGaussianRate (A p.1) (B p.1) (C p.1) (gaussianSymmetricPart p.2))
  have hSmooth : ContDiffOn ℝ ∞ f U := by
    apply contDiffOn_const.prodMk
    have hA' (i j : ι) : ContDiffOn ℝ ∞ (fun p : E => A p.1 i j) U :=
      (gaussianEntry i j).contDiff.comp_contDiffOn (hA.comp contDiffOn_fst fun p hp => hp.1)
    have hB' (i j : ι) : ContDiffOn ℝ ∞ (fun p : E => B p.1 i j) U :=
      (gaussianEntry i j).contDiff.comp_contDiffOn (hB.comp contDiffOn_fst fun p hp => hp.1)
    have hC' (i j : ι) : ContDiffOn ℝ ∞ (fun p : E => C p.1 i j) U :=
      (gaussianEntry i j).contDiff.comp_contDiffOn (hC.comp contDiffOn_fst fun p hp => hp.1)
    have hZ' (i j : ι) : ContDiffOn ℝ ∞ (fun p : E => gaussianSymmetricPart p.2 i j) U := by
      change ContDiffOn ℝ ∞ (fun p : E => (2 : ℂ)⁻¹ * (p.2 i j + p.2 j i)) U
      exact contDiffOn_const.mul (((gaussianEntry i j).contDiff.comp_contDiffOn contDiffOn_snd).add
        ((gaussianEntry j i).contDiff.comp_contDiffOn contDiffOn_snd))
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    simp only [grazingGaussianRate, Matrix.neg_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.transpose_apply]
    exact (((hA' i j).add (ContDiffOn.sum fun k _ => (hB' i k).mul (hZ' k j))).add
      (ContDiffOn.sum fun k _ => (hZ' i k).mul (hB' j k))).add
      (ContDiffOn.sum fun k _ => (ContDiffOn.sum fun l _ => (hZ' i l).mul (hC' l k)).mul
        (hZ' k j)) |>.neg
  obtain ⟨r,hr,Φ,hΦ,hInit,hFlow⟩ := QG.Scalar.Geometry.exists_smooth_local_flow
    (hJ.prod isOpen_univ) hSmooth (show ((0,z₀) : E) ∈ U from ⟨h0,mem_univ _⟩)
  let x₀ : E := (0,z₀)
  let Z (t : ℝ) : Matrix ι ι ℂ := (Φ (x₀,t)).2
  have hStart : x₀ ∈ ball x₀ r := mem_ball_self hr
  have hr₀ : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr,hr⟩
  have hZ₀ : Z 0 = z₀ := congrArg Prod.snd (hInit x₀ hStart)
  have hProjection : ∀ t ∈ Ioo (-r) r, (Φ (x₀,t)).1 = t := by
    intro t ht
    let k : ℝ → ℝ := (fun u => (Φ (x₀,u)).1) - id
    have hk u (hu : u ∈ Ioo (-r) r) : HasDerivAt k 0 u := by
      simpa only [k,f,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply,one_smul,ContinuousLinearMap.coe_fst',sub_self] using
        ((hFlow _ hStart u hu).2.hasFDerivAt.fst.hasDerivAt).sub (hasDerivAt_id u)
    have hId := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-r) r).isPreconnected
      (fun u hu => (hk u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hk u hu).deriv) ht hr₀
    have hZero : k 0 = 0 := by simp [k,Pi.sub_apply,hInit x₀ hStart,x₀]
    exact sub_eq_zero.mp (hId.trans hZero)
  have hTime : Ioo (-r) r ⊆ J := by
    intro t ht
    have hUse := (hFlow x₀ hStart t ht).1.1
    exact hProjection t ht ▸ hUse
  have hRaw t (ht : t ∈ Ioo (-r) r) : HasDerivAt Z
      (grazingGaussianRate (A t) (B t) (C t) (gaussianSymmetricPart (Z t))) t := by
    let sndMap : E →L[ℝ] Matrix ι ι ℂ := ContinuousLinearMap.snd ℝ ℝ (Matrix ι ι ℂ)
    have h := sndMap.hasFDerivAt.comp_hasDerivAt t (hFlow x₀ hStart t ht).2
    change HasDerivAt Z
      (grazingGaussianRate (A (Φ (x₀,t)).1) (B (Φ (x₀,t)).1) (C (Φ (x₀,t)).1)
        (gaussianSymmetricPart (Z t))) t at h
    rwa [hProjection t ht] at h

  have hSym t (ht : t ∈ Ioo (-r) r) : (Z t)ᵀ = Z t := by
    ext i j
    let k : ℝ → ℂ := (fun u => Z u j i) - (fun u => Z u i j)
    have hk u (hu : u ∈ Ioo (-r) r) : HasDerivAt k 0 u := by
      let R := grazingGaussianRate (A u) (B u) (C u) (gaussianSymmetricPart (Z u))
      have hR : R j i = R i j := congrFun (congrFun
        (grazingGaussianRate_transpose (hAs u (hTime hu)) (hCs u (hTime hu))
          (gaussianSymmetricPart_transpose (Z u))) i) j
      have hji : HasDerivAt (fun u => Z u j i) (R j i) u :=
        (gaussianEntry j i).hasFDerivAt.comp_hasDerivAt u (hRaw u hu)
      have hij : HasDerivAt (fun u => Z u i j) (R i j) u :=
        (gaussianEntry i j).hasFDerivAt.comp_hasDerivAt u (hRaw u hu)
      simpa only [k,hR,sub_self] using hji.sub hij
    have hId := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-r) r).isPreconnected
      (fun u hu => (hk u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hk u hu).deriv) ht hr₀
    have hZero : k 0 = 0 := by simp [k,Pi.sub_apply,hZ₀,z₀,Matrix.one_apply,eq_comm]
    exact sub_eq_zero.mp (hId.trans hZero)
  have hDiff : ContDiffOn ℝ ∞ Z (Ioo (-r) r) :=
    (hΦ.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ ht => ⟨hStart,ht⟩)).snd
  let Q (p : EuclideanSpace ℝ ι × ℝ) := grazingGaussianImag (Z p.2) p.1
  have hQ : ContinuousOn Q (univ ×ˢ Ioo (-r) r) := by
    unfold Q grazingGaussianImag
    apply continuousOn_finsetSum _
    intro i _
    apply continuousOn_finsetSum _
    intro j _
    have hZi : ContinuousOn (fun p : EuclideanSpace ℝ ι × ℝ => (Z p.2 i j).im)
        (univ ×ˢ Ioo (-r) r) := by
      have hEval : Continuous (fun z : Matrix ι ι ℂ => (z i j).im) :=
        Complex.continuous_im.comp ((continuous_apply j).comp (continuous_apply i))
      exact hEval.comp_continuousOn
        (hDiff.continuousOn.comp continuous_snd.continuousOn fun _ hp => hp.2)
    exact ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).comp continuous_fst).continuousOn.mul hZi |>.mul
      (((PiLp.continuous_apply 2 (fun _ : ι => ℝ) j).comp continuous_fst).continuousOn)
  let W := (univ ×ˢ Ioo (-r) r) ∩ Q ⁻¹' Ioi (1/2 : ℝ)
  have hW : IsOpen W := hQ.isOpen_inter_preimage (isOpen_univ.prod isOpen_Ioo) isOpen_Ioi
  have hW0 : sphere (0 : EuclideanSpace ℝ ι) 1 ×ˢ ({0} : Set ℝ) ⊆ W := by
    rintro ⟨v,t⟩ ⟨hv,ht⟩
    change t = 0 at ht
    subst t
    have hv' := mem_sphere_zero_iff_norm.mp hv
    refine ⟨⟨mem_univ _,hr₀⟩,?_⟩
    change (1/2 : ℝ) < grazingGaussianImag (Z 0) v
    rw [hZ₀,show z₀ = Complex.I • 1 from rfl,grazingGaussianImag_initial,hv']
    norm_num
  obtain ⟨U₁,V,_,hV,hS,hV0,hRect⟩ := generalized_tube_lemma
    (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1) isCompact_singleton hW hW0
  obtain ⟨ε,hε,hεV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hV0 rfl))
  let T := min r ε
  have hT : 0 < T := lt_min hr hε
  have hTr : Ioo (-T) T ⊆ Ioo (-r) r :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  refine ⟨T,hT,hTr.trans hTime,Z,hZ₀,hDiff.mono hTr,fun t ht =>
    ⟨hSym _ (hTr ht),?_,?_⟩⟩
  · simpa only [gaussianSymmetricPart_eq (hSym _ (hTr ht))] using hRaw t (hTr ht)
  · intro v
    by_cases hv : v = 0
    · simp [hv,grazingGaussianImag]
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u := ‖v‖⁻¹ • v
    have hu : u ∈ sphere (0 : EuclideanSpace ℝ ι) 1 := by
      rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hvn.le)]
      exact inv_mul_cancel₀ hvn.ne'
    have htε : t ∈ ball (0 : ℝ) ε := by
      rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
      exact ⟨(neg_le_neg (min_le_right _ _)).trans_lt ht.1,ht.2.trans_le (min_le_right _ _)⟩
    have hInside : (u,t) ∈ U₁ ×ˢ V := ⟨hS hu,hεV htε⟩
    have hAbove : (u,t) ∈ Q ⁻¹' Ioi (1/2 : ℝ) := (hRect hInside).2
    have hLower : (1/2 : ℝ) < grazingGaussianImag (Z t) u := hAbove
    have hScale : ‖v‖ • u = v := by rw [smul_smul,mul_inv_cancel₀ hvn.ne',one_smul]
    have h := mul_le_mul_of_nonneg_right hLower.le (sq_nonneg ‖v‖)
    rwa [mul_comm (grazingGaussianImag (Z t) u),← grazingGaussianImag_smul,hScale] at h

end QG.Scalar.Laboratory
