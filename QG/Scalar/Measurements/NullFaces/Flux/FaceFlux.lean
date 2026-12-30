import QG.Scalar.Measurements.NullFaces.Flux.FaceParseval
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The fixed-affine-time pairing for the actual supported face potentials. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Barriers
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Laboratory

local instance faceFluxFiniteSolid : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

local instance faceFluxCompactAngle : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

local instance : Fintype Species where
  elems := {.odd, .polar, .scalar}
  complete s := by cases s <;> simp

private theorem faceTimeDeriv_eq {f : Function4} (hf : Differentiable ℝ f)
    (t : ℝ) (y : Space3) :
    deriv (fun u => f (u,y)) t = fderiv ℝ f (t,y) (1,0) := by
  have hA : HasFDerivAt (fun s : ℝ => (s,y))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Space3)) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const y t)
  have hB := (hf (t,y)).hasFDerivAt.comp t hA
  have he := congrArg (fun l : ℝ →L[ℝ] ℝ => l 1) hB.fderiv
  simpa only [fderiv_apply_one_eq_deriv, Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply] using he

theorem faceTimeDeriv_smooth {f : Function4} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : Four => deriv (fun t => f (t,p.2)) p.1) := by
  have he : (fun p : Four => deriv (fun t => f (t,p.2)) p.1) =
      fun p : Four => fderiv ℝ f p (1,0) :=
    funext fun p => faceTimeDeriv_eq (hf.differentiable (by simp)) p.1 p.2
  rw [he]
  exact ((contDiff_infty_iff_fderiv.mp hf).2).clm_apply contDiff_const

private theorem faceTimeDeriv_hasCompactSupport {f : Function4} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    HasCompactSupport (fun p : Four => deriv (fun t => f (t,p.2)) p.1) := by
  simpa only [faceTimeDeriv_eq (hf.differentiable (by simp))] using hc.fderiv_apply ℝ (1,0)

private theorem faceSlice_smooth {f : Function4} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    ContDiff ℝ ∞ (fun y : Space3 => f (t,y)) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

private theorem solidCoefficient_hasDerivAt {f : Function4} (hf : ContDiff ℝ ∞ f)
    (hcompact : HasCompactSupport f) (i : SolidHarmonicIndex) (t : ℝ) :
    HasDerivAt (fun u => solidCoefficient (fun y => f (u,y)) i)
      (solidCoefficient (fun y => deriv (fun u => f (u,y)) t) i) t := by
  let Y := solidHarmonic i
  let F (t : ℝ) (n : Angle) := f (t,n.val) * Y n
  let D (t : ℝ) (n : Angle) := deriv (fun u => f (u,n.val)) t * Y n
  have hc (t : ℝ) : Continuous (F t) :=
    (hf.continuous.comp (continuous_const.prodMk continuous_subtype_val)).mul Y.continuous
  have hd := faceTimeDeriv_smooth hf
  have hD (t : ℝ) : Continuous (D t) :=
    (hd.continuous.comp (continuous_const.prodMk continuous_subtype_val)).mul Y.continuous
  have hdc := faceTimeDeriv_hasCompactSupport hf hcompact
  obtain ⟨C, hC⟩ := hd.continuous.norm.bddAbove_range_of_hasCompactSupport
    (hdc.comp_left norm_zero)
  change HasDerivAt (fun t => ∫ n, F t n ∂solid) (∫ n, D t n ∂solid) t
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (μ := solid)
    (F := F) (F' := D) (bound := fun n => C * ‖Y n‖)
    univ_mem (Eventually.of_forall fun u => (hc u).aestronglyMeasurable)
    ((hc t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hD t).aestronglyMeasurable ?_ ?_ ?_).2
  · exact ae_of_all _ fun n u _ => by
      change ‖deriv (fun v => f (v,n.val)) u * Y n‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC ⟨(u,n.val),rfl⟩) (norm_nonneg _)
  · exact (continuous_const.mul Y.continuous.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ae_of_all _ fun n u _ => by
      have h := hf.differentiable (by simp) |>.comp
        (differentiable_id.prodMk (differentiable_const n.val))
      exact (h u).hasDerivAt.mul_const (Y n)

/-- The affine derivative of a supported canonical coefficient is the
coefficient of the affine derivative of the physical potential. -/
theorem potentialMode_hasDerivAt {I : Set ℝ} {O : Disk} {a : Species → Function4}
    (ha : supportedPotential I O a) (j : ModeIndex) (t : ℝ) :
    HasDerivAt (potentialMode modes a j)
      (solidCoefficient (fun y => deriv (fun u => a j.type (u,y)) t)
        ⟨j.degree,j.component⟩) t := by
  change HasDerivAt (fun u => solidCoefficient (fun y => a j.type (u,y)) ⟨j.degree,j.component⟩) _ t
  exact solidCoefficient_hasDerivAt (contDiff_infty.mpr (ha j.type).1) (ha j.type).2.1 _ t

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {b : ℝ} {z : Label}

/-- At a fixed affine time the exact species polynomial gives the bilinear
local flux on the sphere, with all degrees retained in the Parseval index. -/
theorem localAngularFlux_hasSum (D : Diamond e b z) {I : Set ℝ} {O O' : Disk}
    {a a' : Species → Function4} (ha : supportedPotential I O a)
    (ha' : supportedPotential I O' a') (s : Species) (t : ℝ) :
    let r := Function.invFunOn D.affine (Icc 0 D.rim) t
    let P := angularSquarePoly D r s
    HasSum (fun i : SolidHarmonicIndex =>
      P.eval ((i.1 : ℝ) * (i.1 + 1)) *
        (solidCoefficient (fun y => a s (t,y)) i *
          solidCoefficient (fun y => deriv (fun u => a' s (u,y)) t) i -
        solidCoefficient (fun y => deriv (fun u => a s (u,y)) t) i *
          solidCoefficient (fun y => a' s (t,y)) i))
      (∫ n : Angle, localAngularFlux D a a' s t n.val ∂solid) := by
  dsimp only
  let r := Function.invFunOn D.affine (Icc 0 D.rim) t
  let P := angularSquarePoly D r s
  let f : Function3 := fun y => a s (t,y)
  let g : Function3 := fun y => a' s (t,y)
  let df : Function3 := fun y => deriv (fun u => a s (u,y)) t
  let dg : Function3 := fun y => deriv (fun u => a' s (u,y)) t
  have hf : ContDiff ℝ ∞ f := faceSlice_smooth (contDiff_infty.mpr (ha s).1) t
  have hg : ContDiff ℝ ∞ g := faceSlice_smooth (contDiff_infty.mpr (ha' s).1) t
  have hdf : ContDiff ℝ ∞ df :=
    faceSlice_smooth (faceTimeDeriv_smooth (contDiff_infty.mpr (ha s).1)) t
  have hdg : ContDiff ℝ ∞ dg :=
    faceSlice_smooth (faceTimeDeriv_smooth (contDiff_infty.mpr (ha' s).1)) t
  have hi := (solidAngularPoly_hasSum P hf.continuous hdg).sub
    (solidAngularPoly_hasSum P hdf.continuous hg)
  have h1 : Integrable (fun n : Angle => f n.val * applyAngularPoly P dg n.val) solid :=
    Continuous.integrable_of_hasCompactSupport
      ((hf.continuous.comp continuous_subtype_val).mul
        ((applyAngularPoly_smooth P hdg).continuous.comp continuous_subtype_val))
      (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun n : Angle => df n.val * applyAngularPoly P g n.val) solid :=
    Continuous.integrable_of_hasCompactSupport
      ((hdf.continuous.comp continuous_subtype_val).mul
        ((applyAngularPoly_smooth P hg).continuous.comp continuous_subtype_val))
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub h1 h2] at hi
  refine hi.congr_fun fun i => ?_
  change P.eval ((i.1 : ℝ) * (i.1 + 1)) *
      (solidCoefficient f i * solidCoefficient dg i - solidCoefficient df i * solidCoefficient g i) =
    solidCoefficient f i * (P.eval _ * solidCoefficient dg i) -
      solidCoefficient df i * (P.eval _ * solidCoefficient g i)
  ring

private def faceModeIndex (j : ModeIndex) : Σ _ : Species, SolidHarmonicIndex :=
  ⟨j.type, ⟨j.degree,j.component⟩⟩

private theorem faceModeIndex_injective : Function.Injective faceModeIndex := by
  rintro ⟨s,l,i,hi⟩ ⟨s',l',i',hi'⟩ h
  change (⟨s, ⟨l,i⟩⟩ : Σ _ : Species, SolidHarmonicIndex) = ⟨s', ⟨l',i'⟩⟩ at h
  cases h
  rfl

private theorem angularSquarePoly_low (D : Diamond e b z) (r : ℝ) (s : Species)
    {l : ℕ} (h : l < 2) :
    (angularSquarePoly D r s).eval ((l : ℝ) * (l + 1)) = 0 := by
  have hl : l = 0 ∨ l = 1 := by omega
  rcases hl with rfl | rfl <;>
    cases s <;> simp [angularSquarePoly, angularFactorPoly] <;> norm_num

private theorem faceModeIndex_missing {p : Σ _ : Species, SolidHarmonicIndex}
    (hp : p ∉ range faceModeIndex) : p.2.1 < 2 := by
  rcases p with ⟨s,l,i⟩
  by_contra! hl
  exact hp ⟨⟨s,l,i,fun _ => hl⟩,rfl⟩

/-- Fixed-time Parseval for the physical mode index. The omitted degree-zero
and degree-one tensor coefficients vanish under each exact square multiplier. -/
theorem weightedPatchFlux_hasSum (D : Diamond e b z) {I : Set ℝ} {O O' : Disk}
    {a a' : Species → Function4} (ha : supportedPotential I O a)
    (ha' : supportedPotential I O' a') (t : ℝ) :
    HasSum (fun j => weightedPatchFlux modes D a a' j t)
      (∫ n : Angle, localAngularFlux D a a' .odd t n.val +
        localAngularFlux D a a' .polar t n.val + localAngularFlux D a a' .scalar t n.val ∂solid) := by
  let r := Function.invFunOn D.affine (Icc 0 D.rim) t
  let F (p : Σ _ : Species, SolidHarmonicIndex) :=
    (angularSquarePoly D r p.1).eval ((p.2.1 : ℝ) * (p.2.1 + 1)) *
      (solidCoefficient (fun y => a p.1 (t,y)) p.2 *
        solidCoefficient (fun y => deriv (fun u => a' p.1 (u,y)) t) p.2 -
      solidCoefficient (fun y => deriv (fun u => a p.1 (u,y)) t) p.2 *
        solidCoefficient (fun y => a' p.1 (t,y)) p.2)
  let G (s : Species) := ∫ n : Angle, localAngularFlux D a a' s t n.val ∂solid
  have hs (s : Species) : HasSum (fun i => F ⟨s,i⟩) (G s) := localAngularFlux_hasSum D ha ha' s t
  have hsum : Summable F := by
    apply Summable.of_abs
    exact (summable_sigma_of_nonneg (fun _ => abs_nonneg _)).mpr
      ⟨fun s => (hs s).summable.abs, Summable.of_finite⟩
  have hG : HasSum G (G .odd + G .polar + G .scalar) := by
    convert (hasSum_fintype G) using 1
    change _ = ∑ s ∈ ({.odd, .polar, .scalar} : Finset Species), G s
    simp
    ring
  have hh := hG.sigma_of_hasSum hs hsum
  have hmiss (p) (hp : p ∉ range faceModeIndex) : F p = 0 := by
    dsimp only [F]
    rw [angularSquarePoly_low D r p.1 (faceModeIndex_missing hp), zero_mul]
  have hj := (faceModeIndex_injective.hasSum_iff hmiss).mpr hh
  have hloc (s : Species) : Integrable (fun n : Angle => localAngularFlux D a a' s t n.val) solid := by
    have hf := faceSlice_smooth (contDiff_infty.mpr (ha s).1) t
    have hg := faceSlice_smooth (contDiff_infty.mpr (ha' s).1) t
    have hdf := faceSlice_smooth (faceTimeDeriv_smooth (contDiff_infty.mpr (ha s).1)) t
    have hdg := faceSlice_smooth (faceTimeDeriv_smooth (contDiff_infty.mpr (ha' s).1)) t
    change Integrable (fun n : Angle => localAngularFlux D a a' s t n.val) solid
    have h : Continuous (localAngularFlux D a a' s t) :=
      (hf.continuous.mul (applyAngularPoly_smooth (angularSquarePoly D r s) hdg).continuous).sub
        (hdf.continuous.mul (applyAngularPoly_smooth (angularSquarePoly D r s) hg).continuous)
    exact (h.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hadd : G .odd + G .polar + G .scalar =
      ∫ n : Angle, localAngularFlux D a a' .odd t n.val +
        localAngularFlux D a a' .polar t n.val + localAngularFlux D a a' .scalar t n.val ∂solid := by
    symm
    simpa only [G, Pi.add_apply] using
      (integral_add ((hloc .odd).add (hloc .polar)) (hloc .scalar)).trans
        (congrArg (· + G .scalar) (integral_add (hloc .odd) (hloc .polar)))
  rw [hadd] at hj
  refine hj.congr_fun fun j => ?_
  rw [weightedPatchFlux, (potentialMode_hasDerivAt ha j t).deriv,
    (potentialMode_hasDerivAt ha' j t).deriv]
  rfl

/-- The affine version follows from the fixed-time identity and a uniform
bound on finite modal sums on the affine interval. -/
theorem angularFluxParseval_of_bounded_partial_sums (D : Diamond e b z) {I : Set ℝ} {O O' : Disk}
    {a a' : Species → Function4} (ha : supportedPotential I O a)
    (ha' : supportedPotential I O' a')
    (hInt : ∀ j, IntervalIntegrable (weightedPatchFlux modes D a a' j) volume 0 D.B)
    (C : ℝ) (hC : ∀ S : Finset ModeIndex, ∀ t ∈ Ioc 0 D.B,
      ‖∑ j ∈ S, weightedPatchFlux modes D a a' j t‖ ≤ C) :
    AngularFluxParseval modes D a a' := by
  classical
  let : Countable ModeIndex := faceModeIndex_injective.countable
  let Λ := volume.restrict (Ioc 0 D.B)
  let F (S : Finset ModeIndex) (t : ℝ) := ∑ j ∈ S, weightedPatchFlux modes D a a' j t
  let L (t : ℝ) := ∫ n : Angle, localAngularFlux D a a' .odd t n.val +
    localAngularFlux D a a' .polar t n.val + localAngularFlux D a a' .scalar t n.val ∂solid
  have hB : 0 ≤ D.B := D.regular.2.2.2.2.2.2.1.le
  have hI (j : ModeIndex) : Integrable (weightedPatchFlux modes D a a' j) Λ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hB).mp (hInt j)
  have hF (S : Finset ModeIndex) : Integrable (F S) Λ :=
    integrable_finsetSum _ (fun j _ => hI j)
  have hbound : ∀ S, ∀ᵐ t ∂Λ, ‖F S t‖ ≤ C := by
    intro S
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ (hC S)
  have hlim : ∀ᵐ t ∂Λ, Tendsto (fun S => F S t) atTop (𝓝 (L t)) :=
    ae_of_all _ fun t => weightedPatchFlux_hasSum D ha ha' t
  have hDCT := tendsto_integral_filter_of_dominated_convergence (μ := Λ) (l := atTop)
    (bound := fun _ => C) (Eventually.of_forall fun S => (hF S).aestronglyMeasurable)
    (Eventually.of_forall hbound) (integrable_const _) hlim
  have hsum (S : Finset ModeIndex) :
      (∫ t, F S t ∂Λ) = ∑ j ∈ S, ∫ t, weightedPatchFlux modes D a a' j t ∂Λ :=
    integral_finsetSum _ (fun j _ => hI j)
  have hh : HasSum (fun j => ∫ t, weightedPatchFlux modes D a a' j t ∂Λ)
      (∫ t, L t ∂Λ) := by
    change Tendsto (fun S : Finset ModeIndex => ∑ j ∈ S, ∫ t, weightedPatchFlux modes D a a' j t ∂Λ)
      atTop (𝓝 (∫ t, L t ∂Λ))
    simpa only [hsum] using hDCT
  simpa only [AngularFluxParseval, intervalIntegral.integral_of_le hB] using hh.tsum_eq

private theorem solidCoefficient_abs_pair_bound {f g : Function3} (hf : Continuous f)
    (hg : Continuous g) (M : ℝ) (hM : 0 ≤ M)
    (hfM : ∀ n : Angle, ‖f n.val‖ ≤ M) (hgM : ∀ n : Angle, ‖g n.val‖ ≤ M) :
    (∑' i : SolidHarmonicIndex, |solidCoefficient f i * solidCoefficient g i|) ≤
      (‖(ContinuousMap.toLp 2 solid ℝ : C(Angle, ℝ) →L[ℝ] Lp ℝ 2 solid)‖ * M) ^ 2 := by
  let A : C(Angle, ℝ) →L[ℝ] Lp ℝ 2 solid := ContinuousMap.toLp 2 solid ℝ
  let F : C(Angle, ℝ) := ⟨fun n => f n.val, hf.comp continuous_subtype_val⟩
  let G : C(Angle, ℝ) := ⟨fun n => g n.val, hg.comp continuous_subtype_val⟩
  let B := solidHarmonicHilbertBasis
  have hcoeff (h : Function3) (hh : Continuous h) (i : SolidHarmonicIndex) :
      B.repr (A ⟨fun n => h n.val, hh.comp continuous_subtype_val⟩) i = solidCoefficient h i := by
    rw [HilbertBasis.repr_apply_apply, real_inner_comm]
    change ⟪A _, solidHarmonicHilbertBasis i⟫_ℝ = _
    rw [solidHarmonicHilbertBasis_apply]
    exact solid_inner_toLp _ _
  have h := lp.tsum_mul_le_mul_norm' (p := 2) (q := 2)
    (by simpa using Real.HolderConjugate.two_two) (B.repr (A F)) (B.repr (A G))
  have h1 (i : SolidHarmonicIndex) : B.repr (A F) i = solidCoefficient f i := hcoeff f hf i
  have h2 (i : SolidHarmonicIndex) : B.repr (A G) i = solidCoefficient g i := hcoeff g hg i
  have hF : ‖A F‖ ≤ ‖A‖ * M :=
    (A.le_opNorm F).trans (mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le _ hM).mpr hfM)
      (norm_nonneg _))
  have hG : ‖A G‖ ≤ ‖A‖ * M :=
    (A.le_opNorm G).trans (mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le _ hM).mpr hgM)
      (norm_nonneg _))
  rw [pow_two]
  refine le_trans ?_ (mul_le_mul hF hG (norm_nonneg _) (mul_nonneg (norm_nonneg _) hM))
  simpa only [Real.norm_eq_abs, abs_mul, h1, h2, LinearIsometryEquiv.norm_map]
    using h

/-- A pointwise uniform sup bound on the four angular representatives
controls every finite sum of the actual weighted modal flux. -/
theorem weightedPatchFlux_partial_sum_le (D : Diamond e b z) {I : Set ℝ} {O O' : Disk}
    {a a' : Species → Function4} (ha : supportedPotential I O a)
    (ha' : supportedPotential I O' a') (t M : ℝ) (hM : 0 ≤ M)
    (hRep : ∀ (s : Species) (n : Angle),
      let r := Function.invFunOn D.affine (Icc 0 D.rim) t
      let P := angularSquarePoly D r s
      ‖a s (t,n.val)‖ ≤ M ∧
      ‖deriv (fun u => a s (u,n.val)) t‖ ≤ M ∧
      ‖applyAngularPoly P (fun y => a' s (t,y)) n.val‖ ≤ M ∧
      ‖applyAngularPoly P (fun y => deriv (fun u => a' s (u,y)) t) n.val‖ ≤ M)
    (S : Finset ModeIndex) :
    ‖∑ j ∈ S, weightedPatchFlux modes D a a' j t‖ ≤
      6 * (‖(ContinuousMap.toLp 2 solid ℝ : C(Angle, ℝ) →L[ℝ] Lp ℝ 2 solid)‖ * M) ^ 2 := by
  classical
  let r := Function.invFunOn D.affine (Icc 0 D.rim) t
  let P := angularSquarePoly D r
  let f (s : Species) : Function3 := fun y => a s (t,y)
  let df (s : Species) : Function3 := fun y => deriv (fun u => a s (u,y)) t
  let g (s : Species) : Function3 := fun y => a' s (t,y)
  let dg (s : Species) : Function3 := fun y => deriv (fun u => a' s (u,y)) t
  have hf (s : Species) : ContDiff ℝ ∞ (f s) := faceSlice_smooth (contDiff_infty.mpr (ha s).1) t
  have hdf (s : Species) : ContDiff ℝ ∞ (df s) :=
    faceSlice_smooth (faceTimeDeriv_smooth (contDiff_infty.mpr (ha s).1)) t
  have hg (s : Species) : ContDiff ℝ ∞ (g s) := faceSlice_smooth (contDiff_infty.mpr (ha' s).1) t
  have hdg (s : Species) : ContDiff ℝ ∞ (dg s) :=
    faceSlice_smooth (faceTimeDeriv_smooth (contDiff_infty.mpr (ha' s).1)) t
  let F (p : Σ _ : Species, SolidHarmonicIndex) :=
    |solidCoefficient (f p.1) p.2 * solidCoefficient (applyAngularPoly (P p.1) (dg p.1)) p.2| +
      |solidCoefficient (df p.1) p.2 * solidCoefficient (applyAngularPoly (P p.1) (g p.1)) p.2|
  have hnon (p) : 0 ≤ F p := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsum₁ (s : Species) : Summable (fun i : SolidHarmonicIndex =>
      |solidCoefficient (f s) i * solidCoefficient (applyAngularPoly (P s) (dg s)) i|) := by
    apply Summable.abs
    simpa only [applyAngularPoly_coefficient _ (hdg s)] using
      (solidAngularPoly_hasSum (P s) (hf s).continuous (hdg s)).summable
  have hsum₂ (s : Species) : Summable (fun i : SolidHarmonicIndex =>
      |solidCoefficient (df s) i * solidCoefficient (applyAngularPoly (P s) (g s)) i|) := by
    apply Summable.abs
    simpa only [applyAngularPoly_coefficient _ (hg s)] using
      (solidAngularPoly_hasSum (P s) (hdf s).continuous (hg s)).summable
  have hsum : Summable F := (summable_sigma_of_nonneg hnon).mpr
    ⟨fun s => (hsum₁ s).add (hsum₂ s), Summable.of_finite⟩
  let K := (‖(ContinuousMap.toLp 2 solid ℝ : C(Angle, ℝ) →L[ℝ] Lp ℝ 2 solid)‖ * M) ^ 2
  have hF (s : Species) : (∑' i, F ⟨s,i⟩) ≤ 2 * K := by
    have h₁ := solidCoefficient_abs_pair_bound (hf s).continuous
      (applyAngularPoly_smooth (P s) (hdg s)).continuous M hM
      (fun n => (hRep s n).1) (fun n => (hRep s n).2.2.2)
    have h₂ := solidCoefficient_abs_pair_bound (hdf s).continuous
      (applyAngularPoly_smooth (P s) (hg s)).continuous M hM
      (fun n => (hRep s n).2.1) (fun n => (hRep s n).2.2.1)
    rw [show (∑' i, F ⟨s,i⟩) = _ from (hsum₁ s).tsum_add (hsum₂ s)]
    exact (add_le_add h₁ h₂).trans_eq (by change K + K = 2 * K; ring)
  have htotal : (∑' p, F p) ≤ 6 * K := by
    rw [hsum.tsum_sigma' (fun s => (hsum₁ s).add (hsum₂ s)), tsum_fintype]
    have hbound := Finset.sum_le_sum (fun s (_ : s ∈ (Finset.univ : Finset Species)) => hF s)
    change _ ≤ ∑ s ∈ ({.odd, .polar, .scalar} : Finset Species), 2 * K at hbound
    refine hbound.trans_eq ?_
    simp
    ring
  have hterm (j : ModeIndex) : ‖weightedPatchFlux modes D a a' j t‖ ≤ F (faceModeIndex j) := by
    rw [weightedPatchFlux, (potentialMode_hasDerivAt ha j t).deriv,
      (potentialMode_hasDerivAt ha' j t).deriv]
    let i : SolidHarmonicIndex := ⟨j.degree,j.component⟩
    change ‖(P j.type).eval ((i.1 : ℝ) * (i.1 + 1)) *
      (solidCoefficient (f j.type) i * solidCoefficient (dg j.type) i -
        solidCoefficient (df j.type) i * solidCoefficient (g j.type) i)‖ ≤ _
    have he :
        (P j.type).eval ((i.1 : ℝ) * (i.1 + 1)) *
          (solidCoefficient (f j.type) i * solidCoefficient (dg j.type) i -
            solidCoefficient (df j.type) i * solidCoefficient (g j.type) i) =
        solidCoefficient (f j.type) i * solidCoefficient (applyAngularPoly (P j.type) (dg j.type)) i -
          solidCoefficient (df j.type) i * solidCoefficient (applyAngularPoly (P j.type) (g j.type)) i := by
      rw [applyAngularPoly_coefficient _ (hdg j.type), applyAngularPoly_coefficient _ (hg j.type)]
      ring
    rw [he]
    exact norm_sub_le _ _
  calc
    _ ≤ ∑ j ∈ S, ‖weightedPatchFlux modes D a a' j t‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ S, F (faceModeIndex j) := Finset.sum_le_sum fun j _ => hterm j
    _ = ∑ p ∈ S.image faceModeIndex, F p := (Finset.sum_image (fun _ _ _ _ hh =>
      faceModeIndex_injective hh)).symm
    _ ≤ ∑' p, F p := hsum.sum_le_tsum _ (fun p _ => hnon p)
    _ ≤ 6 * K := htotal

end QG.Scalar.Laboratory
