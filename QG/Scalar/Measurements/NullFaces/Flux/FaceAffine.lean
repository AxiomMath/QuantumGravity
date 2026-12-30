import QG.Scalar.Measurements.NullFaces.Flux.FaceFlux
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! Interior regularity of the affine radial substitutions in the face multipliers. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Barriers
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {b : ℝ} {z : Label}

private theorem faceAffine_image (D : Diamond e b z) :
    D.affine '' Icc 0 D.rim = Icc 0 D.B := by
  rw [D.affineClock.1.image_Icc_of_monotoneOn D.regular.2.2.2.2.2.1.le
    D.affineClock.2.1.monotoneOn, D.ends.1, D.ends.2.1]

/-- The affine inverse takes interior face times to interior radii. -/
theorem faceAffineInverse_mem (D : Diamond e b z) {t : ℝ} (ht : t ∈ Ioo 0 D.B) :
    Function.invFunOn D.affine (Icc 0 D.rim) t ∈ Ioo 0 D.rim := by
  obtain ⟨r,hr,rfl⟩ := (faceAffine_image D).symm ▸ Ioo_subset_Icc_self ht
  rw [D.affineClock.2.1.injOn.leftInvOn_invFunOn hr]
  refine ⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩
  · intro h
    exact ht.1.ne' ((congrArg D.affine h).symm.trans D.ends.1)
  · intro h
    exact ht.2.ne ((congrArg D.affine h).trans D.ends.2.1)

/-- The affine inverse is continuous on the closed finite affine interval. -/
theorem faceAffineInverse_continuousOn (D : Diamond e b z) :
    ContinuousOn (Function.invFunOn D.affine (Icc 0 D.rim)) (Icc 0 D.B) := by
  let s := Icc (0 : ℝ) D.rim
  let T := Icc (0 : ℝ) D.B
  have hm : MapsTo D.affine s T := by
    intro r hr
    change D.affine r ∈ Icc 0 D.B
    rw [← faceAffine_image D]
    exact mem_image_of_mem _ hr
  let g : s → T := fun r => ⟨D.affine r, hm r.property⟩
  have hg : Function.Bijective g := by
    constructor
    · intro r u h
      apply Subtype.ext
      exact D.affineClock.2.1.injOn r.property u.property (congrArg Subtype.val h)
    · intro t
      have ht : t.val ∈ Icc 0 D.B := t.property
      obtain ⟨r,hr,hs⟩ := (faceAffine_image D).symm ▸ ht
      exact ⟨⟨r,hr⟩,Subtype.ext hs⟩
  let K : s ≃ T := Equiv.ofBijective g hg
  let : CompactSpace s := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcont : Continuous K := Continuous.subtype_mk
    (continuousOn_iff_continuous_domRestrict.mp D.affineClock.1) _
  have hinv : Continuous (fun t : T => (K.symm t).val) :=
    continuous_subtype_val.comp hcont.continuous_symm_of_equiv_compact_to_t2
  refine continuousOn_iff_continuous_domRestrict.mpr (hinv.congr fun t => ?_)
  have ht : D.affine (K.symm t).val = t.val := congrArg Subtype.val (K.apply_symm_apply t)
  change (K.symm t).val = Function.invFunOn D.affine (Icc 0 D.rim) t.val
  rw [← ht, D.affineClock.2.1.injOn.leftInvOn_invFunOn (K.symm t).property]

/-- On the interior affine interval the inverse has the reciprocal clock slope. -/
theorem faceAffineInverse_hasDerivAt (D : Diamond e b z) {t : ℝ} (ht : t ∈ Ioo 0 D.B) :
    HasDerivAt (Function.invFunOn D.affine (Icc 0 D.rim))
      (D.k (0,Function.invFunOn D.affine (Icc 0 D.rim) t))⁻¹ t := by
  let r := Function.invFunOn D.affine (Icc 0 D.rim)
  have hcont : ContinuousAt r t :=
    ((faceAffineInverse_continuousOn D).mono Ioo_subset_Icc_self t ht).continuousAt
      (isOpen_Ioo.mem_nhds ht)
  have hrt := faceAffineInverse_mem D ht
  have hpatch := D.chart.2.1 (show r t ∈ Ioc 0 D.rim from ⟨hrt.1,hrt.2.le⟩)
  have hd := D.chart.2.2.2 (0,r t) hpatch
  apply HasDerivAt.of_local_left_inverse hcont (hd.2.2.2.1 rfl) hd.1.ne'
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  exact Function.invFunOn_eq (show u ∈ D.affine '' Icc 0 D.rim from
    (faceAffine_image D).symm ▸ Ioo_subset_Icc_self hu)

private theorem facePhi_derivative (D : Diamond e b z) {r : ℝ} (hr : r ∈ Ioo 0 D.rim) :
    φr D r = fderiv ℝ D.φ (0,r) (0,1) ∧ φu D r = fderiv ℝ D.φ (0,r) (1,0) := by
  have hp := D.chart.2.1 (show r ∈ Ioc 0 D.rim from ⟨hr.1,hr.2.le⟩)
  have hg := ContDiffAt.differentiableAt
    ((D.chart.2.2.1 2).2.2.contDiffAt (D.chart.1.mem_nhds hp)) (by norm_num)
  constructor
  · have hA : HasFDerivAt (fun u : ℝ => ((0 : ℝ),u))
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) r :=
      (hasFDerivAt_const 0 r).prodMk (hasFDerivAt_id r)
    have hB := hg.hasFDerivAt.comp r hA
    exact congrArg (fun T : ℝ →L[ℝ] ℝ => T 1) hB.fderiv
  · have hA : HasFDerivAt (fun u : ℝ => (u,r))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) 0 :=
      (hasFDerivAt_id 0).prodMk (hasFDerivAt_const r 0)
    have hB := hg.hasFDerivAt.comp 0 hA
    exact congrArg (fun T : ℝ →L[ℝ] ℝ => T 1) hB.fderiv

theorem faceRadial_derivatives (D : Diamond e b z) {r : ℝ} (hr : r ∈ Ioo 0 D.rim) :
    DifferentiableAt ℝ (φr D) r ∧ DifferentiableAt ℝ (φu D) r ∧
    DifferentiableAt ℝ (fun r => D.k (0,r)) r ∧ DifferentiableAt ℝ (fun r => D.V (0,r)) r := by
  have hp := D.chart.2.1 (show r ∈ Ioc 0 D.rim from ⟨hr.1,hr.2.le⟩)
  have hp' : (0,r) ∈ D.patch := hp
  have hpatch := D.chart.1.mem_nhds hp'
  have hg := ((D.chart.2.2.1 2).2.2.contDiffAt hpatch).fderiv_right (m := 1) (by norm_num)
  have hfun : DifferentiableAt ℝ (fun u : ℝ => ((0 : ℝ),u)) r :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have hd := D.chart.2.2.2 (0,r) hp'
  have hV : DifferentiableAt ℝ (fun u => D.V (0,u)) r :=
    differentiableAt_of_deriv_ne_zero (hd.2.2.1.trans_ne hd.1.ne')
  have hk := ((D.chart.2.2.1 1).2.1.contDiffAt hpatch).differentiableAt (by norm_num)
  refine ⟨?_, ?_, hk.comp r hfun, hV⟩
  · apply ((hg.differentiableAt one_ne_zero).comp r hfun |>.clm_apply
      (differentiableAt_const (0,1))).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hr] with u hu
    exact (facePhi_derivative D hu).1
  · apply ((hg.differentiableAt one_ne_zero).comp r hfun |>.clm_apply
      (differentiableAt_const (1,0))).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hr] with u hu
    exact (facePhi_derivative D hu).2

/-- The determinant polynomial evaluated at a fixed angular eigenvalue
is differentiable at every interior radius. -/
theorem polarDetPoly_differentiableAt (D : Diamond e b z) (n : ℝ)
    {r : ℝ} (hr : r ∈ Ioo 0 D.rim) :
    DifferentiableAt ℝ (fun u => (polarDetPoly D u).eval n) r := by
  obtain ⟨hφr,hφu,hk,hV⟩ := faceRadial_derivatives D hr
  simp only [polarDetPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  fun_prop

/-- The physical angular multiplier is differentiable at the actual
fixed-mark affine times away from the endpoints. -/
theorem angularMultiplier_differentiableAt (D : Diamond e b z) (j : ModeIndex)
    {t : ℝ} (ht : t ∈ Ioo 0 D.B) : DifferentiableAt ℝ (angularMultiplier D j) t := by
  let R := Function.invFunOn D.affine (Icc 0 D.rim)
  let n := angular j
  have hR := (faceAffineInverse_hasDerivAt D ht).differentiableAt
  have hdet := (polarDetPoly_differentiableAt D n (faceAffineInverse_mem D ht)).comp t hR
  by_cases hj : j.degree < 2
  · change DifferentiableAt ℝ (fun u => angularMultiplier D j u) t
    have hh : (fun u => angularMultiplier D j u) = fun _ => 0 := by
      funext u
      simp [angularMultiplier, hj]
    rw [hh]
    exact differentiableAt_const _
  have hn : 0 ≤ n * (n - 2) := by
    have h₁ : (2 : ℝ) ≤ j.degree := by exact_mod_cast Nat.le_of_not_gt hj
    unfold n angular
    apply mul_nonneg (by positivity)
    nlinarith
  have he : (fun u => (polarDetPoly D (R u)).eval n) =
      fun u => (polarM D n (R u)).det := funext fun u => polarDetPoly_eval D (R u) n hn
  change DifferentiableAt ℝ (fun u => (polarDetPoly D (R u)).eval n) t at hdet
  rw [he] at hdet
  unfold angularMultiplier
  simp only [ite_eq_right hj]
  change DifferentiableAt ℝ (fun u => match j.type with
    | .odd => Real.sqrt (n * (n - 2))
    | .polar => polarA c n * ((n * (n - 2)) ^ 2 * (polarM D n (R u)).det ^ 2)
    | .scalar => (n * (n - 2)) ^ 2 * (polarM D n (R u)).det ^ 2) t
  cases j.type <;> fun_prop

/-- The exact spectral square has continuous affine coefficients in the
interior when evaluated at any fixed angular eigenvalue. -/
theorem angularSquarePoly_eval_continuousOn (D : Diamond e b z) (s : Species) (n : ℝ) :
    ContinuousOn (fun t => (angularSquarePoly D
      (Function.invFunOn D.affine (Icc 0 D.rim) t) s).eval n) (Ioo 0 D.B) := by
  intro t ht
  have hd := (polarDetPoly_differentiableAt D n (faceAffineInverse_mem D ht)).comp t
    (faceAffineInverse_hasDerivAt D ht).differentiableAt
  have hconst : ContinuousAt (fun _ : ℝ => angularFactorPoly.eval n ^ 4) t :=
    continuousAt_const
  have hgamma : ContinuousAt (fun _ : ℝ => c.gamma⁻¹ * angularFactorPoly.eval n) t :=
    continuousAt_const
  apply ContinuousAt.continuousWithinAt
  cases s <;> simp only [angularSquarePoly, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C]
  · exact hconst.mul (hd.continuousAt.pow 4)
  · exact continuousAt_const
  · exact hgamma.mul (hconst.mul (hd.continuousAt.pow 4))

private theorem potentialMode_eq_zero_off {I : Set ℝ} {O : Disk} {a : Species → Function4}
    (ha : supportedPotential I O a) (j : ModeIndex) {t : ℝ} (ht : t ∉ I) :
    potentialMode modes a j t = 0 := by
  apply integral_eq_zero_of_ae
  exact ae_of_all _ fun n => by
    change a j.type (t,n.val) * modes.atMode j n.val = 0
    have h := (patch_potential_slices_zero ha j.type (y := n.val)
      (fun hy => ht hy.1)).1.eq_of_nhds
    change a j.type (t,n.val) = 0 at h
    rw [h, zero_mul]

/-- Weighted modal terms vanish off the common affine support. -/
theorem weightedPatchFlux_eq_zero_off (D : Diamond e b z) {I : Set ℝ} {O O' : Disk}
    {a a' : Species → Function4} (ha : supportedPotential I O a) (ha' : supportedPotential I O' a')
    (j : ModeIndex) {t : ℝ} (ht : t ∉ I) : weightedPatchFlux modes D a a' j t = 0 := by
  simp only [weightedPatchFlux, potentialMode_eq_zero_off ha j ht,
    potentialMode_eq_zero_off ha' j ht, mul_zero, zero_mul, sub_zero]

/-- Each weighted modal term is integrable on the actual affine interval
when the supported potentials are confined to an interior annulus. -/
theorem weightedPatchFlux_intervalIntegrable (D : Diamond e b z) {I : Set ℝ} {O O' : Disk}
    {a a' : Species → Function4} (hI : closure I ⊆ Ioo 0 D.B)
    (ha : supportedPotential I O a) (ha' : supportedPotential I O' a') (j : ModeIndex) :
    IntervalIntegrable (weightedPatchFlux modes D a a' j) volume 0 D.B := by
  have hpot {O : Disk} {a : Species → Function4} (ha : supportedPotential I O a) :
      Continuous (potentialMode modes a j) :=
    continuous_iff_continuousAt.mpr fun t => (potentialMode_hasDerivAt ha j t).continuousAt
  have hdpot {O : Disk} {a : Species → Function4} (ha : supportedPotential I O a) :
      Continuous (deriv (potentialMode modes a j)) := by
    have hs := faceTimeDeriv_smooth (contDiff_infty.mpr (ha j.type).1)
    let : IsFiniteMeasure solid := by unfold solid; infer_instance
    let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
    have hcont : Continuous (fun p : ℝ × Angle =>
        deriv (fun u => a j.type (u,p.2.val)) p.1 * modes.atMode j p.2.val) :=
      (hs.continuous.comp (continuous_fst.prodMk continuous_snd.subtype_val)).mul
        ((modes.smooth j.degree j.component 0).continuous.comp continuous_snd.subtype_val)
    have h := continuous_parametric_integral_of_continuous (μ := solid)
      (f := fun t (n : Angle) => deriv (fun u => a j.type (u,n.val)) t * modes.atMode j n.val)
      hcont isCompact_univ
    simp only [setIntegral_univ] at h
    exact h.congr (fun t => (potentialMode_hasDerivAt ha j t).deriv.symm)
  have hi : ContinuousOn (weightedPatchFlux modes D a a' j) (Ioo 0 D.B) :=
    (angularSquarePoly_eval_continuousOn D j.type (angular j)).mul
      (((hpot ha).continuousOn.mul (hdpot ha').continuousOn).sub
        ((hdpot ha).continuousOn.mul (hpot ha').continuousOn))
  apply Continuous.intervalIntegrable
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t ∈ Ioo 0 D.B
  · exact (hi t ht).continuousAt (isOpen_Ioo.mem_nhds ht)
  · apply continuousAt_const.congr
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (fun h => ht (hI h))] with u hu
    exact (weightedPatchFlux_eq_zero_off D ha ha' j (fun h => hu (subset_closure h))).symm

end QG.Scalar.Laboratory
