import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiChart
import QG.Scalar.Geometry.Flow.SignedParameterIntegral

/-! Smooth signed primitives for the pointwise radial Bondi equations. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel
open QG.ScalarModel.Null (QuotientPoint)
open scoped ContDiff Interval Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- In the first coordinate we use the date at the axis, so the date at
signed radius (r) is (t-r). The last coordinate is the ambient
angular variable. -/
abbrev FlatFaceRayPoint := QuotientPoint × Space3

def flatFaceRayRegion (I : Set ℝ) : Set FlatFaceRayPoint :=
  {p | p.1.1 ∈ I ∧ p.1.1-p.1.2 ∈ I}

theorem flatFaceRayRegion_isOpen {I : Set ℝ} (hI : IsOpen I) :
    IsOpen (flatFaceRayRegion I) :=
  (hI.preimage continuous_fst.fst).inter (hI.preimage (continuous_fst.fst.sub continuous_fst.snd))

private def flatFaceRayScale (p : FlatFaceRayPoint × ℝ) : FlatFaceRayPoint :=
  ((p.1.1.1,p.2*p.1.1.2),p.1.2)

private theorem flatFaceRayScale_mem {I : Set ℝ} (hI : Convex ℝ I) {p : FlatFaceRayPoint}
    (hp : p ∈ flatFaceRayRegion I) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    flatFaceRayScale (p,t) ∈ flatFaceRayRegion I := by
  refine ⟨hp.1,?_⟩
  change p.1.1-t*p.1.2 ∈ I
  have he : p.1.1-t*p.1.2 = (1-t) • p.1.1+t • (p.1.1-p.1.2) := by
    simp only [smul_eq_mul]
    ring
  rw [he]
  exact hI hp.1 hp.2 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Weighted unit-interval average, retaining the angular variable
before differentiating. It is defined at zero and negative radius. -/
def flatFaceRayMean (k : ℕ) (f : FlatFaceRayPoint → E) (p : FlatFaceRayPoint) : E :=
  ∫ s in (0 : ℝ)..1, s^k • f (flatFaceRayScale (p,s))

theorem flatFaceRayMean_smooth {I : Set ℝ} (hI : IsOpen I) (hc : Convex ℝ I)
    {m k : ℕ} {f : FlatFaceRayPoint → E} (hf : ContDiffOn ℝ m f (flatFaceRayRegion I)) :
    ContDiffOn ℝ m (flatFaceRayMean k f) (flatFaceRayRegion I) := by
  have hO := flatFaceRayRegion_isOpen hI
  have hP : ContDiff ℝ m flatFaceRayScale :=
    (contDiff_fst.fst.fst.prodMk (contDiff_snd.mul contDiff_fst.fst.snd)).prodMk contDiff_fst.snd
  exact QG.Scalar.Geometry.Dirichlet.contDiffOn_unitIntegral hO
    (hO.preimage hP.continuous)
    (f := fun p => p.2^k • f (flatFaceRayScale p))
    (fun p hp => flatFaceRayScale_mem hc hp.1 hp.2)
    ((contDiffOn_snd.pow k).smul (hf.comp hP.contDiffOn (fun _ hp => hp)))

omit [CompleteSpace E] in
theorem flatFaceRayMean_eq_integral (k : ℕ) (f : FlatFaceRayPoint → E)
    (t r : ℝ) (n : Space3) :
    r^(k+1) • flatFaceRayMean k f ((t,r),n) =
      ∫ s in (0 : ℝ)..r, s^k • f ((t,s),n) := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (fun s => s^k • f ((t,s),n)) r
  simp only [mul_zero,mul_one,mul_pow,mul_smul] at h
  rw [intervalIntegral.integral_smul] at h
  simpa only [flatFaceRayMean, flatFaceRayScale, mul_comm r, smul_smul, pow_succ] using h

/-- The weighted primitive differentiates with a fixed axis date and
angle anywhere in the original slab, including at either sign of (r). -/
theorem flatFaceRayMean_radial {I : Set ℝ} (hI : IsOpen I) (hc : Convex ℝ I)
    {k : ℕ} {f : FlatFaceRayPoint → E} (hf : ContinuousOn f (flatFaceRayRegion I))
    {t r : ℝ} {n : Space3} (hp : ((t,r),n) ∈ flatFaceRayRegion I) :
    HasDerivAt (fun s => s^(k+1) • flatFaceRayMean k f ((t,s),n))
      (r^k • f ((t,r),n)) r := by
  let J := (fun s : ℝ => t-s) ⁻¹' I
  have hJ : IsOpen J := hI.preimage (continuous_const.sub continuous_id)
  have hord : OrdConnected J := (hc.affine_preimage (AffineMap.const ℝ ℝ t - AffineMap.id ℝ ℝ)).ordConnected
  have h0 : 0 ∈ J := by simpa [J] using hp.1
  have hr : r ∈ J := hp.2
  let g (s : ℝ) := s^k • f ((t,s),n)
  have hg : ContinuousOn g J :=
    (continuousOn_id.pow k).smul (hf.comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
      (fun _ hs => ⟨hp.1,hs⟩))
  have hsub : uIcc 0 r ⊆ J := hord.uIcc_subset h0 hr
  have h := intervalIntegral.integral_hasDerivAt_right ((hg.mono hsub).intervalIntegrable)
    (hg.stronglyMeasurableAtFilter hJ r hr) (hg.continuousAt (hJ.mem_nhds hr))
  exact h.congr_of_eventuallyEq (.of_forall fun s => flatFaceRayMean_eq_integral k f t s n)


def flatFaceRadialD (f : FlatFaceRayPoint → E) (p : FlatFaceRayPoint) : E :=
  fderiv ℝ f p ((0,1),0)

omit [CompleteSpace E] in
theorem flatFaceRadialD_smooth {I : Set ℝ} (hI : IsOpen I) {m : ℕ}
    {f : FlatFaceRayPoint → E} (hf : ContDiffOn ℝ (m+1 : ℕ) f (flatFaceRayRegion I)) :
    ContDiffOn ℝ m (flatFaceRadialD f) (flatFaceRayRegion I) :=
  (hf.fderiv_of_isOpen (flatFaceRayRegion_isOpen hI) (by norm_cast)).clm_apply contDiffOn_const

omit [CompleteSpace E] in
theorem flatFaceRadialD_hasDerivAt {f : FlatFaceRayPoint → E} {t r : ℝ} {n : Space3}
    (hf : DifferentiableAt ℝ f ((t,r),n)) :
    HasDerivAt (fun s : ℝ => f ((t,s),n)) (flatFaceRadialD f ((t,r),n)) r := by
  have h := ((hasDerivAt_const r t).prodMk (hasDerivAt_id' r)).prodMk (hasDerivAt_const r n)
  exact hf.hasFDerivAt.comp_hasDerivAt r h

theorem flatFaceRay_firstFactor {I : Set ℝ} (hI : IsOpen I) (hc : Convex ℝ I)
    {f : FlatFaceRayPoint → E} (hf : ContDiffOn ℝ 1 f (flatFaceRayRegion I))
    (h0 : ∀ t ∈ I, ∀ n : Space3, f ((t,0),n) = 0) :
    ∀ p ∈ flatFaceRayRegion I, f p = p.1.2 • flatFaceRayMean 0 (flatFaceRadialD f) p := by
  rintro ⟨⟨t,r⟩,n⟩ hp
  let J := (fun s : ℝ => t-s) ⁻¹' I
  have hJ : IsOpen J := hI.preimage (continuous_const.sub continuous_id)
  have hord : OrdConnected J := (hc.affine_preimage (AffineMap.const ℝ ℝ t - AffineMap.id ℝ ℝ)).ordConnected
  have ht : t ∈ I := hp.1
  have hr : r ∈ J := hp.2
  have hInt := hord.uIcc_subset (show 0 ∈ J by simpa [J] using ht) hr
  have hdf := flatFaceRadialD_smooth (m := 0) hI hf
  have hSlice : ContinuousOn (fun s => flatFaceRadialD f ((t,s),n)) J :=
    hdf.continuousOn.comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
      (fun _ hs => ⟨ht,hs⟩)
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => f ((t,s),n)) (f' := fun s => flatFaceRadialD f ((t,s),n))
    (fun s hs => by
      have hm : ((t,s),n) ∈ flatFaceRayRegion I := ⟨ht,hInt hs⟩
      exact flatFaceRadialD_hasDerivAt
        ((hf.contDiffAt ((flatFaceRayRegion_isOpen hI).mem_nhds hm)).differentiableAt one_ne_zero))
    ((hSlice.mono hInt).intervalIntegrable)
  rw [h0 t ht n, sub_zero] at hEq
  have hMean := flatFaceRayMean_eq_integral 0 (flatFaceRadialD f) t r n
  simpa only [Nat.zero_add, pow_one, pow_zero, one_smul] using hEq.symm.trans
    (by simpa only [Nat.zero_add, pow_one, pow_zero, one_smul] using hMean.symm)

def flatFaceRayQuadraticCore (f : FlatFaceRayPoint → E) : FlatFaceRayPoint → E :=
  flatFaceRayMean 1 (flatFaceRayMean 0 (flatFaceRadialD (flatFaceRadialD f)))

/-- Vanishing of the first jet removes the apparent second-order pole
on the signed ray, with the parameters carried throughout the division. -/
theorem flatFaceRayQuadraticCore_smooth {I : Set ℝ} (hI : IsOpen I) (hc : Convex ℝ I)
    {m : ℕ} {f : FlatFaceRayPoint → E} (hf : ContDiffOn ℝ (m+2 : ℕ) f (flatFaceRayRegion I)) :
    ContDiffOn ℝ m (flatFaceRayQuadraticCore f) (flatFaceRayRegion I) :=
  flatFaceRayMean_smooth hI hc (flatFaceRayMean_smooth hI hc
    (flatFaceRadialD_smooth hI (flatFaceRadialD_smooth hI hf)))

theorem flatFaceRayQuadraticCore_factor {I : Set ℝ} (hI : IsOpen I) (hc : Convex ℝ I)
    {f : FlatFaceRayPoint → E} (hf : ContDiffOn ℝ 2 f (flatFaceRayRegion I))
    (h0 : ∀ t ∈ I, ∀ n : Space3, f ((t,0),n) = 0)
    (h1 : ∀ t ∈ I, ∀ n : Space3, flatFaceRadialD f ((t,0),n) = 0) :
    ∀ p ∈ flatFaceRayRegion I, f p = p.1.2^2 • flatFaceRayQuadraticCore f p := by
  intro p hp
  have ha := flatFaceRay_firstFactor hI hc (hf.of_le (by norm_num)) h0 p hp
  have hb := flatFaceRay_firstFactor hI hc (flatFaceRadialD_smooth (m := 1) hI hf) h1
  rw [ha]
  unfold flatFaceRayQuadraticCore
  change p.1.2 • (∫ s in (0 : ℝ)..1, s^0 • flatFaceRadialD f (flatFaceRayScale (p,s))) =
    p.1.2^2 • (∫ s in (0 : ℝ)..1,
      s^1 • flatFaceRayMean 0 (flatFaceRadialD (flatFaceRadialD f)) (flatFaceRayScale (p,s)))
  rw [intervalIntegral.integral_congr (g := fun s =>
    p.1.2 • (s • flatFaceRayMean 0 (flatFaceRadialD (flatFaceRadialD f)) (flatFaceRayScale (p,s))))]
  · simp only [pow_one, pow_two, ← smul_smul]
    rw [intervalIntegral.integral_smul]
  · intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := by simpa using hs
    simp only [pow_zero, one_smul]
    rw [hb _ (flatFaceRayScale_mem hc hp hs'), smul_smul]
    have hm : (flatFaceRayScale (p,s)).1.2 = p.1.2*s := mul_comm _ _
    rw [hm]

end QG.Scalar.Laboratory
