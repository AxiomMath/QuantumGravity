import QG.Scalar.Fields.Slices.SliceAuxiliaryCoefficient
import QG.Scalar.Fields.Slices.TranslatedCompactLoad

/-! Joint time and translation smoothness of the actual compact Euler
source after applying the elliptic test operator to its coefficients. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology BoundedContinuousFunction

namespace QG.Scalar.Fields
open ScalarModel QG.Geometry Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

private local instance auxiliaryNormed : NormedAddCommGroup (Auxiliary 2) := inferInstance
private local instance auxiliarySpace : NormedSpace ℝ (Auxiliary 2) := inferInstance

private def sliceSpatialLap (w : Function4) : Function4 :=
  fun p => ∑ i : Axis, d4 (d4 w i.succ) i.succ p

private theorem smooth_d4 {w : Function4} (hw : ContDiff ℝ ∞ w) (i : Index) :
    ContDiff ℝ ∞ (d4 w i) :=
  (hw.fderiv_right (by simp)).clm_apply contDiff_const

private theorem smooth_sliceSpatialLap {w : Function4} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (sliceSpatialLap w) :=
  ContDiff.sum fun i _ => smooth_d4 (smooth_d4 hw i.succ) i.succ

private theorem spatial_d4_on_slice {w : Function4} (hw : ContDiff ℝ ∞ w)
    (t : ℝ) (r : Space3) (i : Axis) :
    d4 w i.succ (t,r) = partialD (fun s => w (t,s)) i r := by
  let B := ContinuousLinearMap.inr ℝ ℝ Space3
  have he : HasFDerivAt (fun s : Space3 => (t,s)) B r :=
    (hasFDerivAt_const t r).prodMk (hasFDerivAt_id r)
  have h := ((hw.differentiable (by simp) (t,r)).hasFDerivAt.comp r he).fderiv
  exact (congrArg (fun L : Space3 →L[ℝ] ℝ => L (axis i)) h).symm

private theorem sliceSpatialLap_at {w : Function4} (hw : ContDiff ℝ ∞ w)
    (t : ℝ) (r : Space3) :
    sliceSpatialLap w (t,r) = grad2 (fun s => w (t,s)) r := by
  unfold sliceSpatialLap grad2
  apply Finset.sum_congr rfl
  intro i _
  rw [spatial_d4_on_slice (smooth_d4 hw i.succ)]
  congr 1
  exact funext fun s => spatial_d4_on_slice hw t s i

private theorem sliceSpatialLap_zero_off {w : Function4} {K : Set ScalarModel.Four}
    (hK : IsClosed K) (hw : ∀ p ∉ K, w p = 0) (p : ScalarModel.Four) (hp : p ∉ K) :
    sliceSpatialLap w p = 0 := by
  have hz {u : Function4} (hu : ∀ q ∉ K, u q = 0) (i : Index) (q : ScalarModel.Four) (hq : q ∉ K) :
      d4 u i q = 0 := by
    have he : u =ᶠ[𝓝 q] (fun _ => 0) :=
      Filter.mem_of_superset (hK.isOpen_compl.mem_nhds hq) fun r hr => hu r hr
    unfold d4
    rw [he.fderiv_eq]
    simp
  exact Finset.sum_eq_zero fun i _ => hz (hz hw i.succ) i.succ p hp

private def sliceEllipticCoefficient (w : Function4) : Function4 :=
  w - sliceSpatialLap w + sliceSpatialLap (sliceSpatialLap w)

private theorem sliceEllipticCoefficient_at {w : Function4} (hw : ContDiff ℝ ∞ w)
    (t : ℝ) (a : Test) (ha : ∀ r, a r = w (t,r)) (r : Space3) :
    sliceEllipticCoefficient w (t,r) = ellipticTest a r := by
  have h : (fun s => w (t,s)) = (a : Space3 → ℝ) := funext fun s => (ha s).symm
  have h₁ : (fun s => sliceSpatialLap w (t,s)) = ⇑(testLap a) := by
    funext s
    rw [sliceSpatialLap_at hw, h, testLap_apply]
  have h₂ : sliceSpatialLap (sliceSpatialLap w) (t,r) = testLap (testLap a) r := by
    rw [sliceSpatialLap_at (smooth_sliceSpatialLap hw), h₁, testLap_apply (testLap a)]
  change w (t,r) - sliceSpatialLap w (t,r) + sliceSpatialLap (sliceSpatialLap w) (t,r) = _
  rw [← ha r, congrFun h₁ r, h₂]
  rfl

/-- The elliptic strong load for the Euler source has a jointly smooth
translated family. Its translation law uses the same auxiliary shift
as the stationary solver. Its time support is the original projection. -/
theorem physicalSlice_elliptic_load_orbit {c : Constants} (B : StationaryEnergy c)
    {y : ℝ → Amp} {I : Set ℝ} (hI : IsOpen I)
    (hfields : Canonical.RegularSlices.SmoothFields B.lift y I)
    (hy : ∀ t ∈ I, inBall B.radius (y t) ∧ SmoothEnergy (y t))
    {g : Metric4} {φ : Function4} {J : Source} (hJ : CompleteSource g φ I J) :
    ∃ S : ScalarModel.Four → (Auxiliary 2 →L[ℝ] ℝ), ContDiff ℝ ∞ S ∧
      (∀ t x u, S (t,x) u = S (t,0) (auxShift x u)) ∧
      (∀ t ∉ Prod.fst '' locus J, ∀ x, S (t,x) = 0) ∧
      (∀ t ∈ I,
        let ρ := fun r => massElement (liftMetric c (y t) (B.lift (y t)) r)
        ∀ (hm : ∀ i j, Integrable (sliceWeight J t ρ i j))
          (hs : Integrable (sliceScalarWeight J t ρ)) (b : TestAux),
          S (t,0) (includeAux 2 b) =
            strongSliceLoad B J t ρ hm hs (coordinates 2 (y t)) (0,includeAux 2 (ellipticAux b))) := by
  classical
  let C := Prod.snd '' locus J
  have hK : IsCompact (locus J) := hJ.1.1.union hJ.2.1
  have hC : IsCompact C := hK.image continuous_snd
  let w (i : AuxiliarySlot) (p : ScalarModel.Four) := sliceAuxiliaryValueCoefficient B (y p.1) J p.1 i p.2
  let v (i : AuxiliarySlot) := sliceEllipticCoefficient (w i)
  have hw := smooth_sliceAuxiliaryCoefficients B hI hfields hy hJ
  have hV (i : AuxiliarySlot) : ContDiff ℝ ∞ (v i) :=
    ((hw i).1.sub (smooth_sliceSpatialLap (hw i).1)).add
      (smooth_sliceSpatialLap (smooth_sliceSpatialLap (hw i).1))
  have hz (i : AuxiliarySlot) (p : ScalarModel.Four) (hp : p ∉ locus J) : v i p = 0 := by
    have hL : ∀ q ∉ locus J, sliceSpatialLap (w i) q = 0 :=
      sliceSpatialLap_zero_off hK.isClosed (hw i).2
    change w i p - sliceSpatialLap (w i) p + sliceSpatialLap (sliceSpatialLap (w i)) p = 0
    rw [show w i p = 0 from (hw i).2 p hp, hL p hp, sliceSpatialLap_zero_off hK.isClosed hL p hp]
    simp
  have hzC (i : AuxiliarySlot) (t : ℝ) (r : Space3) (hr : r ∉ C) : v i (t,r) = 0 :=
    hz i (t,r) (fun h => hr (mem_image_of_mem Prod.snd h))
  let S (p : ScalarModel.Four) : Auxiliary 2 →L[ℝ] ℝ := ∑ i, (translatedCompactLoad (hV i) hC p).comp
    (scalarDerivativeBCF [] (by simp) ∘L slot i)
  have hS : ContDiff ℝ ∞ S := ContDiff.sum fun i _ =>
    (translatedCompactLoad_contDiff (hV i) hC (hzC i)).clm_comp contDiff_const
  have hApply (p : ScalarModel.Four) (u : Auxiliary 2) :
      S p u = ∑ i, ∫ r, v i (p.1,r-p.2) * auxiliarySlot (realizeAux u) i r := by
    simp only [S, sum_apply, ContinuousLinearMap.comp_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [translatedCompactLoad_apply (hV i) hC (hzC i)]
    simp only [auxiliarySlot_realizeAux]
  refine ⟨S,hS,?_,?_,?_⟩
  · intro t x u
    rw [hApply,hApply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [auxiliarySlot_realizeAux_shift, sub_zero]
    convert integral_sub_right_eq_self (μ := volume)
      (fun r => v i (t,r) * auxiliarySlot (realizeAux u) i (r + x)) x using 1
    congr 1
    funext r
    rw [sub_add_cancel]
  · intro t ht x
    apply ContinuousLinearMap.ext
    intro u
    rw [hApply,zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    have h : ∀ r, v i (t,r-x) = 0 :=
      fun r => hz i (t,r-x) (fun h => ht (mem_image_of_mem Prod.fst h))
    simp only [h,zero_mul,integral_zero]
  · intro t ht ρ hm hs b
    obtain ⟨a,_,ha⟩ := continuous_sliceAuxiliaryCoefficients B hI hfields hy hJ
    have hs' : S (t,0) (includeAux 2 b) = ellipticAuxiliaryCoefficientLoad (a t) (includeAux 2 b) := by
      rw [hApply]
      simp only [ellipticAuxiliaryCoefficientLoad, sum_apply, ContinuousLinearMap.comp_apply]
      apply Finset.sum_congr rfl
      intro i _
      simp only [auxiliarySlot_realizeAux]
      let q := ellipticTest (a t i)
      let bcf := scalarDerivativeBCF [] (by simp) (slot i (includeAux 2 b))
      change (∫ r, v i (t,r-0) * bcf r) = ∫ r, q.toLp 1 volume r * bcf r
      apply integral_congr_ae
      filter_upwards [q.coeFn_toLp 1 volume] with r hr
      have he : v i (t,r) = q r :=
        sliceEllipticCoefficient_at (hw i).1 t (a t i) (ha t i) r
      rw [sub_zero, hr, he]
    rw [hs', ellipticAuxiliaryCoefficientLoad_test,
      strongSliceLoad_aux_spatial_coefficients B hJ t (hy t ht).1 (hy t ht).2]
    simp_rw [ha]

end QG.Scalar.Fields
