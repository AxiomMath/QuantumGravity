import QG.Scalar.Fields.Slices.SliceSourcedLoad
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Smoothness in the dual norm of the exact elliptically tested load
of coefficients with a compact spatial carrier on each interior strip. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology BoundedContinuousFunction

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet
open private sliceSpatialLap smooth_sliceSpatialLap sliceSpatialLap_zero_off
  sliceEllipticCoefficient sliceEllipticCoefficient_at from QG.Scalar.Fields.Slices.SliceSourcedLoad
open private ellipticTestCLM ellipticTestCLM_apply from QG.Scalar.Fields.Slices.SliceAuxiliaryCoefficient

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

private local instance auxiliaryNormed : NormedAddCommGroup (Auxiliary 2) := inferInstance
private local instance auxiliarySpace : NormedSpace ℝ (Auxiliary 2) := inferInstance

/-- A fixed compact spatial carrier is needed only locally in time.
On each such neighborhood the extended operator is the exact load
obtained by putting the elliptic test operator on the coefficient. -/
theorem contDiffOn_ellipticAuxiliaryCoefficientLoad_orbit_of_locally_compact
    {I : Set ℝ} (hI : IsOpen I) {g : AuxiliarySlot → ScalarModel.Four → ℝ}
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (I ×ˢ univ))
    (hc : ∀ t ∈ I, ∃ U ∈ 𝓝 t, ∃ K : Set Space3, IsCompact K ∧
      ∀ i s r, s ∈ U → r ∉ K → g i (s,r) = 0)
    {a : ℝ → AuxiliarySlot → Test} (ha : ∀ t ∈ I, ∀ i r, a t i r = g i (t,r)) :
    ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => (ellipticAuxiliaryCoefficientLoad (a p.1)).comp
      (auxShift (-p.2)).toContinuousLinearMap) (I ×ˢ univ) := by
  rintro ⟨t,x⟩ ht
  obtain ⟨U,hU,K,hK,hz⟩ := hc t ht.1
  obtain ⟨R,hR,hB⟩ := Metric.mem_nhds_iff.mp (inter_mem (hI.mem_nhds ht.1) hU)
  let β : ContDiffBump t := ⟨R/4,R/2,by positivity,by linarith⟩
  have hβ : tsupport β ⊆ I ∩ U := by
    rw [β.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show R / 2 < R by linarith)).trans hB
  let w (i : AuxiliarySlot) (p : ScalarModel.Four) := β p.1 * g i p
  have hw (i : AuxiliarySlot) : ContDiff ℝ ∞ (w i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p.1 ∈ I
    · exact (β.contDiff.comp contDiff_fst).contDiffAt.mul
        ((hg i).contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨hp,mem_univ _⟩))
    · have hN : ∀ᶠ q : ScalarModel.Four in 𝓝 p, q.1 ∉ tsupport β :=
        continuous_fst.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds
          (show p.1 ∉ tsupport β from fun h => hp (hβ h).1))
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hN.mono fun q hq => by
        have hb : β q.1 = 0 := Function.notMem_support.mp (fun hx => hq (subset_closure hx))
        simp only [w,hb,zero_mul])
  have hwz (i : AuxiliarySlot) (p : ScalarModel.Four) (hp : p.2 ∉ K) : w i p = 0 := by
    by_cases h : p.1 ∈ tsupport β
    · exact mul_eq_zero.mpr (Or.inr (hz i p.1 p.2 (hβ h).2 hp))
    · exact mul_eq_zero.mpr (Or.inl (Function.notMem_support.mp (fun hx => h (subset_closure hx))))
  let v (i : AuxiliarySlot) := sliceEllipticCoefficient (w i)
  have hv (i : AuxiliarySlot) : ContDiff ℝ ∞ (v i) :=
    ((hw i).sub (smooth_sliceSpatialLap (hw i))).add
      (smooth_sliceSpatialLap (smooth_sliceSpatialLap (hw i)))
  let C : Set ScalarModel.Four := univ ×ˢ K
  have hC : IsClosed C := isClosed_univ.prod hK.isClosed
  have hwC (i : AuxiliarySlot) : ∀ p ∉ C, w i p = 0 :=
    fun p hp => hwz i p (fun h => hp ⟨mem_univ _,h⟩)
  have hvz (i : AuxiliarySlot) (s : ℝ) (r : Space3) (hr : r ∉ K) : v i (s,r) = 0 := by
    have hp : (s,r) ∉ C := fun h => hr h.2
    have h₁ := sliceSpatialLap_zero_off hC (hwC i)
    have h₂ := sliceSpatialLap_zero_off hC h₁
    change w i (s,r) - sliceSpatialLap (w i) (s,r) + sliceSpatialLap (sliceSpatialLap (w i)) (s,r) = 0
    rw [hwC i _ hp,h₁ _ hp,h₂ _ hp,sub_zero,add_zero]
  let S (p : ScalarModel.Four) : Auxiliary 2 →L[ℝ] ℝ := ∑ i, (translatedCompactLoad (hv i) hK (p.1,-p.2)).comp
    (scalarDerivativeBCF [] (by simp) ∘L slot i)
  have hS : ContDiff ℝ ∞ S := by
    apply ContDiff.sum
    intro i _
    exact ((translatedCompactLoad_contDiff (hv i) hK (hvz i)).comp
      (contDiff_fst.prodMk contDiff_snd.neg)).clm_comp contDiff_const
  apply ContDiffAt.contDiffWithinAt
  apply (hS.contDiffAt (x := (t,x))).congr_of_eventuallyEq
  have hNear : ∀ᶠ p : ScalarModel.Four in 𝓝 (t,x), p.1 ∈ Metric.ball t β.rIn :=
    continuous_fst.continuousAt.eventually (Metric.ball_mem_nhds _ β.rIn_pos)
  apply hNear.mono
  rintro ⟨s,y⟩ hs
  have hβ₁ : β s = 1 := β.one_of_mem_closedBall (Metric.ball_subset_closedBall hs)
  have hsI : s ∈ I := (hβ (subset_closure (Function.mem_support.mpr (by rw [hβ₁]; norm_num)))).1
  apply ContinuousLinearMap.ext
  intro u
  symm
  simp only [S,ellipticAuxiliaryCoefficientLoad,sum_apply,ContinuousLinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [translatedCompactLoad_apply (hv i) hK (hvz i)]
  let q := ellipticTest (a s i)
  change (∫ r, v i (s,r - -y) * scalarDerivativeBCF [] (by simp) (slot i u) r) =
    ∫ r, (ellipticTestCLM (a s i)).toLp 1 volume r *
      scalarDerivativeBCF [] (by simp) (slot i (auxShift (-y) u)) r
  have hF (a : Auxiliary 2) (r : Space3) :
      scalarDerivativeBCF [] (by simp) (slot i a) r = auxiliarySlot (realizeAux a) i r :=
    (congrFun (auxiliarySlot_realizeAux a i) r).symm
  simp_rw [hF]
  simp only [ellipticTestCLM_apply,auxiliarySlot_realizeAux_shift]
  let f := auxiliarySlot (realizeAux u) i
  have he : (∫ r, v i (s,r - -y) * f r) = ∫ r, v i (s,r) * f (r + -y) := by
    convert integral_sub_right_eq_self (μ := volume) (fun r => v i (s,r) * f (r + -y)) (-y) using 1
    congr 1
    funext r
    rw [sub_add_cancel]
  rw [he]
  apply integral_congr_ae
  filter_upwards [q.coeFn_toLp 1 volume] with r hr
  have hsection (z : Space3) : a s i z = w i (s,z) := by
    rw [ha s hsI i z]
    change g i (s,z) = β s * g i (s,z)
    rw [hβ₁,one_mul]
  rw [hr]
  exact congrArg (fun z : ℝ => z * f (r + -y))
    (sliceEllipticCoefficient_at (hw i) s (a s i) hsection r)

theorem contDiffOn_ellipticAuxiliaryCoefficientLoad_of_locally_compact
    {I : Set ℝ} (hI : IsOpen I) {g : AuxiliarySlot → ScalarModel.Four → ℝ}
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (I ×ˢ univ))
    (hc : ∀ t ∈ I, ∃ U ∈ 𝓝 t, ∃ K : Set Space3, IsCompact K ∧
      ∀ i s r, s ∈ U → r ∉ K → g i (s,r) = 0)
    {a : ℝ → AuxiliarySlot → Test} (ha : ∀ t ∈ I, ∀ i r, a t i r = g i (t,r)) :
    ContDiffOn ℝ ∞ (fun t => ellipticAuxiliaryCoefficientLoad (a t)) I := by
  have h := contDiffOn_ellipticAuxiliaryCoefficientLoad_orbit_of_locally_compact hI hg hc ha
  have h' := h.comp (contDiff_id.prodMk (contDiff_const (c := (0 : Space3)))).contDiffOn
    (fun _ ht => ⟨ht,mem_univ _⟩)
  apply h'.congr
  intro t _
  apply ContinuousLinearMap.ext
  intro u
  simp only [Function.comp_apply,neg_zero,ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap,ellipticAuxiliaryCoefficientLoad,sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply BoundedContinuousFunction.ext
  intro x
  have he := (auxiliarySlot_realizeAux_shift 0 x u i).trans (congrArg
    (auxiliarySlot (realizeAux u) i) (add_zero x))
  simpa only [auxiliarySlot_realizeAux] using he.symm

end QG.Scalar.Fields
