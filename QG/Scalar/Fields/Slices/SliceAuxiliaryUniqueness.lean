import QG.Scalar.Fields.Slices.SliceSourcedRestoration
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Uniqueness of the strong auxiliary correction, tested against compact spatial loads. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Geometry

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

private def sliceSlotLoad (i : AuxiliarySlot) (f : Test) : FieldInput →L[ℝ] ℝ :=
  weightedValue f f.integrable ∘L scalarDerivativeBCF [] (by simp) ∘L slot i ∘L
    ContinuousLinearMap.snd ℝ Phase (Auxiliary 2)

private theorem sliceSlotLoad_elliptic (i : AuxiliarySlot) (f : Test) :
    SliceEllipticLoad (sliceSlotLoad i f) := by
  classical
  apply sliceEllipticLoad_of_spatial_tests _ (Pi.single i f)
  intro b
  change weightedValue f f.integrable (scalarDerivativeBCF [] (by simp)
    (slot i (includeAux 2 b))) = _
  rw [slot_test]
  change (∫ r, f r * scalarDerivativeBCF [] (by simp) (includeScalar 2 (testSlot i b)) r) = _
  simp only [scalarDerivativeBCF_test, spatialDerivative, List.foldr_nil]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem sliceSlotLoad_separates {u : Auxiliary 2}
    (h : ∀ i f, sliceSlotLoad i f (0,u) = 0) : u = 0 := by
  have hz (i : AuxiliarySlot) : slot i u = 0 := by
    let F := scalarDerivativeBCF [] (by simp) (slot i u)
    have haf : ∀ᵐ x ∂(volume : Measure Space3), F x = 0 := by
      apply ae_eq_zero_of_integral_contDiff_smul_eq_zero F.continuous.locallyIntegrable
      intro g hg hgc
      let f := hgc.toSchwartzMap hg
      change (∫ x, f x * F x) = 0
      exact h i f
    have hF : (F : Space3 → ℝ) = 0 :=
      Measure.eq_of_ae_eq haf F.continuous continuous_zero
    apply scalar_ext
    intro x
    rw [map_zero]
    exact congrFun hF x
  rw [← assembleAux_slot u, show (fun i => slot i u) = fun _ => 0 from funext hz]
  exact Prod.ext (Prod.ext rfl (map_zero assembleVector)) (Prod.ext rfl (map_zero assembleVector))

/-- On the same source-independent subball as the strong adjoint inverse,
the strong stationary auxiliary Hessian has trivial kernel. -/
theorem stationarySlice_auxiliary_hessian_injective {c : Constants} (B : StationaryEnergy c) :
    ∃ r > 0, r ≤ B.radius ∧ ∀ {y : Amp}, inBall r y → SmoothEnergy y →
      let p : FieldInput := (coordinates 2 y,B.w (coordinates 2 y))
      Function.Injective (fun a : Auxiliary 2 => fun u : Auxiliary 2 =>
        fderiv ℝ (fderiv ℝ B.A) p (0,u) (0,a)) := by
  obtain ⟨r,hr,hrB,hInverse⟩ := stationarySlice_aux_adjoint_near_vacuum B
  refine ⟨r,hr,hrB,?_⟩
  intro y hy hys p a b h
  let H := fderiv ℝ (fderiv ℝ B.A) p
  have hyp : inBall B.radius y := ⟨hy.1,hy.2.trans_le hrB⟩
  have hp : p ∈ Metric.ball (0 : FieldInput) (2 * B.radius) := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    exact (max_le ((coordinates_norm_le_xNorm hyp.1).trans (le_add_of_nonneg_right (norm_nonneg _)))
      (le_add_of_nonneg_left (xNorm_nonneg 2 y))).trans_lt (B.graph_in_action y hyp)
  have hD : ContDiffAt ℝ 2 B.A p := (B.action_analytic p hp).contDiffAt
  have hSymm := hD.isSymmSndFDerivAt (by simp)
  apply sub_eq_zero.mp
  apply sliceSlotLoad_separates
  intro i f
  obtain ⟨a',ha'⟩ := hInverse hy hys (sliceSlotLoad i f) (sliceSlotLoad_elliptic i f)
  change sliceSlotLoad i f (0,a-b) = 0
  rw [← ha' (a-b), hSymm.eq (0,a-b) (0,a')]
  change H (0,a') (0,a-b) = 0
  rw [show ((0 : Phase),a-b) = ((0 : Phase),a)-((0 : Phase),b) from Prod.ext (sub_zero (0 : Phase)).symm rfl,
    map_sub, sub_eq_zero]
  exact congrFun h a'

/-- A strong chart direction with the same free component and forced
auxiliary equation is the restored stationary direction. -/
theorem stationarySlice_chartDirection_eq_of_auxiliary {c : Constants} (B : StationaryEnergy c) :
    ∃ r > 0, r ≤ B.radius ∧ ∀ {y v : Amp}, inBall r y → SmoothEnergy y → SmoothEnergy v →
      let q := coordinates 2 y
      let p : FieldInput := (q,B.w q)
      let H := fderiv ℝ (fderiv ℝ B.A) p
      ∀ (L : FieldInput →L[ℝ] ℝ) (a : Auxiliary 2) (V : FieldInput),
        V.1 = coordinates 2 v →
        (∀ u : Auxiliary 2, H (0,a) (0,u) = L (0,u)) →
        (∀ u : Auxiliary 2, H V (0,u) = L (0,u)) →
        V = stationarySliceChartDirection B y v + ((0,a) : FieldInput) := by
  obtain ⟨r,hr,hrB,hUnique⟩ := stationarySlice_auxiliary_hessian_injective B
  refine ⟨r,hr,hrB,?_⟩
  intro y v hy hys hv q p H L a V hV ha hEq
  have hyB : inBall B.radius y := ⟨hy.1,hy.2.trans_le hrB⟩
  have hp : p ∈ Metric.ball (0 : FieldInput) (2 * B.radius) := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    exact (max_le ((coordinates_norm_le_xNorm hyB.1).trans (le_add_of_nonneg_right (norm_nonneg _)))
      (le_add_of_nonneg_left (xNorm_nonneg 2 y))).trans_lt (B.graph_in_action y hyB)
  have hD : ContDiffAt ℝ 2 B.A p := (B.action_analytic p hp).contDiffAt
  have hSymm := hD.isSymmSndFDerivAt (by simp)
  let w := fderiv ℝ B.w q (coordinates 2 v)
  have hsplit : V = stationarySliceChartDirection B y v + ((0,V.2-w) : FieldInput) := by
    apply Prod.ext
    · change V.1 = coordinates 2 v + 0
      rw [add_zero]
      exact hV
    · change V.2 = w + (V.2-w)
      abel
  have hMatch : V.2 - w = a := by
    apply hUnique hy hys
    funext u
    change H (0,u) (0,V.2-w) = H (0,u) (0,a)
    rw [hSymm.eq (0,u) (0,V.2-w), hSymm.eq (0,u) (0,a), ha u]
    have hres := hEq u
    rw [hsplit, map_add, add_apply] at hres
    have hzero : H (stationarySliceChartDirection B y v) (0,u) = 0 :=
      stationaryChart_auxiliary_hessian B hyB hys hv u
    rwa [hzero, zero_add] at hres
  rw [hsplit,hMatch]

/-- The smooth Euler correction and pointwise strong chart identification
hold together on one source-independent subball. -/
theorem stationarySlice_smooth_euler_chart_identification {c : Constants} (B : StationaryEnergy c) :
    ∃ r > 0, r ≤ B.radius ∧ ∀ {y : ℝ → Amp} {I : Set ℝ}, IsOpen I →
      Canonical.RegularSlices.SmoothFields B.lift y I →
      (∀ t ∈ I, inBall r (y t) ∧ SmoothEnergy (y t)) →
      (∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) →
      ∀ {g : Metric4} {φ : Function4} {J : Source}, CompleteSource g φ I J →
      ∃ a : ℝ → Auxiliary 2, ContDiffOn ℝ ∞ a I ∧
        ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => auxShift p.2 (a p.1)) (I ×ˢ univ) ∧
        (∀ i : AuxiliarySlot, ContDiffOn ℝ ∞
          (fun p : ScalarModel.Four => auxiliarySlot (realizeAux (a p.1)) i p.2) (I ×ˢ univ)) ∧
        (∀ t ∉ Prod.fst '' locus J, a t = 0) ∧
        ∀ t ∈ I,
          let q := coordinates 2 (y t)
          let p : FieldInput := (q,B.w q)
          let H := fderiv ℝ (fderiv ℝ B.A) p
          let ρ := fun r => massElement (liftMetric c (y t) (B.lift (y t)) r)
          ∀ (hm : ∀ i j, Integrable (sliceWeight J t ρ i j))
            (hs : Integrable (sliceScalarWeight J t ρ)),
            let L := strongSliceLoad B J t ρ hm hs q
            (∀ u : Auxiliary 2, H (0,a t) (0,u) = L (0,u)) ∧
            ∀ (v : Amp), SmoothEnergy v → ∀ V : FieldInput, V.1 = coordinates 2 v →
              (∀ u : Auxiliary 2, H V (0,u) = L (0,u)) →
              V = stationarySliceChartDirection B (y t) v + ((0,a t) : FieldInput) := by
  obtain ⟨r₁,h₁,h₁B,hCorrection⟩ := stationarySlice_smooth_euler_correction B
  obtain ⟨r₂,h₂,_,hIdentify⟩ := stationarySlice_chartDirection_eq_of_auxiliary B
  refine ⟨min r₁ r₂,lt_min h₁ h₂,(min_le_left ..).trans h₁B,?_⟩
  intro y I hI hfields hy hcoords g φ J hJ
  have hy₁ (t : ℝ) (ht : t ∈ I) : inBall r₁ (y t) ∧ SmoothEnergy (y t) :=
    ⟨⟨(hy t ht).1.1,(hy t ht).1.2.trans_le (min_le_left ..)⟩,(hy t ht).2⟩
  obtain ⟨a,ha,hao,has,haz,haux⟩ := hCorrection hI hfields hy₁ hcoords hJ
  refine ⟨a,ha,hao,has,haz,?_⟩
  intro t ht q p H ρ hm hs L
  have hAux := haux t ht hm hs
  have hy₂ : inBall r₂ (y t) := ⟨(hy t ht).1.1,(hy t ht).1.2.trans_le (min_le_right ..)⟩
  exact ⟨hAux,fun v hv V hV hEq =>
    hIdentify hy₂ (hy t ht).2 hv L (a t) V hV hAux hEq⟩

end QG.Scalar.Fields
