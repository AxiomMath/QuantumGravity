import QG.Scalar.Fields.Slices.SliceDualNearVacuum
import QG.Scalar.Geometry.Flow.SliceSmooth
import QG.Scalar.Geometry.Flow.EinsteinFlow
import QG.Scalar.Fields.Slices.SliceDualContinuity
import QG.Scalar.Fields.Slices.SliceMovingLoad
import QG.Scalar.Fields.Slices.SliceAuxiliaryCoefficient
import QG.Scalar.Fields.Slices.SliceFreeObservationFamily

/-! Ordinary strong continuity and compact time support of the canonical
slice representative on the matched stationary Einstein branch. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

/-- On a common near-vacuum radius the actual slice dual varies continuously
in the ordinary one-particle space and is zero off the compact time projection. -/
theorem physicalSliceDual_continuous_near_vacuum {c : Constants} (B : StationaryEnergy c) :
    ∃ r > 0, r ≤ B.radius ∧ ∀ {x : Realized c} (e : Canonical.Background x), e.radius ≤ r →
      (∀ y, inBall e.radius y → SmoothEnergy y → e.lift y = B.lift y) →
      ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
      ContinuousOn (coordinates 2 ∘ Canonical.segment e d i) (interior d i) →
      Canonical.RegularSlices.SmoothFields B.lift (Canonical.segment e d i) (interior d i) →
      ∀ {g : Metric4} {φ : Function4} {J : Source}, CompleteSource g φ (interior d i) J →
      ∃ f : ℝ → Amp, Canonical.SliceDual e d i J f ∧
        (∀ t, Amplitude (f t)) ∧ Continuous (fun t => ampLp (f t)) ∧
        (∀ t ∉ Prod.fst '' locus J, f t = 0) := by
  obtain ⟨ra, hra, hraB, hA⟩ := stationarySlice_adjoint_near_vacuum B
  obtain ⟨rc, hrc, _, hC⟩ := stationarySlice_labelVariation_continuous B
  refine ⟨min ra rc, lt_min hra hrc, (min_le_left ..).trans hraB, ?_⟩
  intro x e hr hlift d i hd hi hq hfields g φ J hJ
  classical
  let I := interior d i
  let y := Canonical.segment e d i
  have heB : e.radius ≤ B.radius := hr.trans ((min_le_left ..).trans hraB)
  have hy (t : ℝ) (ht : t ∈ I) := segment_branch e hd hi ht
  have hyB (t : ℝ) (ht : t ∈ I) : inBall B.radius (y t) ∧ SmoothEnergy (y t) :=
    ⟨⟨(hy t ht).ball.1, (hy t ht).ball.2.trans_le heB⟩, (hy t ht).smooth⟩
  have hyc (t : ℝ) (ht : t ∈ I) : inBall rc (y t) ∧ SmoothEnergy (y t) :=
    ⟨⟨(hy t ht).ball.1, (hy t ht).ball.2.trans_le (hr.trans (min_le_right ..))⟩, (hy t ht).smooth⟩
  let ρ (t : ℝ) (r : Space3) := massElement (liftMetric c (y t) (B.lift (y t)) r)
  have hw (t : ℝ) (ht : t ∈ I) := completeSource_sliceWeights_integrable (t := t) hJ
    (physicalSliceDensity_continuous B (hyB t ht).1 (hyB t ht).2)
  let L (t : ℝ) : FieldInput →L[ℝ] ℝ :=
    if ht : t ∈ I then strongSliceLoad B J t (ρ t) (hw t ht).1 (hw t ht).2 (coordinates 2 (y t))
    else 0
  let V (t : ℝ) : Label →ₗ[ℝ] ℝ :=
    if ht : t ∈ I then physicalSliceVariation B J t (ρ t) (hw t ht).1 (hw t ht).2 (coordinates 2 (y t))
    else 0
  have hI : IsOpen I := isOpen_Ioo
  obtain ⟨a, ha, haeq⟩ := continuous_sliceAuxiliaryCoefficients B hI hfields hyB hJ
  let S (t : ℝ) := ellipticAuxiliaryCoefficientLoad (a t)
  have hS : Continuous S := continuous_ellipticAuxiliaryCoefficientLoad.comp ha
  have hp (t : ℝ) (ht : t ∈ I) (b : TestAux) :
      S t (includeAux 2 b) = L t (0,includeAux 2 (ellipticAux b)) := by
    change ellipticAuxiliaryCoefficientLoad (a t) (includeAux 2 b) = _
    rw [show L t = _ from dite_eq_left ht,
      strongSliceLoad_aux_spatial_coefficients B hJ t (hyB t ht).1 (hyB t ht).2,
      ellipticAuxiliaryCoefficientLoad_test]
    simp_rw [haeq]
    rfl
  have hD := strongSliceLoad_free_time_continuous B hI hfields hyB hJ L
    (fun t ht => ⟨(hw t ht).1, (hw t ht).2, dite_eq_left ht⟩)
  have hU := hC hyc hq L S hp hS.continuousOn hD
  refine slice_dual_continuous_of_label_variation e hd hi hJ V ?_ ?_ ?_
  · intro t ht z
    rw [show V t = _ from dite_eq_left ht]
    exact sliceReading_hasDerivAt_of_matched e B heB hlift (hy t ht).ball (hy t ht).smooth J t z _ _
  · intro t ht
    rw [show V t = _ from dite_eq_left ht]
    have hya : inBall ra (y t) :=
      ⟨(hy t ht).ball.1, (hy t ht).ball.2.trans_le (hr.trans (min_le_left ..))⟩
    exact physicalSliceVariation_bound_of_adjoint B hJ t (hyB t ht).1 (hyB t ht).2 _ _
      (hA hya (hyB t ht).2 hJ t _ _)
  · intro t ht ε hε
    filter_upwards [hU t ht ε hε, self_mem_nhdsWithin] with s hs hsI z
    have hV (u : ℝ) (hu : u ∈ I) : V u z =
        L u (sliceLabelPhase c z, fderiv ℝ B.w (coordinates 2 (y u)) (sliceLabelPhase c z)) := by
      simp only [V, L, dite_eq_left hu]
      rfl
    rw [hV s hsI, hV t ht]
    exact hs z

/-- For a background using the same Einstein flow and stationary lift, the
joint field and coordinate continuity hypotheses follow on every regular signed wait. -/
theorem EinsteinFlow.physicalSliceDual_continuous {c : Constants} (F : EinsteinFlow c) :
    ∃ r > 0, r ≤ F.base.radius ∧ ∀ {x : Realized c} (e : Canonical.Background x), e.radius ≤ r →
      e.flow = F.flow → e.lift = F.base.lift → e.small ≤ F.size → e.time ≤ F.time →
      ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
      ∀ {J : Source}, CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i)
        (interior d i) J →
      ∃ f : ℝ → Amp, Canonical.SliceDual e d i J f ∧
        (∀ t, Amplitude (f t)) ∧ Continuous (fun t => ampLp (f t)) ∧
        (∀ t ∉ Prod.fst '' locus J, f t = 0) := by
  obtain ⟨r, hr, hrB, h⟩ := physicalSliceDual_continuous_near_vacuum F.base
  refine ⟨r, hr, hrB, ?_⟩
  intro x e hre hf hl hs ht d i hd hi J hJ
  let x₀ := Canonical.restart e d i
  obtain ⟨δ, hδ, hsize, _, hI, _, _⟩ := e.regularOpening hd hi
  have hx₀ : SmoothEnergy x₀ := (hd ⟨i,hi⟩).1
  have hδF : δ ∈ Ioc 0 F.size := ⟨hδ.1,hδ.2.trans hs⟩
  have hwindow : interior d i ⊆ Ioo (-(4 * F.time / δ)) (4 * F.time / δ) := by
    have hT := (div_le_div_of_nonneg_right ht hδ.1.le).trans (F.public_time hδ.1).le
    exact hI.trans (Ioo_subset_Ioo (neg_le_neg hT) hT)
  have heq : Canonical.segment e d i = F.flow x₀ := congrFun hf x₀
  refine h e hre (fun y _ _ => congrFun hl y) hd hi ?_ ?_ hJ
  · rw [heq]
    exact ((F.smooth_time hx₀ hsize hδF 2).mono hwindow).continuousOn
  · rw [heq]
    have hF := F.gradient.solves_smooth_fields F.subset
      (F.solved x₀ hx₀ δ hsize (F.public_size hδF)).1
    have hslab := Set.prod_mono hwindow (Set.Subset.refl (univ : Set Space3))
    exact ⟨fun j => (hF.position j).mono hslab, fun j => (hF.velocity j).mono hslab,
      hF.conformal.mono hslab, fun j => (hF.longitudinal j).mono hslab,
      hF.lapse.mono hslab, fun j => (hF.shift j).mono hslab⟩

end QG.Scalar.Fields
