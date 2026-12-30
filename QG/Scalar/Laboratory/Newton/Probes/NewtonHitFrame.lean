import QG.Scalar.Laboratory.Newton.Probes.NewtonHitFinite

/-! Simultaneous refinement of the selected occupation tests.
The filter takes the span of any prescribed finite list of supported
modes into a single orthonormal family in the same band. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open private hitSupportedModes hit_orthonormal_modes hit_finite_modes
  from QG.Scalar.Laboratory.Newton.Probes.NewtonHitRepresentation
open private hit_cut_commutes from QG.Scalar.Laboratory.Newton.Probes.NewtonHitOccupation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

/-- A physical one-particle list with support in the specified band. -/
structure NewtonHitFrame (V : Set Space3) where
  d : ℕ
  e : Fin d → Amp
  valid : ∀ i, Amplitude (e i)
  orth : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0
  supp : ∀ i, ∀ᵐ p ∂volume, p ∉ V → e i p = 0

variable {V : Set Space3} {n k : ℕ}

def NewtonHitFrame.high (F : NewtonHitFrame V) (k : ℕ) : Op completedHilbert :=
  1 - newton_hit_occupation_cut completedSectors F.e F.valid F.orth k

theorem NewtonHitFrame.selected (F : NewtonHitFrame V) (k : ℕ) :
    NewtonHitSelected V k (F.high k) :=
  ⟨F.d,F.e,F.valid,F.orth,F.supp,rfl⟩

def NewtonHitFrame.span (F : NewtonHitFrame V) : Submodule ℂ RealFrameAmbient :=
  Submodule.span ℂ (range fun i => ampLp (F.e i))

private theorem hit_frame_exists (V : Set Space3) (s : Finset ↥(hitSupportedModes V)) :
    ∃ F : NewtonHitFrame V, ∀ u ∈ s, u.val ∈ F.span := by
  let A := s.image (fun u => u.val)
  have hA : (A : Set RealFrameAmbient) ⊆ hitSupportedModes V := by
    intro u hu
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hu
    exact v.property
  obtain ⟨d,e,he,ho,hV,hK⟩ := hit_orthonormal_modes A hA
  exact ⟨⟨d,e,he,ho,hV⟩,fun u hu => hK (Submodule.subset_span (Finset.mem_image_of_mem _ hu))⟩

/-- A single directed choice of lists. Only eventual inclusion of
each finite span is used, with no dimension estimate. -/
def newtonHitFrames (V : Set Space3) : Filter (NewtonHitFrame V) :=
  Filter.map (fun s => (hit_frame_exists V s).choose) atTop

instance newtonHitFrames_neBot (V : Set Space3) : NeBot (newtonHitFrames V) := by
  unfold newtonHitFrames
  infer_instance

private theorem hit_frame_eventually {u : RealFrameAmbient} (hu : u ∈ hitSupportedModes V) :
    ∀ᶠ F in newtonHitFrames V, u ∈ F.span := by
  let v : ↥(hitSupportedModes V) := ⟨u,hu⟩
  rw [newtonHitFrames, eventually_map]
  filter_upwards [eventually_ge_atTop ({v} : Finset ↥(hitSupportedModes V))] with s hs
  exact (hit_frame_exists V s).choose_spec v (hs (Finset.mem_singleton_self _))

theorem newton_hit_frame_mem {f : Amp} (hf : Amplitude f)
    (h : ∀ᵐ p ∂volume, p ∉ V → f p = 0) :
    ∀ᶠ F in newtonHitFrames V, ampLp f ∈ F.span :=
  hit_frame_eventually ⟨f,hf,h,rfl⟩

theorem NewtonHitSelected.count {R : Op completedHilbert} (hR : NewtonHitSelected V k R)
    (n : ℕ) : Commute R (newtonHitQ n) := by
  obtain ⟨_,e,he,ho,_,rfl⟩ := hR
  exact (Commute.one_left _).sub_left (hit_cut_commutes e he ho k n)

theorem NewtonHitSelected.low {R : Op completedHilbert} (hR : NewtonHitSelected V k R) :
    newtonHitQ k * R = 0 := by
  rw [← (hR.count k).eq]
  obtain ⟨_,e,he,ho,_,rfl⟩ := hR
  ext v
  change newtonHitQ k v - newton_hit_occupation_cut completedSectors e he ho k (newtonHitQ k v) = 0
  exact sub_eq_zero.mpr (newton_hit_occupation_cut_of_number completedSectors e he ho k
    (DFunLike.congr_fun (newtonHitQ_mul (le_refl k)).1 v)).symm

theorem NewtonHitSelected.forms {R : Op completedHilbert} (hR : NewtonHitSelected V k R)
    (n : ℕ) : R * newtonHitQ n ∈ newtonHitForms V n := by
  have hQ := (hR.count n).eq
  obtain ⟨_,e,he,ho,hs,rfl⟩ := hR
  let S := newtonHitAlgebra V
  obtain ⟨A,hA,h⟩ := newton_hit_occupation_cut_interpolation e he ho S
    (fun i => newtonHitAlgebra_lower (he i) (hs i))
    (fun i => newtonHitAlgebra_raise (he i) (hs i)) n k
  refine ⟨1-A,S.sub_mem S.one_mem hA,?_⟩
  filter_upwards [h] with m hm
  rw [Pi.sub_apply, Pi.one_apply, mul_assoc, sub_mul, hm, ← sub_mul,
    ← mul_assoc, ← hQ, mul_assoc, (newtonHitQ_mul (le_refl n)).1]

/-- The empty-complement transfer holds for every sufficiently large
list, including simultaneous enlargements needed for the sharp masks. -/
theorem newton_hit_frame_transfer (k : ℕ) {X : Op completedHilbert}
    (hX : X ∈ newtonHitForms V n) :
    ∀ᶠ F in newtonHitFrames V, ‖(1 - F.high k) * X‖ ≤ ‖newtonHitQ k * X‖ := by
  obtain ⟨A,hA,h⟩ := hX
  obtain ⟨s,hs,hAs⟩ := hit_finite_modes hA
  filter_upwards [(eventually_all_finite s.finite_toSet).mpr
    (fun u hu => hit_frame_eventually (hs hu))] with F hF
  have hSub : Submodule.span ℂ (s : Set RealFrameAmbient) ≤ F.span :=
    Submodule.span_le.mpr (fun u hu => hF u hu)
  obtain ⟨B,hB,matchRows⟩ := newton_hit_mode_matrix_rows F.e F.valid F.orth
    (newtonHitModeAlgebra_mono hSub hAs) n
  obtain ⟨m,hm,he⟩ := (h.and matchRows).exists
  have hEq : X = newtonHitQ n * B * newtonHitQ n := by
    rw [← hm,mul_assoc,he,← mul_assoc]
  rw [hEq]
  rcases le_total k n with hk | hk
  · rw [NewtonHitFrame.high, sub_sub_cancel]
    exact newton_hit_matrix_transfer F.e F.valid F.orth hB n k hk
  · rw [← mul_assoc (newtonHitQ k),← mul_assoc (newtonHitQ k),(newtonHitQ_mul hk).2]
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (F.selected k).project.one_sub.norm_le)

theorem NewtonHitSelected.refine {R : Op completedHilbert} (hR : NewtonHitSelected V k R)
    (n : ℕ) : ∀ᶠ F in newtonHitFrames V, (1-F.high k) * (R * newtonHitQ n) = 0 := by
  filter_upwards [newton_hit_frame_transfer k (hR.forms n)] with F hF
  rw [← mul_assoc (newtonHitQ k),hR.low,zero_mul,norm_zero] at hF
  exact norm_le_zero_iff.mp hF

end QG.Scalar.Laboratory
