import QG.Scalar.Integration.LocalTests.RegisteredVisibleThreshold
import QG.Scalar.Integration.LocalTests.RegisteredVisibleSpectralMesh
import QG.Scalar.Integration.LocalTests.RegisteredVisibleFamilies

/-! Approximation of a moving visible threshold by a single finite
mesh for all free times and every hidden path of bounded norm. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel Boson Scattering QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)
open private below below_measurable join_mesh_bound from QG.Scalar.Integration.LocalTests.RegisteredVisibleThreshold

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

/-- The total comparison preserves the original visible phases up to
arbitrary norm error at either end. The null-level hypothesis is
required only at strictly positive values of the visible observable. -/
theorem visible_lower_action (c : Constants) {V : Set Space3} (hV : MeasurableSet V)
    {A B C : ShellObservable ℝ} (hadd : ShellAddition V A B C)
    (hA : ∀ n k, 0 ≤ A.value n k)
    (hnull : ∀ n (b : ℝ), 0 < b → (volume : Measure (Shell n)) {k | A.value n k = b} = 0)
    (out : Bool) {S : Set ℝ} (hS : MeasurableSet S) (h : IsLowerSet S) :
    FieldAction out (visibleFamilies c hV) (visibleFamilies c hV)
      ((C.spectral completedSectors).P S) := by
  apply FieldAction.span
  rintro _ ⟨v, w, hv, hw, hb, rfl⟩ ε hε
  obtain ⟨D, hD⟩ := hb
  have hd : 0 < D + 1 := add_pos_of_nonneg_of_pos ((norm_nonneg _).trans (hD 0)) zero_lt_one
  let η := ε / 2 / (D + 1)
  have hη : 0 < η := div_pos (half_pos hε) hd
  obtain ⟨δ, hδ, N, hTail, hBin⟩ := visible_spectral_mesh A hnull v hη
  let l (k : Fin N) := (k.val : ℝ) * δ
  let u (k : Fin N) := ((k.val : ℝ) + 1) * δ
  let z (t : ℝ) := join hV
    (inRegion_project (inRegion_free hv t) A (measurableSet_singleton (0:ℝ)))
    (inRegion_project (hw t) B (below_measurable hS 0))
  let y (k : Fin N) (t : ℝ) := join hV
    (inRegion_project (inRegion_free hv t) A (S := Ioc (l k) (u k)) measurableSet_Ioc)
    (inRegion_project (hw t) B (below_measurable hS (u k)))
  have hz : z ∈ visibleFamilies c hV :=
    visible_slice_mem hV hv hw ⟨D, hD⟩ A B (measurableSet_singleton 0) (below_measurable hS 0)
  have hy (k : Fin N) : y k ∈ visibleFamilies c hV :=
    visible_slice_mem hV hv hw ⟨D, hD⟩ A B (S := Ioc (l k) (u k)) measurableSet_Ioc
      (below_measurable hS (u k))
  refine ⟨z + ∑ k, y k, (visibleFamilies c hV).add_mem hz
    ((visibleFamilies c hV).sum_mem fun k _ => hy k), .of_forall fun t => ?_⟩
  have hP (T : Set ℝ) (hT : MeasurableSet T) :
      ‖(A.spectral completedSectors).P T ((base c).F.free t v)‖ =
        ‖(A.spectral completedSectors).P T v‖ := by
    rw [visible_project_free c A hT]
    exact free_norm (x := base c) t _
  have hw' : η * ‖w t‖ ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left ((hD t).trans (le_add_of_nonneg_right zero_le_one))
      hη.le).trans_eq (div_mul_cancel₀ _ hd.ne')
  rw [Pi.add_apply, Finset.sum_apply]
  exact (join_mesh_bound hV (inRegion_free hv t) (hw t) hadd hA hS h hδ hη.le N
    ((hP _ measurableSet_Ioi).trans_le hTail)
    (fun k => (hP _ measurableSet_Ioc).trans_le (hBin k.val))).trans
      ((add_le_add hw' hw').trans_eq (add_halves ε))

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
