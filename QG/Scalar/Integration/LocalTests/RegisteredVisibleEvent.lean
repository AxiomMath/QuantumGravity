import QG.Scalar.Integration.LocalTests.RegisteredVisibleSlices

/-! Spectral events on the regional Fock product. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel Boson QG.Scalar.Microscopic.BandFockProduct
open Canonical.BodyPlacement (Supported)
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {c : Constants} {V : Set Space3} {v w : (base c).H.E}
  {S T U : Set ℝ}

private theorem project_region_support (hv : InRegion (base c) V v)
    (A : ShellObservable ℝ) (hS : MeasurableSet S) :
    Supported (base c) ((A.spectral completedSectors).P S v)
      (fun n k _ => (∀ j, k j ∈ V) ∧ A.value n k ∈ S) := by
  intro n
  filter_upwards [inRegion_project hv A hS n,
    A.spectral_event completedSectors S hS n v] with k hRegion hEvent σ hn
  refine ⟨hRegion σ hn, ?_⟩
  by_contra hNot
  apply hn
  change completedSectors.wave n ((A.spectral completedSectors).P S v) k σ = 0
  rw [hEvent, ite_eq_right hNot]
  rfl

private theorem project_fix_of_support (C : ShellObservable ℝ) (hU : MeasurableSet U)
    (hs : Supported (base c) v (fun n k _ => C.value n k ∈ U)) :
    (C.spectral completedSectors).P U v = v := by
  apply completedSectors.ext
  intro n
  filter_upwards [C.spectral_event completedSectors U hU n v, hs n] with k hEvent hSupport
  rw [hEvent]
  by_cases hMem : C.value n k ∈ U
  · rw [ite_eq_left hMem]
  · rw [ite_eq_right hMem]
    funext σ
    by_contra hNonzero
    exact hMem (hSupport σ (Ne.symm hNonzero))

private theorem project_add_compl (C : ShellObservable ℝ) (hU : MeasurableSet U)
    (z : completedHilbert.E) :
    (C.spectral completedSectors).P U z + (C.spectral completedSectors).P Uᶜ z = z := by
  let E := C.spectral completedSectors
  apply completedSectors.ext
  intro n
  filter_upwards [completedSectors.wave_add n (E.P U z) (E.P Uᶜ z),
    C.spectral_event completedSectors U hU n z,
    C.spectral_event completedSectors Uᶜ hU.compl n z] with k hAdd hIn hOut
  rw [hAdd, Pi.add_apply, hIn, hOut]
  by_cases hMem : C.value n k ∈ U <;> simp [hMem]

private theorem project_zero_of_compl_fix (C : ShellObservable ℝ) (hU : MeasurableSet U)
    {z : (base c).H.E} (hz : (C.spectral completedSectors).P Uᶜ z = z) :
    (C.spectral completedSectors).P U z = 0 := by
  let E : Spectrum (base c).H := C.spectral completedSectors
  change E.P U z = 0
  change E.P Uᶜ z = z at hz
  apply add_right_cancel (b := z)
  have hSum : E.P U z + E.P Uᶜ z = z := project_add_compl C hU z
  simpa only [hz, zero_add] using hSum

/-- The joined projection fixes the product if the factor events imply the total event. -/
theorem join_project_fix (hV : MeasurableSet V) (hv : InRegion (base c) Vᶜ v)
    (hw : InRegion (base c) V w) (A B C : ShellObservable ℝ)
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hU : MeasurableSet U)
    (h : ∀ {a b n : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n) (k : Shell n),
      (∀ j, k (e (Sum.inl j)) ∈ Vᶜ) → (∀ j, k (e (Sum.inr j)) ∈ V) →
      A.value a (k ∘ e ∘ Sum.inl) ∈ S → B.value b (k ∘ e ∘ Sum.inr) ∈ T →
      C.value n k ∈ U) :
    (C.spectral completedSectors).P U
        (join hV (inRegion_project hv A hS) (inRegion_project hw B hT)) =
      join hV (inRegion_project hv A hS) (inRegion_project hw B hT) := by
  apply project_fix_of_support C hU
  intro n
  filter_upwards [join_support hV (inRegion_project hv A hS) (inRegion_project hw B hT)
      (project_region_support hv A hS) (project_region_support hw B hT) n] with k hk σ hn
  obtain ⟨a, b, e, ⟨hLeft, hA⟩, ⟨hRight, hB⟩⟩ := hk σ hn
  exact h e k hLeft hRight hA hB

/-- The joined projection kills the product if the factor events exclude the total event. -/
theorem join_project_zero (hV : MeasurableSet V) (hv : InRegion (base c) Vᶜ v)
    (hw : InRegion (base c) V w) (A B C : ShellObservable ℝ)
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hU : MeasurableSet U)
    (h : ∀ {a b n : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n) (k : Shell n),
      (∀ j, k (e (Sum.inl j)) ∈ Vᶜ) → (∀ j, k (e (Sum.inr j)) ∈ V) →
      A.value a (k ∘ e ∘ Sum.inl) ∈ S → B.value b (k ∘ e ∘ Sum.inr) ∈ T →
      C.value n k ∉ U) :
    (C.spectral completedSectors).P U
      (join hV (inRegion_project hv A hS) (inRegion_project hw B hT)) = 0 :=
  project_zero_of_compl_fix C hU (join_project_fix hV hv hw A B C hS hT hU.compl h)

/-- If the total observable reads only the left shell, its projection acts on the left factor. -/
theorem join_project_left (hV : MeasurableSet V) (hv : InRegion (base c) Vᶜ v)
    (hw : InRegion (base c) V w) (C : ShellObservable ℝ) (hU : MeasurableSet U)
    (h : ∀ {a b n : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n) (k : Shell n),
      (∀ j, k (e (Sum.inl j)) ∈ Vᶜ) → (∀ j, k (e (Sum.inr j)) ∈ V) →
      C.value n k = C.value a (k ∘ e ∘ Sum.inl)) :
    (C.spectral completedSectors).P U (join hV hv hw) =
      join hV (inRegion_project hv C hU) hw := by
  let E : Spectrum (base c).H := C.spectral completedSectors
  have hSupport (D : Set ℝ) (hD : MeasurableSet D) :
      Supported (base c) (join hV (inRegion_project hv C hD) hw)
        (fun n k _ => C.value n k ∈ D) := by
    intro n
    filter_upwards [join_support hV (inRegion_project hv C hD) hw
        (project_region_support hv C hD) hw n] with k hk σ hn
    obtain ⟨a, b, e, ⟨hLeft, hC⟩, hRight⟩ := hk σ hn
    rwa [h e k hLeft hRight]
  have hIn : E.P U (join hV (inRegion_project hv C hU) hw) =
      join hV (inRegion_project hv C hU) hw := project_fix_of_support C hU (hSupport U hU)
  have hOut : E.P U (join hV (inRegion_project hv C hU.compl) hw) = 0 :=
    project_zero_of_compl_fix C hU (project_fix_of_support C hU.compl (hSupport Uᶜ hU.compl))
  let u : Bool → (base c).H.E
    | true => E.P U v
    | false => E.P Uᶜ v
  have hu : ∀ j, InRegion (base c) Vᶜ (u j)
    | true => inRegion_project hv C hU
    | false => inRegion_project hv C hU.compl
  have hsum : ∑ j, u j = v := by
    simpa only [Fintype.sum_bool, u] using! project_add_compl C hU v
  have hJoin : join hV hv hw =
      join hV (inRegion_project hv C hU) hw + join hV (inRegion_project hv C hU.compl) hw := by
    simpa only [Fintype.sum_bool, u] using! join_sum_left hV hv hw u hu hsum
  change E.P U (join hV hv hw) = join hV (inRegion_project hv C hU) hw
  rw [hJoin, map_add, hIn, hOut, add_zero]


end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
