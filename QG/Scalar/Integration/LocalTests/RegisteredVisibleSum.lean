import QG.Scalar.Integration.LocalTests.RegisteredVisibleSlices

/-! Finite spectral decompositions of the regional Fock product. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel Boson Recognition QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)
open private boundedAdd from QG.Spectral.Continuous

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private theorem project_union {H : Hilbert} (E : Spectrum H) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : Disjoint S T) (v : H.E) :
    E.P (S ∪ T) v = E.P S v + E.P T v := by
  have hInd : ind (S ∪ T) = ind S + ind T := by
    funext a
    by_cases ha : a ∈ S
    · have hb : a ∉ T := Set.disjoint_left.mp hST ha
      simp [ind, ha, hb]
    · by_cases hb : a ∈ T <;> simp [ind, ha, hb]
  rw [← boundedInd E (hS.union hT), hInd, boundedAdd E (indBB hS) (indBB hT),
    boundedInd E hS, boundedInd E hT]

variable {c : Constants} {V : Set Space3} {v w : (base c).H.E}

/-- Split the outside factor at zero, into the finite half-open mesh,
and above the final mesh endpoint. -/
theorem join_mesh (hV : MeasurableSet V) (hv : InRegion (base c) Vᶜ v)
    (hw : InRegion (base c) V w) (A : ShellObservable ℝ)
    (hA : ∀ n k, 0 ≤ A.value n k) {δ : ℝ} (hd : 0 < δ) (N : ℕ) :
    join hV hv hw =
      join hV (inRegion_project hv A (measurableSet_singleton (0 : ℝ))) hw +
      (∑ k : Fin N, join hV (inRegion_project hv A
        (S := Ioc ((k.val : ℝ)*δ) (((k.val : ℝ)+1)*δ)) measurableSet_Ioc) hw) +
      join hV (inRegion_project hv A (S := Ioi ((N : ℝ)*δ)) measurableSet_Ioi) hw := by
  let E : Spectrum (base c).H := A.spectral completedSectors
  have hAll : E.P (Ici 0) v = v := by
    apply completedSectors.ext
    intro n
    filter_upwards [A.spectral_event completedSectors (Ici 0) measurableSet_Ici n v] with k hk
    exact hk.trans (ite_eq_left (show A.value n k ∈ Ici 0 from hA n k))
  have hInitial : E.P {0} v + E.P (Ioi 0) v = v := by
    have hDis : Disjoint ({0} : Set ℝ) (Ioi 0) := Set.disjoint_left.mpr (by
      rintro a rfl ha
      exact (lt_irrefl (0 : ℝ)) ha)
    have hUnion : ({0} : Set ℝ) ∪ Ioi 0 = Ici 0 := by
      rw [← Icc_self, Icc_union_Ioi_eq_Ici le_rfl]
    rw [← project_union E (measurableSet_singleton 0) measurableSet_Ioi hDis v, hUnion, hAll]
  have hTail (k : ℕ) :
      E.P (Ioc ((k : ℝ)*δ) (((k : ℝ)+1)*δ)) v + E.P (Ioi (((k : ℝ)+1)*δ)) v =
        E.P (Ioi ((k : ℝ)*δ)) v := by
    have hle : (k : ℝ)*δ ≤ ((k : ℝ)+1)*δ := by linarith only [hd]
    have hDis : Disjoint (Ioc ((k : ℝ)*δ) (((k : ℝ)+1)*δ)) (Ioi (((k : ℝ)+1)*δ)) :=
      Set.disjoint_left.mpr (fun _ ha hb => (not_lt_of_ge ha.2) hb)
    rw [← project_union E measurableSet_Ioc measurableSet_Ioi hDis v, Ioc_union_Ioi_eq_Ioi hle]
  have hDecomp (M : ℕ) :
      E.P {0} v + (∑ k : Fin M, E.P (Ioc ((k.val : ℝ)*δ) (((k.val : ℝ)+1)*δ)) v) +
        E.P (Ioi ((M : ℝ)*δ)) v = v := by
    induction M with
    | zero =>
      simpa only [Fin.sum_univ_zero, add_zero, Nat.cast_zero, zero_mul] using hInitial
    | succ M ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
      rw [← add_assoc (E.P {0} v), add_assoc, hTail M, ih]
  let u : Option (Fin N) ⊕ Unit → (base c).H.E
    | .inl none => E.P {0} v
    | .inl (some k) => E.P (Ioc ((k.val : ℝ)*δ) (((k.val : ℝ)+1)*δ)) v
    | .inr _ => E.P (Ioi ((N : ℝ)*δ)) v
  have hu : ∀ i, InRegion (base c) Vᶜ (u i)
    | .inl none => inRegion_project hv A (measurableSet_singleton 0)
    | .inl (some _) => inRegion_project hv A measurableSet_Ioc
    | .inr _ => inRegion_project hv A measurableSet_Ioi
  have hsum : ∑ i, u i = v := by
    simpa only [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_unique, u] using hDecomp N
  simpa only [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_unique, u] using!
    join_sum_left hV hv hw u hu hsum

/-- Nested spectral cuts split the inside factor into the inner event,
the difference of the two events, and the outer complement. -/
theorem join_three (hV : MeasurableSet V) (hv : InRegion (base c) Vᶜ v)
    (hw : InRegion (base c) V w) (A : ShellObservable ℝ) {J K : Set ℝ}
    (hJ : MeasurableSet J) (hK : MeasurableSet K) (hle : J ⊆ K) :
    join hV hv hw =
      join hV hv (inRegion_project hw A hJ) +
      join hV hv (inRegion_project hw A (hK.diff hJ)) +
      join hV hv (inRegion_project hw A hK.compl) := by
  let E : Spectrum (base c).H := A.spectral completedSectors
  have hDecomp : E.P J w + E.P (K \ J) w + E.P Kᶜ w = w := by
    rw [← project_union E hJ (hK.diff hJ) disjoint_sdiff_right w, union_sdiff_cancel hle,
      ← project_union E hK hK.compl disjoint_compl_right w, union_compl_self, E.unit]
    rfl
  let u : Option Unit ⊕ Unit → (base c).H.E
    | .inl none => E.P J w
    | .inl (some _) => E.P (K \ J) w
    | .inr _ => E.P Kᶜ w
  have hu : ∀ i, InRegion (base c) V (u i)
    | .inl none => inRegion_project hw A hJ
    | .inl (some _) => inRegion_project hw A (hK.diff hJ)
    | .inr _ => inRegion_project hw A hK.compl
  have hsum : ∑ i, u i = w := by
    simpa only [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_unique, u] using hDecomp
  simpa only [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_unique, u] using!
    join_sum_right hV hv hw u hu hsum


end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
