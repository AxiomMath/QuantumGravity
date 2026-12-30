import QG.Scalar.Integration.SlowRows.RegisteredSlowContactSpatial
import QG.Scalar.Scattering.DatedPackets.FieldLocalContact

/-! Local removal readback for the three-count contact. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering
open private slow_contact_at_zero from QG.Scalar.Integration.SlowRows.RegisteredSlowContactSpatial
open private countOuterRow countMiddleTranslate
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact
open private fieldRemove_block_zero fieldRemove_project from QG.Scalar.Scattering.Products.FieldRemoveMiddle
open private wickPhysicalRemoval_sector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationUncut
open private fieldLocalContact_row_memLp from QG.Scalar.Scattering.DatedPackets.FieldLocalContact

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem slow_contact_pair_count {H : Hilbert} (S : Sectors H) (T : Op H)
    (hT : ∀ n u, orderedCount S n u = u → orderedCount S (n+3) (T u) = T u)
    (R : ℕ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (u v : H.E) :
    ⟪fieldRemove S R hf u, T (fieldRemove S R hg v)⟫_ℂ =
      ∑ m ∈ Finset.range (R-2), ⟪countOuterRow S (m+3) hf u 0, T (countOuterRow S m hg v 0)⟫_ℂ := by
  let U := fieldRemove S R hf u
  let B (m : ℕ) := countOuterRow S m hg v 0
  have hCount (m : ℕ) : orderedCount S (m+3) (T (B m)) = T (B m) :=
    hT m _ (wickPhysicalRemoval_sector S m _ v)
  have hPair (m : ℕ) : ⟪U, T (B m)⟫_ℂ = ⟪orderedCount S (m+3) U, T (B m)⟫_ℂ := by
    calc
      _ = ⟪U, orderedCount S (m+3) (T (B m))⟫_ℂ := by rw [hCount]
      _ = _ := by
        simpa only [orderedCount_adjoint] using
          (orderedCount S (m+3)).adjoint_inner_right U (T (B m))
  have hRemove : fieldRemove S R hg v = ∑ m ∈ Finset.range (R+1), B m := by
    simp only [fieldRemove, sum_apply, B, countOuterRow]
  calc
    _ = ∑ m ∈ Finset.range (R+1), ⟪orderedCount S (m+3) U, T (B m)⟫_ℂ := by
      change ⟪U, T (fieldRemove S R hg v)⟫_ℂ = _
      rw [hRemove, map_sum, inner_sum]
      exact Finset.sum_congr rfl fun m _ => hPair m
    _ = ∑ m ∈ Finset.range (R-2), ⟪orderedCount S (m+3) U, T (B m)⟫_ℂ := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro m _ hm
      have hm' : ¬ m+3 ≤ R := by rw [Finset.mem_range] at hm; omega
      simp only [U, fieldRemove_project, ite_eq_right hm', inner_zero_left]
    _ = _ := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' : m+3 ≤ R := by rw [Finset.mem_range] at hm; omega
      simp only [U, B, fieldRemove_project, ite_eq_left hm', countOuterRow]

/-- On either finite total-count input, the translated three-count series
is the unnormalized spatial integral of the two local removals. -/
theorem slow_contact_read {H : Hilbert} (S : Sectors H) {ħ : ℝ} (hħ : ħ ≠ 0) (T : Op H)
    (hT : ∀ n u, orderedCount S n u = u → orderedCount S (n+3) (T u) = T u)
    {N : ℕ} (C : WickVertexCubeFamily N) (a d : WickVertexCubeLabel N)
    {r R : ℕ} (hR : r+3 ≤ R) (u v : H.E)
    (hLow : u ∈ orderedLow S r ∨ v ∈ orderedLow S r) :
    (∑' m, ∫ b, ⟪countOuterRow S (m+3) (C.amplitude a) u b,
      countMiddleTranslate S ħ T b (countOuterRow S m (C.amplitude d) v b)⟫_ℂ) =
      ∫ b, ⟪fieldRemove S R (C.amplitude a) (fieldLocalInput S ħ b u),
        T (fieldRemove S R (C.amplitude d) (fieldLocalInput S ħ b v))⟫_ℂ := by
  let L (m : ℕ) (b : Space3) :=
    countOuterRow S (m+3) (C.amplitude a) (fieldLocalInput S ħ b u) 0
  let B (m : ℕ) (b : Space3) :=
    countOuterRow S m (C.amplitude d) (fieldLocalInput S ħ b v) 0
  let Q (m : ℕ) (b : Space3) := ⟪L m b, T (B m b)⟫_ℂ
  have hInt (m : ℕ) : Integrable (Q m) := by
    have hL : MemLp (L m) 2 volume := fieldLocalContact_row_memLp S C a hħ (m+3) u
    have hB : MemLp (B m) 2 volume := fieldLocalContact_row_memLp S C d hħ m v
    exact (relativeEntry_countContact_pairing (P := fun _ => T) (norm_nonneg T)
      hL hB (ae_of_all _ fun _ => le_rfl) (T.comp_memLp' hB).aestronglyMeasurable).1
  have hTail (m : ℕ) (hm : m ∉ Finset.range (R-2)) : (∫ b, Q m b) = 0 := by
    rw [Finset.mem_range] at hm
    have hz (b : Space3) : Q m b = 0 := by
      rcases hLow with hu | hv
      · have hL : L m b = 0 := fieldRemove_block_zero S (by omega : r < 1+(m+3))
          (C.amplitude a) (fieldLocalInput_low S hħ b hu)
        simp only [Q, hL, inner_zero_left]
      · have hB : B m b = 0 := fieldRemove_block_zero S (by omega : r < 1+m)
          (C.amplitude d) (fieldLocalInput_low S hħ b hv)
        simp only [Q, hB, map_zero, inner_zero_right]
    simp only [hz, integral_zero]
  calc
    _ = ∑' m, ∫ b, Q m b := by
      apply tsum_congr
      intro m
      apply integral_congr_ae
      exact ae_of_all _ fun b => slow_contact_at_zero S hħ T (m+3) m
        (C.amplitude a) (C.amplitude d) u v b
    _ = ∑ m ∈ Finset.range (R-2), ∫ b, Q m b := tsum_eq_sum hTail
    _ = ∫ b, ∑ m ∈ Finset.range (R-2), Q m b :=
      (integral_finsetSum (Finset.range (R-2)) (fun m _ => hInt m)).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun b => (slow_contact_pair_count S T hT R
        (C.amplitude a) (C.amplitude d) (fieldLocalInput S ħ b u) (fieldLocalInput S ħ b v)).symm

end QG.Scalar.Integration.RegisteredSplitting
