import QG.Scalar.Integration.SlowRows.RegisteredSlowLocalCaps
import QG.Scalar.Integration.SlowRows.RegisteredSlowMiddleBand

/-! Physical removal and creation read back the capped corrected column sum. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Oscillator Fields Scattering
open private wickOccupationCut from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator
open private slowMiddle_cut_comp_annular from QG.Scalar.Integration.SlowRows.RegisteredSlowMiddleBand
open private slowLocal_creator_comp_cut slowLocal_remove_comp_cut slowLocal_cut_comp_middle
  from QG.Scalar.Integration.SlowRows.RegisteredSlowLocalCaps

set_option autoImplicit false

variable {H : Hilbert} {d : ℕ} (S : Sectors H) (e : Fin d → Amp)
  (he : ∀ i, Amplitude (e i)) (hpair : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

private theorem slowMiddle_total_prefix (k M : ℕ) (q j l : Fin d)
    {n : ℕ} {v : H.E} (hv : v ∈ orderedLow S n) :
    let T := relativeEntry_wickOccupationColumns S e he hpair
    slowMiddle T k M q j l v ∈ orderedLow S (n+3) := by
  intro T
  rw [← orderedLow_sum S hv, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  exact orderedLow_of_count S (Nat.add_le_add_right (Finset.mem_range_succ_iff.mp hm) _)
    (slowMiddle_orderedCount S e he hpair k M q j l m (orderedCount S m v)
      (by rw [orderedCount_count, ite_eq_left rfl]))

/-- The right annular input fixes its local occupation cap. With two spare
total particles before the outer creator, the physical removal/creator sum
is exactly the three ordinary creators applied after the local diagonal. -/
theorem slow_middle_local_read {ann : Set Space3} (ha : MeasurableSet ann)
    (hs : ∀ i, ∀ᵐ p ∂volume, p ∉ ann → e i p = 0) (k M : ℕ) (i j l : Fin d)
    {R : ℕ} (hR : M+3 ≤ R) {v : H.E} (hv : v ∈ orderedLow S (R-2))
    (hAnn : ((relativeEntry_countBandNumber ann ha).spectral S).P {(M : ℝ)} v = v) :
    let T := relativeEntry_wickOccupationColumns S e he hpair
    (∑ q : Fin d, (fieldRemove S R (he i)).adjoint
      (slowMiddle T k M q j l (fieldRemove S R (he q) v))) =
      slowThreeCreatorOp T M i j l (slowMiddleDiagonal T k M v) := by
  intro T
  let C (P : ℕ) (q : Fin d) := relativeEntry_countMiddle T P q (fun _ => 1)
  have hLocal : wickOccupationCut T M v = v := by
    have h := DFunLike.congr_fun (slowMiddle_cut_comp_annular S e he hpair ha hs M) v
    simpa only [ContinuousLinearMap.comp_apply, hAnn] using h
  have hInn (q : Fin d) : fieldRemove S R (he q) v = (C M q).adjoint v := by
    have h := DFunLike.congr_fun (slowLocal_remove_comp_cut T (by omega : M ≤ R) q) v
    change (C R q).adjoint (wickOccupationCut T M v) =
      (C M q).adjoint (wickOccupationCut T M v) at h
    rw [hLocal] at h
    exact (fieldRemove_middle_adjoint S e he hpair R q
      (orderedLow_mono S (by omega : R-2 ≤ R) hv)).symm.trans h
  have hOuter (q : Fin d) :
      let w := slowMiddle T k M q j l (fieldRemove S R (he q) v)
      (fieldRemove S R (he i)).adjoint w = C (M+2) i w := by
    intro w
    have hLow : w ∈ orderedLow S R := orderedLow_mono S (by omega : (R-2)-1+3 ≤ R)
      (slowMiddle_total_prefix S e he hpair k M q j l (fieldRemove_low_pred S R (he q) hv))
    have hFix : wickOccupationCut T (M+2) w = w :=
      DFunLike.congr_fun (slowLocal_cut_comp_middle T k M q j l) (fieldRemove S R (he q) v)
    have h := DFunLike.congr_fun (slowLocal_creator_comp_cut T (by omega : M+2 ≤ R) i) w
    change C R i (wickOccupationCut T (M+2) w) = C (M+2) i w at h
    rw [hFix] at h
    exact (fieldRemove_middle S e he hpair R i hLow).symm.trans h
  calc
    _ = ∑ q : Fin d, C (M+2) i (slowMiddle T k M q j l ((C M q).adjoint v)) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [hOuter q, hInn q]
    _ = _ := slowMiddle_read_annular S e he hpair ha hs k M i j l v hAnn

end QG.Scalar.Integration.RegisteredSplitting
