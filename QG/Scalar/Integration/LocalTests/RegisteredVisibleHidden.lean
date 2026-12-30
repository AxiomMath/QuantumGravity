import QG.Scalar.Integration.LocalTests.RegisteredVisibleFamilies
import QG.Scalar.Integration.LocalTests.RegisteredVisibleCount

/-! A hidden tensor action on bounded counts preserves the visible families
after the corresponding total count cutoff. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel Boson Scattering Recognition QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- On joined inputs of combined count at most `n`, the operator acts on the
hidden factor and keeps it in the hidden region. -/
def ActsOnHidden (c : Constants) {V : Set Space3} (hV : MeasurableSet V)
    (n : ℕ) (K : Op completedHilbert) : Prop :=
  ∀ (k : ℕ), k ≤ n → ∀ (v w : (base c).H.E)
    (hv : InRegion (base c) Vᶜ v) (hw : InRegion (base c) V w),
    finiteCount (base c) k v → finiteCount (base c) (n-k) w →
    ∃ hz : InRegion (base c) V (K w), K (join hV hv hw) = join hV hv hz

private theorem number_project_finiteCount (c : Constants) {S : Set ℝ}
    (hS : MeasurableSet S) {n : ℕ} (hSub : S ⊆ Iic (n : ℝ)) (v : completedHilbert.E) :
    finiteCount (base c) n ((ShellObservable.number.spectral completedSectors).P S v) := by
  let N : Spectrum completedHilbert := (base c).F.number
  change (N.P (Iic (n : ℝ)) * N.P S) v = N.P S v
  rw [← N.inter _ _ measurableSet_Iic hS, inter_eq_right.mpr hSub]

/-- The count-through-`n` field action only uses the tensor law on inputs
whose visible and hidden count bounds add to `n`. -/
theorem actsOnHidden_fieldAction {c : Constants} {V : Set Space3} {hV : MeasurableSet V}
    {n : ℕ} {K : Op completedHilbert} (out : Bool) (hK : ActsOnHidden c hV n K) :
    let P : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
    FieldAction out (visibleFamilies c hV) (visibleFamilies c hV) (K * P) := by
  intro P
  apply FieldAction.span
  rintro _ ⟨v, w, hv, hw, ⟨C, hC⟩, rfl⟩
  apply fieldClose_base out
  let A := ShellObservable.number
  let N := A.spectral completedSectors
  let hExact (k : Fin (n+1)) : MeasurableSet ({(k.val : ℝ)} : Set ℝ) :=
    measurableSet_singleton _
  let hThrough (k : Fin (n+1)) : MeasurableSet (Iic ((n-k.val : ℕ) : ℝ)) :=
    measurableSet_Iic
  let wCut (k : Fin (n+1)) (t : ℝ) := N.P (Iic ((n-k.val : ℕ) : ℝ)) (w t)
  let hLeft (k : Fin (n+1)) (t : ℝ) := inRegion_project (inRegion_free hv t) A (hExact k)
  let hRight (k : Fin (n+1)) (t : ℝ) := inRegion_project (hw t) A (hThrough k)
  have hTensor (k : Fin (n+1)) (t : ℝ) :
      ∃ hz : InRegion (base c) V (K (wCut k t)),
        K (join hV (hLeft k t) (hRight k t)) = join hV (hLeft k t) hz :=
    hK k.val (Nat.le_of_lt_succ k.isLt) _ _ (hLeft k t) (hRight k t)
      (number_project_finiteCount c (hExact k)
        (singleton_subset_iff.mpr (mem_Iic.mpr le_rfl)) _)
      (number_project_finiteCount c (hThrough k) Subset.rfl _)
  choose hz hJoin using hTensor
  let term (k : Fin (n+1)) (t : ℝ) : completedHilbert.E :=
    K (join hV (hLeft k t) (hRight k t))
  have hTerm (k : Fin (n+1)) : term k ∈ visibleFamilies c hV := by
    have hEq : term k = fun t => join hV (inRegion_free (inRegion_project hv A (hExact k)) t)
        (hz k t) := by
      funext t
      change K (join hV (hLeft k t) (hRight k t)) = _
      rw [hJoin]
      congr 1
      exact visible_project_free c A (hExact k) v t
    rw [hEq]
    exact visible_mem hV (inRegion_project hv A (hExact k)) (hz k)
      ⟨‖K‖ * C, fun t => (K.le_opNorm (wCut k t)).trans (mul_le_mul_of_nonneg_left
        (((fromSpectral N).contract (hThrough k) (w t)).trans (hC t)) (norm_nonneg K))⟩
  have hSum : (fun t => (K * P)
      (join hV (inRegion_free hv t) (hw t))) = ∑ k, term k := by
    funext t
    rw [Finset.sum_apply]
    change K ((base c).F.number.P (Iic (n : ℝ)) (join hV (inRegion_free hv t) (hw t))) = _
    rw [join_count hV (inRegion_free hv t) (hw t) n]
    exact map_sum K (fun k : Fin (n+1) => join hV (hLeft k t) (hRight k t)) Finset.univ
  rw [hSum]
  exact (visibleFamilies c hV).sum_mem (fun k _ => hTerm k)


end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
