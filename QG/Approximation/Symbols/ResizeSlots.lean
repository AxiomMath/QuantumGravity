import QG.Approximation.Symbols.ReadPhase
import QG.Approximation.Symbols.Reflection

/-! Transfer between arbitrary count rectangles. Coordinates outside the other rectangle go to zero. Tensor and scalar blocks keep their own indexing. -/

noncomputable section
open Filter Set MvPolynomial
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {g s G S a b : ℕ}

namespace Slot

def change (G S : ℕ) : Slot g s → Option (Slot G S)
  | ricci i => if h : i.val < G then some (ricci ⟨i,h⟩) else none
  | curvature i => if h : i.val < G then some (curvature ⟨i,h⟩) else none
  | gradient i => if h : i.val < S then some (gradient ⟨i,h⟩) else none
  | velocity i => if h : i.val < S then some (velocity ⟨i,h⟩) else none

def up (hg : g ≤ G) (hs : s ≤ S) : Slot g s → Slot G S
  | ricci i => ricci (Fin.castLE hg i)
  | curvature i => curvature (Fin.castLE hg i)
  | gradient i => gradient (Fin.castLE hs i)
  | velocity i => velocity (Fin.castLE hs i)

theorem change_up (hg : g ≤ G) (hs : s ≤ S) (i : Slot g s) :
    change g s (up hg hs i) = some i := by
  cases i <;> simp [up,change]

theorem up_injective (hg : g ≤ G) (hs : s ≤ S) : Function.Injective (up hg hs) := by
  intro i j h
  simpa only [change_up,Option.some.injEq] using congrArg (change g s) h

theorem change_of_le (hg : g ≤ G) (hs : s ≤ S) (i : Slot g s) :
    change G S i = some (up hg hs i) := by
  cases i with
  | ricci i | curvature i => simp [change,up,i.isLt.trans_le hg,Fin.castLE]
  | gradient i | velocity i => simp [change,up,i.isLt.trans_le hs,Fin.castLE]

theorem change_field {i : Slot g s} {j : Slot G S} (h : change G S i = some j) :
    i.field = j.field := by
  cases i <;> simp only [change] at h <;> split at h <;> cases h <;> rfl

theorem change_reverse {i : Slot g s} {j : Slot G S} (h : change G S i = some j) :
    change g s j = some i := by
  cases i <;> simp only [change] at h <;> split at h <;> cases h <;> simp [change]

theorem change_missing (hg : g ≤ G) (hs : s ≤ S) {i : Slot G S}
    (h : i ∉ Set.range (up hg hs)) : change g s i = none := by
  cases he : change g s i with
  | none => rfl
  | some j =>
    have hr := change_reverse he
    rw [change_of_le hg hs] at hr
    exact (h ⟨j,Option.some.inj hr⟩).elim

theorem up_read (P : WeightedAxes) (θ : Box a b) (hg : g ≤ G) (hs : s ≤ S) (i : Slot g s) :
    P.slot θ (up hg hs i) = P.slot θ i := by
  cases i <;> rfl

theorem sum_slot {M : Type*} [AddCommMonoid M] (f : Variable (g+s) → M) :
    ∑ i : Slot g s, f i.coord = ∑ i, f i :=
  (coordinates g s).sum_comp f

theorem sum_down {M : Type*} [AddCommMonoid M] (hg : g ≤ G) (hs : s ≤ S)
    {f : Slot G S → M} {u : Slot g s → M} (he : ∀ i, f (up hg hs i) = u i)
    (hz : ∀ i, change g s i = none → f i = 0) :
    ∑ i, f i = ∑ i, u i := by
  classical
  let T := Finset.univ.image (up hg hs)
  have h : ∑ i ∈ T, f i = ∑ i, f i := Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
    hz i (change_missing hg hs (by simpa [T,Set.mem_range] using hi))
  rw [← h,Finset.sum_image (up_injective hg hs).injOn]
  exact Finset.sum_congr rfl fun i _ => he i

end Slot
end QG.Approximation
