import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedRead
import QG.Scalar.BlackHoles.Binding.Occupation.ReachedAppliedAssembly
import QG.Scalar.BlackHoles.Microscopic.Clocks.OpeningSourceBands
import QG.Scalar.Integration.Registered

/-! Take the full two-sided clock projection on the elementary carrier.
Only the clock geometry and the original placement unitary enter.
The regulated data, the two operating laws, and binding come later. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.Null ScalarModel.BH Witness Boson QG.Approximation Recognition
open private right_pull_mul from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedRead
open private transportProjection transportProjection_project from QG.Scalar.BlackHoles.Binding.Occupation.ReachedAppliedAssembly

set_option autoImplicit false
set_option synthInstance.maxSize 4096

structure RegisteredClockBlocks where
  s : Schedule
  line : Line
  H : ℕ → Hilbert
  join : ∀ j, Split completedHilbert line.H (H j)
  put : ∀ j, Iso (H j) completedHilbert
  separate : ∀ i j, i ≠ j → ∀ u v, ⟪put i u, put j v⟫_ℂ = 0

namespace RegisteredClockBlocks

variable (Z : RegisteredClockBlocks) (V : Unitary completedHilbert completedHilbert)

/-- Both tails of the translating coordinate, on all multiplicities. -/
def cut (j : ℕ) : Op (Z.H j) :=
  (Z.join j).right.pull (Z.line.X.P {z | 3 * Δ Z.s j < |z|})

theorem cut_project (j : ℕ) : IsStarProjection (Z.cut j) := by
  let S : Set ℝ := {z | 3 * Δ Z.s j < |z|}
  have h : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_⟩
  · change (Z.join j).right.pull (Z.line.X.P S) * (Z.join j).right.pull (Z.line.X.P S) =
      (Z.join j).right.pull (Z.line.X.P S)
    rw [right_pull_mul, ← Z.line.X.inter S S h h, Set.inter_self]
  · unfold cut
    rw [← pullAdjoint, (Z.line.X.symm S h).adjoint_eq]

def entry (j : ℕ) : Iso (Z.H j) completedHilbert :=
  V.symm.toLinearIsometry.comp (Z.put j)

def inversePlaced (j : ℕ) (u : (Z.H j).E) : completedHilbert.E :=
  Z.entry V j (Z.cut j u)

def Q (j : ℕ) : Op completedHilbert :=
  if Z.s.floor ≤ j then transportProjection (Z.entry V j) (Z.cut j) else 0

theorem project (j : ℕ) : Body.project (Z.Q V j) := by
  unfold Q
  split
  · have h := transportProjection_project (Z.entry V j) (Z.cut_project j)
    exact ⟨h.isSelfAdjoint, h.isIdempotentElem.eq⟩
  · exact ⟨by simp [IsSelfAdjoint], by simp⟩

theorem apart : Pairwise (fun i j => Z.Q V i * Z.Q V j = 0) := by
  intro i j hij
  have orthogonal (v : (Z.H j).E) :
      (Z.entry V i).toContinuousLinearMap.adjoint (Z.entry V j v) = 0 := by
    apply ext_inner_left ℂ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    change ⟪V.symm (Z.put i u), V.symm (Z.put j v)⟫_ℂ = 0
    rw [LinearIsometryEquiv.inner_map_map]
    exact Z.separate i j hij u v
  unfold Q
  split
  · split
    · ext v
      simp only [transportProjection, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, orthogonal, map_zero, zero_apply]
    · exact mul_zero _
  · exact zero_mul _

theorem range_Q {j : ℕ} (hj : Z.s.floor ≤ j) :
    Set.range (Z.Q V j) = Set.range (Z.inversePlaced V j) := by
  rw [Q, ite_eq_left hj]
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨(Z.entry V j).toContinuousLinearMap.adjoint u, rfl⟩
  · rintro ⟨u, rfl⟩
    refine ⟨Z.entry V j u, ?_⟩
    change Z.entry V j (Z.cut j ((Z.entry V j).toContinuousLinearMap.adjoint (Z.entry V j u))) = _
    rw [adjointIso]
    rfl

theorem on_Q {j : ℕ} {p : completedHilbert.E → Prop} (hz : p 0)
    (h : Z.s.floor ≤ j → ∀ u, p (Z.inversePlaced V j u)) (v : completedHilbert.E) :
    p (Z.Q V j v) := by
  by_cases hj : Z.s.floor ≤ j
  · have hv : Z.Q V j v ∈ Set.range (Z.inversePlaced V j) :=
      (Z.range_Q V hj) ▸ ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := hv
    exact hu ▸ h hj u
  · rw [Q, ite_eq_right hj]
    exact hz

variable {c : Constants} {axes : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert) {J : ℝ}
    (d : Canonical.BH.HighClock (finalCut F p o) (registeredFactors F p o) J)

def ofClock : RegisteredClockBlocks :=
  ⟨d.s, d.line, d.H, d.join, d.put, d.separate⟩

theorem ofClock_inversePlaced (j : ℕ) (u : (d.H j).E) :
    (ofClock F p o d).inversePlaced F.placement.map j u =
      QG.Scalar.Microscopic.OpeningSourceBands.inversePlaced d j u := rfl

end RegisteredClockBlocks
end QG.Scalar.Integration
