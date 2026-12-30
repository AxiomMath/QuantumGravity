import QG.Scalar.Integration.Operations.ClockNeighbourGrowth
import QG.Scalar.Integration.Operations.DyadicSquareGates

/-! Install common heights, gates and mesh using one selected dyadic stage. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH QG.Canonical.ClockMargins

variable {A : ScheduleInputs} (S : StageSchedule A)

def StageSchedule.clockHeight (j : ℕ) : ℝ := max 100 (S.dyadicDepth j : ℝ)

private theorem StageSchedule.clockHeight_slow :
    Tendsto S.clockHeight atTop atTop ∧ subpower atTop r S.clockHeight 0 ∧
      ∀ j, 0 < S.clockHeight j := by
  obtain ⟨hTop, hSlow, _⟩ := S.dyadicDepth_spec
  have hSame : S.clockHeight =ᶠ[atTop] (fun j => (S.dyadicDepth j : ℝ)) :=
    (hTop.eventually_ge_atTop 100).mono fun _ hj => max_eq_right hj
  refine ⟨hTop.congr' hSame.symm, ?_, fun j =>
    (by norm_num : (0 : ℝ) < 100).trans_le (le_max_left _ _)⟩
  intro ε hε
  exact (hSame.and (hSlow ε hε)).mono fun j ⟨hj,h⟩ => by simpa only [hj] using h

private theorem StageSchedule.clockHeight_adjacent
    (hStep : ∀ j, S.dyadicDepth (j + 1) = S.dyadicDepth j ∨
      S.dyadicDepth (j + 1) = S.dyadicDepth j + 1) (j : ℕ) :
    S.clockHeight (j + 1) / S.clockHeight j ∈ Icc 1 1.02 := by
  have hBelow : (100 : ℝ) ≤ S.clockHeight j := le_max_left _ _
  have hPos : 0 < S.clockHeight j := (by norm_num : (0 : ℝ) < 100).trans_le hBelow
  have hl : S.clockHeight j ≤ S.clockHeight (j + 1) := by
    apply max_le_max le_rfl
    exact_mod_cast (show S.dyadicDepth j ≤ S.dyadicDepth (j + 1) by rcases hStep j with h | h <;> omega)
  have hu : S.clockHeight (j + 1) ≤ S.clockHeight j + 1 := by
    apply max_le
    · linarith
    · have h : S.dyadicDepth (j + 1) ≤ S.dyadicDepth j + 1 := by rcases hStep j with h | h <;> omega
      have h' : (S.dyadicDepth (j + 1) : ℝ) ≤ (S.dyadicDepth j : ℝ) + 1 := by exact_mod_cast h
      have hMax : (S.dyadicDepth j : ℝ) ≤ S.clockHeight j := le_max_right _ _
      linarith
  exact ⟨(le_div_iff₀ hPos).2 (by simpa using hl), (div_le_iff₀ hPos).2 (by linarith)⟩

/-- The supplied threshold, bandwidth, triggers and speed controls are
used on the common chosen depth. Heights, gates and mesh are installed
before the native rows are chosen. -/
def StageSchedule.installedDyadicClockSchedule
    (s : Schedule)
    (hStep : ∀ j, S.dyadicDepth (j + 1) = S.dyadicDepth j ∨
      S.dyadicDepth (j + 1) = S.dyadicDepth j + 1) : Schedule :=
  withRoundedClockMesh (withDyadicGates {
    __ := s
    h := S.clockHeight
    m := S.dyadicDepth
    slow := by
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact S.clockHeight_slow
      · exact s.slow s.Λ (by simp)
      · exact s.slow s.band (by simp)
      · exact S.dyadicDepth_spec
    adjacent := S.clockHeight_adjacent hStep })

/-- One dyadic selection gives the original rounded-clock partition and
all certified enlarged clock gain comparisons on its installed schedule. -/
theorem StageSchedule.installedDyadicClockSchedule_spec
    (p : ℕ → ℕ) (hStart : ∀ n, S.start n = r (p n))
    (hGap : ∀ n, p n + 12 ≤ p (n + 1)) (s : Schedule)
    (hThreshold : Monotone s.Λ) (width : ℕ) (hw : 0 < width) :
    let σ := S.installedDyadicClockSchedule s (S.dyadicDepth_spacing p hStart hGap).1
    mesh σ ∧ Nonempty (ScheduleBounds σ) := by
  let σ := S.installedDyadicClockSchedule s (S.dyadicDepth_spacing p hStart hGap).1
  have hm : σ.m = S.dyadicDepth := rfl
  refine ⟨?_, ⟨S.clockScheduleBounds p hStart hGap σ hm hThreshold width hw⟩⟩
  exact ⟨(roundedClockMesh_spec _).1, S.dyadicGain_tendsto σ hm, (roundedClockMesh_spec _).2⟩

end QG.Scalar.Integration
