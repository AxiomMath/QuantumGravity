import QG.Scalar.Integration.Splitting.RegisteredCountExtension
import QG.Scalar.Integration.Splitting.RegisteredCountTransport
import QG.Scalar.Integration.LocalTests.RegisteredMiddleSeries
import QG.Scalar.Integration.LocalTests.RegisteredColourField

/-! Bounded middle representatives with the same count, motion and field laws. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel Boson Fields Scattering
open Scattering.RadialRegistration (base)
open RegisteredSubtraction (middle middle_count middle_project)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- The count-independent bound at each active dyad extends the exact middle
rows, retaining the step bound, signed motion and both field actions. -/
theorem exists_middleExtension (c : Constants) (visible first : ℕ) (stage : ℕ → ℕ)
    (K raw : ℕ → ℕ → Op completedHilbert) {C : ℝ} (hC : 0 ≤ C)
    (hHidden : Hidden c visible K C) (hFirst : visible + 7 ≤ first)
    (hSelect : ∀ j ≥ first, ∀ v : completedHilbert.E,
      let w := middle c visible stage j v
      ∑ i ∈ Finset.Icc (j - 7) (j + 4),
        outerVisibleCarrierProjection completedSectors c visible i stage w = w)
    (hRawSym : ∀ j ≥ first, ∀ n m (u v : completedHilbert.E),
      finiteCount (base c) n u → finiteCount (base c) m v →
        ⟪raw n j u, v⟫_ℂ = ⟪u, raw m j v⟫_ℂ)
    (hRawStep : ∀ j ≥ first, ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      finiteCount (base c) (n + 1) (raw n j v) ∧ ‖raw n j v‖ ≤ C * ((n : ℝ) + 1) * ‖v‖)
    (hRawMotion : ∀ j ≥ first, ∀ n (M : RadialMotion),
      Function.Commute (Complex.I • raw n j : Op completedHilbert) (M.act (base c)))
    (hBound : ∀ j ≥ first, ∃ L ≥ (0 : ℝ), ∀ n (v : completedHilbert.E),
      finiteCount (base c) n v → ‖middleRow c visible stage K raw j n v‖ ≤ L * ‖v‖) :
    ∃ T : ℕ → Op completedHilbert,
      Difference c visible first stage T (2 * C) ∧
      (∀ j ≥ first, ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
        let M := middle c visible stage j
        difference c visible stage T j v =
          M (raw n j (M v) - ∑' i, if visible ≤ i then commonTerm c visible stage K n i (M v) else 0)) ∧
      ∀ (out : Bool) (near : ℕ → Op completedHilbert),
        (∀ j ≥ visible, ∀ n,
          FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (K n j)) →
        (∀ j ≥ first, FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (near j)) →
        (∀ j ≥ first, ∀ n,
          FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (raw n j)) →
        FieldRows c visible first stage K near T out := by
  have hExt (j : ℕ) : ∃ Tj : Op completedHilbert, first ≤ j →
      IsSelfAdjoint Tj ∧ ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
        Tj v = middleRow c visible stage K raw j n v := by
    by_cases hj : first ≤ j
    · obtain ⟨B, hB, hNorm⟩ := hBound j hj
      obtain ⟨Tj, hSelf, _, hEq⟩ := extend_count_rows (x := base c)
        (middleRow c visible stage K raw j) hB
        (fun n m u v hu hv => middleRow_symmetric c visible stage K raw j n m hHidden
          (hFirst.trans hj) (hRawSym j hj n m) hu hv) hNorm
      exact ⟨Tj, fun _ => ⟨hSelf, hEq⟩⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose T hT using hExt
  have hRead (j : ℕ) (hj : first ≤ j) (n : ℕ) (v : completedHilbert.E)
      (hv : finiteCount (base c) n v) :
      difference c visible stage T j v = middleRow c visible stage K raw j n v := by
    let M := middle c visible stage j
    let R := raw n j - visibleSum c visible stage K (Finset.Icc (j - 7) (j + 4)) n
    have hIdem (w : completedHilbert.E) : M (M w) = M w :=
      DFunLike.congr_fun (middle_project c visible stage j).2 w
    change M (T j (M v)) = M (R (M v))
    rw [(hT j hj).2 n (M v) (middle_count c visible stage j hv)]
    change M (M (R (M (M v)))) = M (R (M v))
    simp only [hIdem]
  refine ⟨T, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro j hj
    have hM := (middle_project c visible stage j).1
    simp only [IsSelfAdjoint, difference, star_mul, hM.star_eq, (hT j hj).1.star_eq, mul_assoc]
  · intro j hj n v hv
    rw [hRead j hj n v hv]
    exact middleRow_step c visible stage K raw j n hC hHidden (hFirst.trans hj) (hRawStep j hj n) hv
  · intro j hj M
    exact count_extension_motion (c := c) (hT j hj).2 M fun n =>
      middleRow_motion c visible stage K raw j n hHidden (hFirst.trans hj) M (hRawMotion j hj n M)
  · intro j hj n v hv
    exact (hRead j hj n v hv).trans
      (middleRow_series c visible stage K raw j (hSelect j hj) (hFirst.trans hj) n v)
  · intro out near hHiddenAction hNearAction hRawAction
    refine ⟨hHiddenAction, hNearAction, fun j hj => ?_⟩
    have hMiddle := middle_action c visible stage j out
    have hVisibleAction (n : ℕ) :
        FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c))
          (visibleSum c visible stage K (Finset.Icc (j - 7) (j + 4)) n) := by
      unfold visibleSum
      refine FieldAction.sum _ _ fun i hi => ?_
      have hLower := (Finset.mem_Icc.mp hi).1
      have hStart := hFirst.trans hj
      have hD := visible_action c visible i stage out
      exact (hD.mul (hHiddenAction i (by omega) n)).mul hD
    have hAction : FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (T j) :=
      count_extension_field (c := c) (hT j hj).2 out fun n =>
        (hMiddle.mul ((hRawAction j hj n).sub (hVisibleAction n))).mul hMiddle
    exact (hMiddle.mul hAction).mul hMiddle

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
