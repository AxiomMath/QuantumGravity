import QG.Scalar.Integration.Placement.RegisteredClockBlockActions

/-! Test preservation of the full clock cut on joined pairs before installation. -/

noncomputable section

open ContinuousLinearMap Set

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 750000

variable (Z : RegisteredClockBlocks) (j : ℕ)

/-- Testing a bounded operator on the cut of every joined pair suffices
for preservation of the full two-sided clock range. -/
theorem mapsTo_cutRange_of_cut_pairs (hj : Z.s.floor ≤ j) (T : Op completedHilbert)
    (hPair : ∀ (u : completedHilbert.E) (a : Z.line.H.E),
      T (Z.put j (Z.cut j ((Z.join j).pair u a))) ∈ Z.cutRange j) :
    MapsTo T (Z.cutRange j) (Z.cutRange j) := by
  let V : Unitary completedHilbert completedHilbert :=
    LinearIsometryEquiv.refl ℂ completedHilbert.E
  let P := Z.Q V j
  let L := (Z.put j).toContinuousLinearMap.comp (Z.cut j)
  have hRange : Set.range P = Z.cutRange j := Z.range_Q V hj
  have hFixed : P.comp (T.comp L) = T.comp L := by
    apply ContinuousLinearMap.ext_on (Z.join j).full
    rintro _ ⟨u, a, rfl⟩
    have hMem : T (Z.put j (Z.cut j ((Z.join j).pair u a))) ∈ Set.range P := by
      rw [hRange]
      exact hPair u a
    obtain ⟨w, hw⟩ := hMem
    change P (T (Z.put j (Z.cut j ((Z.join j).pair u a)))) =
      T (Z.put j (Z.cut j ((Z.join j).pair u a)))
    rw [← hw]
    exact DFunLike.congr_fun (Z.project V j).2 w
  rintro _ ⟨v, rfl⟩
  rw [← hRange]
  exact ⟨T (Z.put j (Z.cut j v)), DFunLike.congr_fun hFixed v⟩

/-- A bounded operator that leaves the line vector of every put pair
untouched preserves the full two-sided clock range. -/
theorem mapsTo_cutRange_of_pairs (hj : Z.s.floor ≤ j) (T : Op completedHilbert)
    (hPair : ∀ (u : completedHilbert.E) (a : Z.line.H.E), ∃ z,
      T (Z.put j ((Z.join j).pair u a)) = Z.put j ((Z.join j).pair z a)) :
    MapsTo T (Z.cutRange j) (Z.cutRange j) := by
  apply Z.mapsTo_cutRange_of_cut_pairs j hj T
  intro u a
  let P := Z.line.X.P {z | 3 * Δ Z.s j < |z|}
  obtain ⟨z, hz⟩ := hPair u (P a)
  refine ⟨(Z.join j).pair z a, ?_⟩
  change Z.put j ((Z.join j).right.pull P ((Z.join j).pair z a)) =
    T (Z.put j ((Z.join j).right.pull P ((Z.join j).pair u a)))
  rw [(Z.join j).second, (Z.join j).second]
  exact hz.symm

end QG.Scalar.Integration.RegisteredClockBlocks
