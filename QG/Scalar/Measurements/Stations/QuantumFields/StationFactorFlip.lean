import QG.Scalar.Laboratory.Paths.PathTensorSwap
import QG.Scalar.BlackHoles.Records.Memory.Algebra

/-! Exchange the first factors of two copies of a split. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Laboratory QG.Scalar.Records

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The flip exchanges the two copies of the left factor and fixes the
operators of their right factors, including the full commutant of the left range. -/
theorem stationFactorFlip {H R A B : Hilbert} (J : Split H H R)
    (K : Split A B H) (o : H.E) (ho : ‖o‖ = 1) :
    ∃ U : Unitary R R,
      (∀ T ∈ Set.range K.left.pull,
        unitaryOp U * J.left.pull T = J.right.pull T * unitaryOp U ∧
        unitaryOp U * J.right.pull T = J.left.pull T * unitaryOp U) ∧
      (∀ T ∈ commutant (Set.range K.left.pull),
        Commute (unitaryOp U) (J.left.pull T) ∧
        Commute (unitaryOp U) (J.right.pull T)) := by
  let f (p : (A.E × B.E) × (A.E × B.E)) : R.E :=
    J.pair (K.pair p.1.1 p.1.2) (K.pair p.2.1 p.2.2)
  let g (p : (A.E × B.E) × (A.E × B.E)) : R.E :=
    J.pair (K.pair p.2.1 p.1.2) (K.pair p.1.1 p.2.2)
  have hf : Total f := by
    let S := Submodule.span ℂ (Set.range f)
    apply (totalSpan _).mpr
    change Dense (S : Set R.E)
    apply Dense.of_closure
    apply ((totalSpan _).mp (pathTripleTotal K J)).mono
    change _ ≤ S.topologicalClosure
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a, b, y⟩, rfl⟩
    let P := pairWith (swapLegs J) (K.pair a b)
    have hP : IsClosed {x : H.E | P x ∈ S.topologicalClosure} :=
      S.isClosed_topologicalClosure.preimage P.continuous
    apply hP.closure_subset_iff.mpr ?_ (K.full y)
    change Submodule.span ℂ {x | ∃ c d, x = K.pair c d} ≤
      S.topologicalClosure.comap P.toLinearMap
    apply Submodule.span_le.mpr
    rintro _ ⟨c, d, rfl⟩
    exact S.le_topologicalClosure (Submodule.subset_span ⟨((a, b), (c, d)), rfl⟩)
  have hg : Total g := by
    apply (totalSpan _).mpr
    apply ((totalSpan _).mp hf).mono
    apply Submodule.span_mono
    rintro _ ⟨⟨⟨a, b⟩, c, d⟩, rfl⟩
    exact ⟨((c, b), (a, d)), rfl⟩
  obtain ⟨U, hU⟩ := totalEquiv hf hg (by
    ext p q
    simp only [f, g, Matrix.gram_apply, J.inner, K.inner]
    ring)
  have hFlip (a c : A.E) (b d : B.E) :
      unitaryOp U (J.pair (K.pair a b) (K.pair c d)) =
        J.pair (K.pair c b) (K.pair a d) :=
    hU ((a, b), (c, d))
  refine ⟨U, ?_, ?_⟩
  · rintro _ ⟨X, rfl⟩
    constructor <;> apply onTotal hf <;> rintro ⟨⟨a, b⟩, c, d⟩ <;>
      simp only [f, mul_apply_eq_comp, J.first, J.second, K.first, hFlip]
  · intro T hT
    have hNonzero : ∃ a : A.E, a ≠ 0 := by
      by_contra! hZero
      have hoZero : o = 0 := by
        apply eqByTotal (pairTotal K)
        rintro ⟨a, b⟩
        have hPair : K.pair a b = 0 := by
          change pairWith K b a = 0
          rw [hZero a, map_zero]
        simp only [hPair, inner_zero_left]
      simp [hoZero] at ho
    obtain ⟨a, ha⟩ := hNonzero
    let z := NormedSpace.normalize a
    have hz : ‖z‖ = 1 := NormedSpace.norm_normalize ha
    obtain ⟨Y, rfl⟩ : T ∈ Set.range K.right.pull :=
      ⟨sandwich (pairWith (swapLegs K) z) T,
        left_of_commute (swapLegs K) z hz T (fun X => hT _ (Set.mem_range_self X))⟩
    constructor <;> apply onTotal hf <;> rintro ⟨⟨a, b⟩, c, d⟩ <;>
      simp only [f, mul_apply_eq_comp, J.first, J.second, K.second, hFlip]

end QG.Scalar.Measurements.Stations
