import QG.Scalar.Integration.Placement.RegisteredClockBlocks
import QG.Scalar.Integration.ClockLines.RegisteredLineCharacters

/-! Adjoint tests on the original put and its physical translations. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel Recognition Witness Boson
open private momentumSpectral from QG.Scalar.BlackHoles.Microscopic.Clocks.LateMomentum

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- If the ambient adjoint preserves the placed pure pairs with the same
line vector, compression of the ambient map reads only the placed input. -/
theorem put_adjoint_of_pairs (Z : RegisteredClockBlocks) (j : ℕ) (T : Op completedHilbert)
    (h : ∀ u a, ∃ z,
      T.adjoint (Z.put j ((Z.join j).pair u a)) = Z.put j ((Z.join j).pair z a))
    (v : completedHilbert.E) :
    let W := (Z.put j).toContinuousLinearMap
    W.adjoint (T v) = W.adjoint (T (W (W.adjoint v))) := by
  let W := (Z.put j).toContinuousLinearMap
  change W.adjoint (T v) = W.adjoint (T (W (W.adjoint v)))
  apply eqByTotal (pairTotal (Z.join j))
  rintro ⟨u, a⟩
  obtain ⟨z, hz⟩ := h u a
  change T.adjoint (W ((Z.join j).pair u a)) = W ((Z.join j).pair z a) at hz
  have hPair (b : completedHilbert.E) :
      ⟪(Z.join j).pair u a, W.adjoint (T b)⟫_ℂ =
        ⟪(Z.join j).pair z a, W.adjoint b⟫_ℂ := by
    rw [W.adjoint_inner_right, ← T.adjoint_inner_left, hz, W.adjoint_inner_right]
  rw [hPair, hPair]
  exact congrArg (fun w => ⟪(Z.join j).pair z a, w⟫_ℂ)
    (adjointIso (Z.put j) (W.adjoint v)).symm

/-- Negating the displacement gives the adjoint of physical translation. -/
theorem lineTranslate_adjoint {c : Constants} (x : Realized c) (Y : Space3) :
    (Canonical.SpatialInput.translate x Y).adjoint = Canonical.SpatialInput.translate x (-Y) := by
  have hStar : star (lineCharacters.val Y) = lineCharacters.val (-Y) :=
    (lineCharacters.star_eq Y).symm
  rw [← lineCharacters_translate x Y, ← lineCharacters_translate x (-Y),
    boundedAdj (momentumSpectral x) (lineCharacters.bb Y), hStar]

end QG.Scalar.Integration.RegisteredClockBlocks
