import QG.Scalar.Integration.ClockLines.RegisteredLineReversal

/-! Pure-pair transport on the original and two exchanged line summands. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredClockBlocks

open QG.ScalarModel QG.Witness QG.Boson

set_option autoImplicit false

variable (Z : RegisteredClockBlocks) (c : Constants) (j : ℕ)

set_option quotPrecheck false in
local notation "M" => (elementaryInputs c).witness.θ.boundary.symmetry.mate
set_option quotPrecheck false in
local notation "putPair" => (fun (u : completedHilbert.E) (a : Z.line.H.E) =>
  Z.put j ((Z.join j).pair u a))

/-- The two positive pair actions and reversal determine one transported
input for every line vector, with the original and added coordinates prescribed. -/
theorem lineSplit_put {P A N : Op completedHilbert}
    (hP : IsStarProjection P) (hA : IsStarProjection A) (_hN : IsStarProjection N)
    (hPA : P * A = 0) (hPN : P * N = 0) (hAN : A * N = 0) (hsum : P + A + N = 1)
    (hExchange : ∀ u, M (A u) = N (M u))
    (U : Op completedHilbert) (hMate : Function.Commute M U)
    (V W : completedHilbert.E → completedHilbert.E) (hW : ∀ u, A (W u) = W u)
    (hReversal : ∀ u a, M (putPair u a) = putPair (M u) (lineReflection Z.line a))
    (hOriginal : ∀ u a, U (putPair (P u) a) = putPair (P (V u)) a)
    (hAdded : ∀ u a, U (putPair (A u) a) = putPair (W u) a) :
    ∀ u, ∃ z, (∀ a, U (putPair u a) = putPair z a) ∧ P z = P (V u) ∧ A z = W u := by
  let m : completedHilbert.E → completedHilbert.E := M
  change (∀ u, m (A u) = N (m u)) at hExchange
  change Function.Commute m U at hMate
  change (∀ u a, m (putPair u a) = putPair (m u) (lineReflection Z.line a)) at hReversal
  have hm : Function.Involutive m := (elementaryInputs c).witness.θ.boundary.symmetry.involutive
  have hBack (u : completedHilbert.E) : m (N u) = A (m u) := by
    calc
      m (N u) = m (N (m (m u))) := congrArg (fun v => m (N v)) (hm u).symm
      _ = m (m (A (m u))) := congrArg m (hExchange (m u)).symm
      _ = A (m u) := hm _
  have hNegative (u : completedHilbert.E) (a : Z.line.H.E) :
      U (putPair (N u) a) = putPair (m (W (m u))) a := by
    apply hm.injective
    calc
      m (U (putPair (N u) a)) = U (m (putPair (N u) a)) := hMate _
      _ = U (putPair (A (m u)) (lineReflection Z.line a)) := by rw [hReversal, hBack]
      _ = putPair (W (m u)) (lineReflection Z.line a) := hAdded (m u) _
      _ = m (putPair (m (W (m u))) a) := by rw [hReversal, hm]
  have hadd (u v : completedHilbert.E) (a : Z.line.H.E) :
      putPair (u + v) a = putPair u a + putPair v a := by
    change Z.put j (pairWith (Z.join j) a (u + v)) =
      Z.put j (pairWith (Z.join j) a u) + Z.put j (pairWith (Z.join j) a v)
    rw [map_add, map_add]
  have hAP : A * P = 0 := by
    simpa only [star_mul, hA.isSelfAdjoint.star_eq, hP.isSelfAdjoint.star_eq, star_zero]
      using congrArg star hPA
  intro u
  let uN := m (W (m u))
  have hfixN : N uN = uN :=
    (hExchange (W (m u))).symm.trans (congrArg m (hW (m u)))
  have hparts : u = P u + A u + N u := (DFunLike.congr_fun hsum u).symm
  refine ⟨P (V u) + W u + uN, ?_, ?_, ?_⟩
  · intro a
    calc
      U (putPair u a) = U (putPair (P u + A u + N u) a) :=
        congrArg (fun v => U (putPair v a)) hparts
      _ = putPair (P (V u) + W u + m (W (m u))) a := by
        simp only [hadd, map_add, hOriginal, hAdded, hNegative]
  · have h₁ : P (W u) = 0 := by
      rw [← hW u]
      exact DFunLike.congr_fun hPA (W u)
    have h₂ : P uN = 0 := by
      rw [← hfixN]
      exact DFunLike.congr_fun hPN uN
    rw [map_add, map_add, show P (P (V u)) = P (V u) from
      DFunLike.congr_fun hP.isIdempotentElem.eq (V u), h₁, h₂, add_zero, add_zero]
  · have h₁ : A (P (V u)) = 0 := DFunLike.congr_fun hAP (V u)
    have h₂ : A uN = 0 := by
      rw [← hfixN]
      exact DFunLike.congr_fun hAN uN
    rw [map_add, map_add, h₁, h₂, hW, zero_add, add_zero]

end QG.Scalar.Integration.RegisteredClockBlocks
