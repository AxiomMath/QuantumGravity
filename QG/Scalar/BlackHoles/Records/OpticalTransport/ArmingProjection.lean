import QG.Canonical.BlackHoles.PortHistory
import QG.Scalar.BlackHoles.Records.Memory.Flagged
import QG.Scalar.BlackHoles.Records.Memory.Tensor

/-! The exact armed projection in the installed field, port and rotor split. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness
open Canonical.BH.Driven

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {E : Base x d R} {T : Ports E t}

private def armedPortGenerators (P : PortBank T) : Set E.internal.E :=
  {u | ∃ b n v, u = P.sector true b n v}

/-- The closed span includes both loan sectors, all relay and contact
occupations, and every internal spectator vector. -/
def armedPortSpace (P : PortBank T) : Submodule ℂ E.internal.E :=
  (Submodule.span ℂ (armedPortGenerators P)).topologicalClosure

instance (P : PortBank T) : CompleteSpace (armedPortSpace P) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The internal orthogonal projection onto the armed port space. -/
def armedPortProjector (P : PortBank T) : Op E.internal :=
  (armedPortSpace P).starProjection

theorem armedPortProjector_sector (P : PortBank T)
    (a b : Bool) (n : PortOccupations t) (v : P.spectators.E) :
    armedPortProjector P (P.sector a b n v) = if a then P.sector a b n v else 0 := by
  cases a
  · change (armedPortSpace P).starProjection (P.sector false b n v) = 0
    apply (Submodule.starProjection_apply_eq_zero_iff _).mpr
    rw [armedPortSpace, Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨b', n', v', rfl⟩ := hu
      exact P.separated true b' n' false b n v' v (by simp)
    | zero => rw [inner_zero_left]
    | add u w _ _ h₁ h₂ => rw [inner_add_left, h₁, h₂, zero_add]
    | smul z u _ h => rw [inner_smul_left, h, mul_zero]
  · change (armedPortSpace P).starProjection (P.sector true b n v) = P.sector true b n v
    apply Submodule.starProjection_eq_self_iff.mpr
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨b, n, v, rfl⟩)

/-- The armed test acts on the internal stock factor of the placed kit. -/
def canonicalArmingOperator (P : PortBank T) : Op E.kit.H :=
  (transportSplit E.kit.split E.placed.symm).right.pull
    (E.extras.left.pull (armedPortProjector P))

theorem canonicalArmingProjection (P : PortBank T) :
    ArmingProjection P (canonicalArmingOperator P) := by
  let J := transportSplit E.kit.split E.placed.symm
  have hP : IsStarProjection (armedPortProjector P) := isStarProjection_starProjection
  have hA : IsStarProjection (canonicalArmingOperator P) :=
    split_left_projection (swapLegs J) (split_left_projection E.extras hP)
  refine ⟨⟨hA.isSelfAdjoint, hA.isIdempotentElem.eq⟩, fun a b n v w g => ?_⟩
  change J.right.pull (E.extras.left.pull (armedPortProjector P))
    (J.pair v (E.extras.pair (P.sector a b n w) g)) =
      if a then J.pair v (E.extras.pair (P.sector a b n w) g) else 0
  rw [J.second, E.extras.first, armedPortProjector_sector]
  cases a
  · change J.pair v (E.extras.pair 0 g) = 0
    rw [show E.extras.pair 0 g = 0 from map_zero (pairWith E.extras g)]
    exact map_zero (pairWith (swapLegs J) v)
  · rfl

/-- The stock characteristic commutes with the armed projection on every
complete occupation column, with any internal spectator vector. -/
theorem armedPortProjector_stock_commutes_on_sector (P : PortBank T)
    (q : ℝ) (a b : Bool) (n : PortOccupations t) (v : P.spectators.E) :
    let B := E.charges.bounded (forward 1 q)
    let A := armedPortProjector P
    (A * B) (P.sector a b n v) = (B * A) (P.sector a b n v) := by
  intro B A
  simp only [mul_apply_eq_comp, A, armedPortProjector_sector]
  change armedPortProjector P (E.charges.bounded (forward 1 q) (P.sector a b n v)) = _
  rw [P.energy, map_smul, armedPortProjector_sector]
  cases a
  · simp
  · exact (P.energy q true b n v).symm

/-- Every bounded Borel stock test has the same commutation on covered
columns. The stock characters are total in the cyclic spectral space
of each individual column. -/
theorem armedPortProjector_stock_bounded_commutes_on_sector (P : PortBank T)
    (a b : Bool) (n : PortOccupations t) (v : P.spectators.E)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    (armedPortProjector P * E.charges.bounded f) (P.sector a b n v) =
      (E.charges.bounded f * armedPortProjector P) (P.sector a b n v) := by
  let u := P.sector a b n v
  let A := armedPortProjector P
  let k : ℂ := if a then 1 else 0
  let J := ((fromSpectral E.charges).repr u).iso.toContinuousLinearMap
  let := E.charges.finite u
  have hu : A u = k • u := by
    dsimp only [A, u, k]
    rw [armedPortProjector_sector]
    cases a <;> simp
  have hJ : A.comp J = k • J := by
    apply onTotal ((characterTests wave waveBB waveZero waveAdd waveNeg waveDetermines).total
      (E.charges.law u))
    intro q
    change A ((fromSpectral E.charges).eval (wave q) u) =
      k • (fromSpectral E.charges).eval (wave q) u
    rw [← boundedEval E.charges (waveBB q), waveForward one_pos]
    have h := armedPortProjector_stock_commutes_on_sector P (-q * 1) a b n v
    change A (E.charges.bounded (forward 1 (-q * 1)) u) =
      E.charges.bounded (forward 1 (-q * 1)) (A u) at h
    rw [h, hu, map_smul]
  change A (E.charges.bounded f u) = E.charges.bounded f (A u)
  rw [hu, map_smul, boundedEval E.charges hf]
  exact DFunLike.congr_fun hJ (sqRep (E.charges.law u) f)

/-- In particular, the exact arm test commutes with each measurable
stock spectral projection on all covered columns. -/
theorem armedPortProjector_stock_projection_commutes_on_sector (P : PortBank T)
    (a b : Bool) (n : PortOccupations t) (v : P.spectators.E)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (armedPortProjector P * E.charges.P S) (P.sector a b n v) =
      (E.charges.P S * armedPortProjector P) (P.sector a b n v) := by
  rw [← boundedInd E.charges hS]
  exact armedPortProjector_stock_bounded_commutes_on_sector P a b n v (indBB hS)

end QG.Scalar.Records
