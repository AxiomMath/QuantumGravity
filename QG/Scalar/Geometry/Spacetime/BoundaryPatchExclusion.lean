import QG.Scalar.Geometry.Spacetime.BoundaryAttachment

/-! An exterior comparison patch that can be attached on both sides
contradicts fullness of the old comparison. -/

noncomputable section
open Set

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment

/-- At an exterior point, fullness rules out an oriented, compatible local
comparison that traps the closed exterior segments on both sides. The
patch lies strictly on the same side of both original marks. -/
theorem Identification.IsFull.no_trapped_exterior_patch {A B : Wait}
    {O O' : Set Space3} {σ : SliceIdentification O O'} {F : Identification A B σ}
    (hFull : F.IsFull) (P : OpenComparison A B)
    (hFP : (OpenComparison.ofIdentification F).Compatible P)
    (hPA : P.source ⊆ A.domain O) (hPB : P.target ⊆ B.domain O')
    (hAI : OrdConnected A.times) (hBI : OrdConnected B.times)
    {CA CB : ℝ} (hCA : 0 ≤ CA) (hCB : 0 ≤ CB)
    (hSpeedA : CausalSpeedBound A CA) (hSpeedB : CausalSpeedBound B CB)
    (hFutureA : ∀ p ∈ P.source, ∀ v : Four, 0 ≤ v.1 → metricPair (A.metric p) v v ≤ 0 →
      0 ≤ (fderiv ℝ P.toFun p v).1)
    (hFutureB : ∀ p ∈ P.target, ∀ v : Four, 0 ≤ v.1 → metricPair (B.metric p) v v ≤ 0 →
      0 ≤ (fderiv ℝ P.invFun p v).1)
    (hSide : (∀ q ∈ P.source, A.time < q.1 ∧ B.time < (P.toFun q).1) ∨
      (∀ q ∈ P.source, q.1 < A.time ∧ (P.toFun q).1 < B.time))
    (hCompA : ClosedCausalComposition A) (hCompB : ClosedCausalComposition B)
    {u : Four} (hu : u ∈ P.source) (hOut : u ∉ F.source)
    (hTrapA : ∀ q ∉ F.source, (q,u) ∈ closure (towardsMarkedSliceGraph A) → q ∈ P.source)
    (hTrapB : ∀ q ∉ F.target, (q,P.toFun u) ∈ closure (towardsMarkedSliceGraph B) → q ∈ P.target) :
    False := by
  have hSide' (q) (hq : q ∈ P.source) :
      (A.time ≤ q.1 ↔ B.time ≤ (P.toFun q).1) ∧
        (q.1 ≤ A.time ↔ (P.toFun q).1 ≤ B.time) := by
    rcases hSide with h | h
    · obtain ⟨ha,hb⟩ := h q hq
      simp [ha.le,hb.le,ha.not_ge,hb.not_ge]
    · obtain ⟨ha,hb⟩ := h q hq
      simp [ha.le,hb.le,ha.not_ge,hb.not_ge]
  obtain ⟨Q,huQ,hFQ,hA,hB⟩ := OpenComparison.exists_attached_boundary_restriction P F hFP
    hPA hPB hAI hBI hCA hCB hSpeedA hSpeedB hFutureA hFutureB hSide' hCompA hCompB hu hTrapA hTrapB
  obtain ⟨G,hG,_,_⟩ := extend_by_patch F Q hFQ hA hB
  apply hOut
  apply (hFull G).1
  rw [hG]
  exact Or.inr huQ

end QG.Scalar.Geometry
