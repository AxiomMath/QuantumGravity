import QG.Scalar.BlackHoles.Records.Release.ReleasedTrainPointwisePair

/-! The original Fourier test pulled through both the finite train and the
redated travelling Weyl on the admitted working-age release. -/

noncomputable section

open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.ScalarModel.RecordTape QG.ScalarModel.Null
open QG.Boson QG.Witness QG.Canonical.OldPrompt
open QG.Canonical.BH.Driven QG.Canonical.ReleasedColumn QG.Canonical.TrainTransfer
open QG.Scalar.Barriers

namespace QG.Scalar.Records

open RetainedTrain

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M₀ : Body.Assignment f p} {A : QG.Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M₀ A i h d ε C δ}
variable {r : Q.Settings}

private abbrev RedatedModes := ↥(joinOnlyPart Q)

set_option maxHeartbeats 1800000 in
/-- At each admitted working-age label, the original Fourier test is
pulled back by the adjoint of the finite train and then the adjoint of the
redated travelling Weyl. The bare column keeps its actual residual,
spectators, incident vacuum and free modulation. -/
theorem releasedCappedKernel_trainPrefix_redated_pair (V : Run Q r)
    (U : Unitary (Register (RedatedModes (Q := Q))) (Register (RedatedModes (Q := Q))))
    (I : QG.Canonical.BH.Inputs B) (hR : 0 < R) (v : x.H.E)
    (Γ : Shear c) (S : Sectors x.H) (β : WhiteBasis)
    (reset : Reset x Q.oldTrain.wave) (L : Iso x.H reset.carrier) (n : ℕ)
    (q : Front.Fine) (u : ℝ) (X : Space3)
    (hl : QG.Canonical.BH.valid B.clock.s (joinRedatedFine q R u X).1)
    (hu : (q,u,X) ∈ releaseWorkingAges)
    (ht : 3 * Δ B.clock.s q.1.1 < clockSpeed B.clock.s q.1.1 * u)
    (hs : selected (atAge q (loadTime R) u X)) (hp : q.2.1 = true)
    (hband : (I.released.row R hR (joinRedatedFine q R u X).1 hl q.2.2).flight.travelBand ⊆
      {k | outerBand R (k / M (joinRedatedFine q R u X).1)}) :
    let l := atAge q (loadTime R) u X
    let q' := joinRedatedFine q R u X
    let P := I.released.placement R
    let entered := Canonical.BH.analysed B.clock B.Y.Z l.1 (total l) l.2.2.1
      (I.released.line R (loadTime R) v l.1) u
    let residual := I.released.spatial.read l.1 (total l) l.2.2.1 (I.read.vac entered) (q,X)
    let W := P.residual.right.pull (unitaryOp (x.F.D (travelling I R hR q' hl)))
    let T := resetFinish_trainPrefixIso Γ S β reset n
    ∃ free : Unitary x.H x.H, (∀ w, freePhase x R u X w (free w)) ∧
      let bare := P.residual.right.pull (unitaryOp free)
        ((P.travel q.1.1).regroup (P.residual.pair residual
          (joinPromptSpectators I hR q' hl (I.released.incident.raw X x.o))))
      ∀ a j,
        let K := releasedCappedKernel V U I a j (q,u,X)
        ⟪L K, resetFinish_trainPrefix Γ S β reset
          (arrivalReleasedSection I R hR (loadTime R) v (q,u,X)) n⟫_ℂ =
          ⟪W.adjoint (T.toContinuousLinearMap.adjoint (L K)), bare⟫_ℂ := by
  intro l q' P entered residual W T
  obtain ⟨free, hfree, hPair⟩ := joinPrompt_released_redated_pair I hR q u X hl
    ((mem_releaseWorkingAges_iff (loadTime R) (q,u,X)).mp hu) hband
  refine ⟨free, hfree, ?_⟩
  intro bare a j K
  have hGate : QG.Canonical.BH.valid B.clock.s l ∧
      3 * Δ B.clock.s l.1 < clockSpeed B.clock.s l.1 * u ∧ selected l ∧ q.2.1 = true :=
    ⟨hl, ht, hs, hp⟩
  have hArrival : arrivalReleasedSection I R hR (loadTime R) v (q,u,X) = W bare := by
    unfold arrivalReleasedSection incidentTransferInput
    dsimp only
    rw [ite_eq_left hGate]
    exact (hPair residual x.o).1
  change ⟪L K, T (arrivalReleasedSection I R hR (loadTime R) v (q,u,X))⟫_ℂ = _
  rw [hArrival, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  rfl

end QG.Scalar.Records
