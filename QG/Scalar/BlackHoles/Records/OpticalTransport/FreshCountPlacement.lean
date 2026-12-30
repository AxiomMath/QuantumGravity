import QG.Scalar.BlackHoles.Records.OpticalTransport.FreshCountReceipt

/-! The relative placement acts on the field, with the same internal stock
operator on the placed receipt columns and the unplaced guide readout. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.RelayBank

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}

/-- The exact pose representation commutes with a self-adjoint operator on
the internal stock. It need not leave the field or rotor vector fixed. -/
theorem placed_commutes_internal_stock (F : Canonical.AppliedControls.Frame E)
    {A : Op E.internal} (hA : IsSelfAdjoint A) :
    Commute (E.kit.split.right.pull (E.extras.left.pull A)) (unitaryOp E.placed) := by
  let C := E.kit.split.right.pull (E.extras.left.pull A)
  let L := E.localFrame.right.pull A
  have hC : C.adjoint = C := by
    simp only [C, ← pullAdjoint, hA.adjoint_eq]
  have hL : L.adjoint = L := by
    simp only [L, ← pullAdjoint, hA.adjoint_eq]
  have hs (u : E.unsituated.E) (y : E.frame.body.E) :
      C (F.tensor.pair u y) = F.tensor.pair (L u) y := by
    have he : C.comp (pairWith F.tensor y) = (pairWith F.tensor y).comp L := by
      apply onTotal (pairTotal E.localFrame)
      rintro ⟨v,w⟩
      change C (F.tensor.pair (E.localFrame.pair v w) y) =
        F.tensor.pair (L (E.localFrame.pair v w)) y
      rw [F.simple]
      simp only [C, L, E.kit.split.second, E.extras.first, E.localFrame.second, F.simple]
    exact DFunLike.congr_fun he u
  apply onTotal (pairTotal F.tensor)
  rintro ⟨u,y⟩
  apply eqByTotal (pairTotal F.tensor)
  rintro ⟨v,z⟩
  change ⟪F.tensor.pair v z, C (E.placed (F.tensor.pair u y))⟫_ℂ =
    ⟪F.tensor.pair v z, E.placed (C (F.tensor.pair u y))⟫_ℂ
  have hi := ContinuousLinearMap.adjoint_inner_right C
    (F.tensor.pair v z) (E.placed (F.tensor.pair u y))
  rw [hC] at hi
  rw [hi, hs, hs, (E.positionRep _ _).2, (E.positionRep _ _).2]
  apply integral_congr_ae
  filter_upwards [(F.chart (F.tensor.pair (L v) z)).symm.trans (F.relative (L v) z),
    (F.chart (E.placed (F.tensor.pair u y))).symm.trans (F.placed u y),
    (F.chart (F.tensor.pair v z)).symm.trans (F.relative v z),
    (F.chart (E.placed (F.tensor.pair (L u) y))).symm.trans (F.placed (L u) y)]
    with a h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  simp only [inner_smul_left, inner_smul_right]
  let K := E.localFrame.left.pull (Canonical.AppliedControls.poseOp x a (F.rotation a.2))
  have ha := ContinuousLinearMap.adjoint_inner_right L v (K u)
  rw [hL] at ha
  change F.rotorWave y a * (conj (F.rotorWave z a) * ⟪L v, K u⟫_ℂ) =
    F.rotorWave y a * (conj (F.rotorWave z a) * ⟪v, K (L u)⟫_ℂ)
  rw [← ha]
  have hh := (split_commute E.localFrame (Canonical.AppliedControls.poseOp x a (F.rotation a.2)) A).symm
  exact congrArg (fun t => F.rotorWave y a * (conj (F.rotorWave z a) * ⟪v, t⟫_ℂ))
    (DFunLike.congr_fun hh.eq u)

variable {F : Barrier} {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t} {P : Tape}
variable {D : Receiver t L P} {Y : Engine E}

/-- The placed local guard and the stock guard used by installed detector
delivery are the same bounded operator on the kit. -/
theorem placedGuideOperator_eq_stock (F : Canonical.AppliedControls.Frame E)
    (G : Lines Y D) {A : Op G.guides} (hA : IsSelfAdjoint A) :
    placedGuideOperator G A = E.kit.split.right.pull (E.extras.left.pull (G.system.left.pull A)) := by
  have hp : IsSelfAdjoint (G.system.left.pull A) := by
    apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
    rw [← pullAdjoint, hA.adjoint_eq]
  have hc := placed_commutes_internal_stock F hp
  ext v
  have h := DFunLike.congr_fun hc.eq (E.placed.symm v)
  change E.kit.split.right.pull (E.extras.left.pull (G.system.left.pull A))
      (E.placed (E.placed.symm v)) =
    E.placed (E.kit.split.right.pull (E.extras.left.pull (G.system.left.pull A)) (E.placed.symm v)) at h
  rw [E.placed.apply_symm_apply] at h
  exact h.symm

end QG.Scalar.Records
