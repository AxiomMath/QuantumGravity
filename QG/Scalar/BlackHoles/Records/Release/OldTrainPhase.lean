import QG.Scalar.BlackHoles.Records.Release.TrainPhase

/-! Specialization to the same Plan's inherited train transfer. -/

noncomputable section

open Filter
open scoped Topology
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.ScalarModel.Null QG.Boson QG.Scalar.Laboratory
open QG.Canonical.BH.Driven QG.Canonical.TrainTransfer
open QG.Scalar.Binding.ReceiptCubicSquare (difference_swap₁ difference_swap₂)

namespace QG.Scalar.Records.RetainedTrain

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J₀ : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System field f J₀ F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : QG.Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ}

/-- The whole-train witness has the original wave packet type. Its installed
phase is the conjugate of the unique original-basis projected Wick limit. -/
theorem oldTrain_phase_and_reset (Q : Plan M A i h d ε C δ)
    {U : Iso Letters x.H} {η : ℝ} {Φ : Channel x.H Q.oldTrain.tape.H}
    (W : WholeTrain (tape := Q.oldTrain.tape) Q.oldTrain.wave Q.oldTrain.body
      Q.oldTrain.bank Q.oldTrain.channel Φ Q.oldTrain.shell U η)
    (Γ : Shear c) (S : Sectors x.H) (whiteBasis : WhiteBasis)
    (hCut : x.θ.boundary.cut.cut = Γ.cut)
    (hBasis : x.θ.boundary.cut.basis = QG.Boson.frame whiteBasis)
    (hJoint : ∀ n, x.θ.boundary.cut.joint n = S.joint whiteBasis n) :
    ∃ V : Unitary x.H x.H,
      (∀ v, Tendsto (fun n : ℕ => S.cylinder whiteBasis
        (wickCubic_measurable (fun i j k : Fin n =>
          trainCubicCoeff Γ Q.oldTrain.wave whiteBasis i.val j.val k.val))
        (-1 / c.hbar) v) atTop (𝓝 (V v))) ∧
      W.reset.phase = (x.J.symm.trans V).trans x.J ∧
      (∀ v, W.reset.finish true v = W.reset.split.left.pull (unitaryOp ((x.J.symm.trans V).trans x.J))
        (W.reset.exchange (W.reset.split.pair (((x.J.symm.trans V).trans x.J).symm v) (W.reset.basis 0)))) ∧
      (∀ v, W.physical = true → W.ideal v =
        W.reset.split.left.pull (unitaryOp ((x.J.symm.trans V).trans x.J))
          (W.reset.exchange (W.reset.split.pair (((x.J.symm.trans V).trans x.J).symm v) (W.reset.basis 0)))) := by
  let D := trainCubicCoeff Γ Q.oldTrain.wave whiteBasis
  have hSym : CubicSymmetric D :=
    ⟨fun _ _ _ => difference_swap₁ Γ _ _ _ _, fun _ _ _ => difference_swap₂ Γ _ _ _ _⟩
  obtain ⟨V, hV⟩ := QG.Scalar.Binding.ReceiptWickPhase.exists_prefix_phase S whiteBasis D hSym
    (trainCubicCoeff_summable Γ Q.oldTrain.wave whiteBasis) (-1 / c.hbar)
  have hEq := resetPhase_eq_of_prefix_limit Γ S whiteBasis hCut hBasis hJoint
    (oldTrain_wave_valid Q) W.reset V hV
  have hOrdered (v : x.H.E) := resetFinish_true_ordered W.reset v
  simp_rw [hEq] at hOrdered
  refine ⟨V, hV, hEq, hOrdered, fun v hv => ?_⟩
  rw [W.idealAction v, hv]
  exact hOrdered v

end QG.Scalar.Records.RetainedTrain
