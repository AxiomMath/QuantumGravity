import QG.Scalar.BlackHoles.Binding.Receipts.TrainNumber
import QG.Scalar.BlackHoles.Records.Memory.Tensor

/-! Compose the tape read and the body channel on the supplied splits, using
the normal idle extensions on the full Hilbert carriers. -/

noncomputable section
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.RecordTape QG.Witness QG.Recognition QG.Scalar.Records

namespace QG.Scalar.Binding.TrainJointRead

variable {H H' K K' A B : Hilbert}

private theorem coordinates_exists {ι : Type} [Countable ι]
    (J : Split H K A) (b : HilbertBasis ι ℂ K.E) :
    ∃ V : Unitary A (joint H ι), ∀ x y, V (J.pair x y) = tensorVector b x y := by
  obtain ⟨V, hV⟩ := totalEquiv (pairTotal J) (tensorTotal H b) (Matrix.ext fun p q => by
    rw [Matrix.gram_apply, Matrix.gram_apply]
    exact (J.inner p.1 p.2 q.1 q.2).trans (tensorInner b p.1 q.1 p.2 q.2).symm)
  exact ⟨V, fun x y => hV (x,y)⟩

private theorem amplify_tensor {ι : Type} [Countable ι] (b : HilbertBasis ι ℂ K.E)
    (T : Between H H') (x : H.E) (y : K.E) :
    amplify ι T (tensorVector b x y) = tensorVector b (T x) y :=
  lp.ext (funext fun i => map_smul T ⟪b i,y⟫_ℂ x)

private theorem inclusion_unitary_pull (V : Unitary B A) (T : Op B) (x : B.E) :
    (inclusionChannel V.symm.toLinearIsometry).pull T (V x) = V (T x) := by
  simp only [inclusionChannel, twoBranch, add_apply, sandwichZero, add_zero]
  change V.symm.toLinearIsometry.toContinuousLinearMap.adjoint (T (V.symm (V x))) = _
  have h : V.symm.toLinearIsometry.toContinuousLinearMap.adjoint =
      V.toLinearIsometry.toContinuousLinearMap := V.symm.adjoint_eq_symm
  rw [h, V.symm_apply_apply]
  rfl

private theorem extend_first_exists (J : Split H K A) (D : Split H' K B) (P : Channel H H') :
    ∃ C : Channel A B, ∀ T Y,
      C.pull (D.left.pull T * D.right.pull Y) = J.left.pull (P.pull T) * J.right.pull Y := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ K.E
  let _ := QG.Registration.countableBasisIndex b
  obtain ⟨U, hU⟩ := coordinates_exists J b
  obtain ⟨V, hV⟩ := coordinates_exists D b
  let E := extendChannel ι P
  let R := inclusionChannel V.symm.toLinearIsometry
  refine ⟨postChannel (process E U.toLinearIsometry) R, fun T Y => ?_⟩
  let Z := R.pull (D.left.pull T * D.right.pull Y)
  have hZ (x : H'.E) (y : K.E) : Z (tensorVector b x y) = tensorVector b (T x) (Y y) := by
    unfold Z R
    rw [← hV, inclusion_unitary_pull, mul_apply_eq_comp, D.second, D.first, hV]
  apply onTotal (pairTotal J)
  rintro ⟨z,w⟩
  apply eqByTotal (pairTotal J)
  rintro ⟨x,y⟩
  change ⟪J.pair x y, sandwich U.toLinearIsometry.toContinuousLinearMap (E.pull Z)
    (J.pair z w)⟫_ℂ =
    ⟪J.pair x y, (J.left.pull (P.pull T) * J.right.pull Y) (J.pair z w)⟫_ℂ
  rw [sandwichEntry]
  change ⟪U (J.pair x y), E.pull Z (U (J.pair z w))⟫_ℂ = _
  rw [hU, hU, mul_apply_eq_comp, J.second, J.first, J.inner]
  let k := Classical.choice (hasKraus P.toOperation)
  change ⟪tensorVector b x y, dilatedPull (H := joint H ι) (k.column ι) Z
      (tensorVector b z w)⟫_ℂ = ⟪x, P.pull T z⟫_ℂ * ⟪y, Y w⟫_ℂ
  apply (dilatedPair (H := joint H ι) (k.column ι) Z _ _).unique
  apply ((k.pair T x z).mul_right ⟪y, Y w⟫_ℂ).congr_fun
  intro r
  change ⟪amplify ι (k.V r) (tensorVector b x y),
    Z (amplify ι (k.V r) (tensorVector b z w))⟫_ℂ = _
  rw [amplify_tensor, amplify_tensor, hZ, tensorInner]

private theorem product_exists (J : Split H K A) (D : Split H' K' B)
    (P : Channel H H') (Q : Channel K K') :
    ∃ C : Channel A B, ∀ X Y,
      C.pull (D.left.pull X * D.right.pull Y) = J.left.pull (P.pull X) * J.right.pull (Q.pull Y) := by
  obtain ⟨M, ⟨middle⟩⟩ := hasSplit H' K
  obtain ⟨C₁, h₁⟩ := extend_first_exists J middle P
  obtain ⟨C₂, h₂⟩ := extend_first_exists (swapLegs middle) (swapLegs D) Q
  refine ⟨postChannel C₁ C₂, fun X Y => ?_⟩
  have he : C₂.pull (D.right.pull Y * D.left.pull X) =
      middle.right.pull (Q.pull Y) * middle.left.pull X := h₂ Y X
  rw [postChannel_pull, (split_commute D X Y).eq, he,
    (split_commute middle X (Q.pull Y)).eq.symm, h₁]

/-- The product of two normal channels on the supplied split carriers. -/
def product (J : Split H K A) (D : Split H' K' B) (P : Channel H H') (Q : Channel K K') :
    Channel A B :=
  (product_exists J D P Q).choose

theorem product_pull (J : Split H K A) (D : Split H' K' B) (P : Channel H H') (Q : Channel K K')
    (X : Op H') (Y : Op K') :
    (product J D P Q).pull (D.left.pull X * D.right.pull Y) =
      J.left.pull (P.pull X) * J.right.pull (Q.pull Y) :=
  (product_exists J D P Q).choose_spec X Y

section Train

open QG.Canonical.TrainTransfer

variable {c : Constants} {x : Realized c} {tape : Tape} {packet : Fin tape.n → Amp}
  (reset : Reset x packet) (body : Channel x.H K) (bank : Split tape.H K B)
  (readTape : Channel reset.memory tape.H)

/-- The joint read on the reset carrier with the tape followed by the body in the bank. -/
def readJoint : Channel reset.carrier B :=
  product (swapLegs reset.split) bank readTape body

/-- The exact product-operator identity of `WholeTrain.localRead`. -/
theorem localRead (P : Op tape.H) (Q : Op K) :
    (readJoint reset body bank readTape).pull (bank.left.pull P * bank.right.pull Q) =
      reset.split.right.pull (readTape.pull P) * reset.split.left.pull (body.pull Q) :=
  product_pull (swapLegs reset.split) bank readTape body P Q

/-- The train number channel and the supplied body channel on the same reset carrier. -/
def numberReadJoint : Channel reset.carrier B :=
  readJoint reset body bank
    (TrainNumber.readTape tape reset.basis reset.unit reset.total)

theorem number_localRead (P : Op tape.H) (Q : Op K) :
    (numberReadJoint reset body bank).pull (bank.left.pull P * bank.right.pull Q) =
      reset.split.right.pull ((TrainNumber.readTape tape reset.basis reset.unit reset.total).pull P) *
        reset.split.left.pull (body.pull Q) :=
  localRead reset body bank _ P Q

/-- Recover the tape marginal on the actual columns from the two physical compatibility identities. -/
theorem frame_pull (actual : Iso x.H reset.carrier) (joint : Channel x.H B)
    (frameTape : Channel x.H tape.H)
    (actualRead : ∀ Z, isometry actual ((readJoint reset body bank readTape).pull Z) = joint.pull Z)
    (frameRead : ∀ P, joint.pull (bank.left.pull P) = frameTape.pull P)
    (P : Op tape.H) :
    frameTape.pull P = isometry actual (reset.split.right.pull (readTape.pull P)) := by
  have h := localRead reset body bank readTape P 1
  rw [bank.right.total, body.total, reset.split.left.total, mul_one, mul_one] at h
  rw [← frameRead P, ← actualRead (bank.left.pull P), h]

end Train

end QG.Scalar.Binding.TrainJointRead
