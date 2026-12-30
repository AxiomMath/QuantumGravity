import QG.Scalar.Laboratory.Controls.LabAngleOpening
import QG.Scalar.BlackHoles.Records.Memory.Processing
import QG.Witness.Frames
import QG.Witness.TensorRecords

/-! The native opening followed by an arbitrary terminal read and a
signed wait, with the same flag register retained. -/

noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Witness Recognition QG.Scalar.Records

open private splitCoordinates tensorEntry from QG.Witness.TensorRecords

private theorem labFlagChannel_exists {H K R P Q : Hilbert}
    (J : Split H R P) (S : Split K R Q) (D : Channel H K) :
    ∃ C : Channel P Q, ∀ B F,
      C.pull (S.left.pull B * S.right.pull F) = J.left.pull (D.pull B) * J.right.pull F := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ R.E
  let _ := Registration.countableBasisIndex b
  obtain ⟨U, hU⟩ := splitCoordinates b J
  obtain ⟨V, hV⟩ := splitCoordinates b S
  let D' := postChannel (extendChannel ι D) (inclusionChannel V.symm.toLinearIsometry)
  refine ⟨process D' U.toLinearIsometry, fun B F => ?_⟩
  let Z := sandwich V.symm.toLinearIsometry.toContinuousLinearMap (S.left.pull B * S.right.pull F)
  have hZ (u : K.E) (f : R.E) (v : K.E) (g : R.E) :
      ⟪tensorVector b u f, Z (tensorVector b v g)⟫_ℂ =
        ⟪u, B v⟫_ℂ * ⟪f, F g⟫_ℂ := by
    rw [← hV, ← hV, sandwichEntry]
    change ⟪V.symm (V _), (S.left.pull B * S.right.pull F) (V.symm (V _))⟫_ℂ = _
    rw [V.symm_apply_apply, V.symm_apply_apply, mul_apply_eq_comp, S.second, S.first, S.inner]
  apply onTotal (pairTotal J)
  rintro ⟨v, g⟩
  apply eqByTotal (pairTotal J)
  rintro ⟨u, f⟩
  change ⟪J.pair u f, sandwich U.toLinearIsometry.toContinuousLinearMap
    (D'.pull (S.left.pull B * S.right.pull F)) (J.pair v g)⟫_ℂ =
      ⟪J.pair u f, (J.left.pull (D.pull B) * J.right.pull F) (J.pair v g)⟫_ℂ
  rw [sandwichEntry, postChannel_pull]
  simp only [inclusionChannel, twoBranch, add_apply, sandwichZero, add_zero]
  change ⟪U (J.pair u f), (extendOp ι D.toOperation).pull Z (U (J.pair v g))⟫_ℂ = _
  rw [hU, hU, tensorEntry b _ B F Z hZ, mul_apply_eq_comp, J.second, J.first, J.inner]

/-- A signed wait and terminal read have a single normal output channel
that retains the original supply's entire flag register. -/
theorem labSupply_fullFlags {c : Constants} {x : Realized c} {K : Hilbert}
    {I η : Type} [Fintype I] [Fintype η]
    (U : Supply I x.H K) (J : Split x.H (Register η) K)
    (D : Channel x.H (Register Report)) (t : ℝ) :
    ∃ (E : Hilbert) (R : Split (Register Report) (Register η) E)
      (Φ : Channel (Register I) E),
      FullFlags U J R (waitMap x t ∘ D.pull) Φ.pull := by
  obtain ⟨E, ⟨R⟩⟩ := hasSplit (Register Report) (Register η)
  let D' := postChannel (rotation (x.wait t)) D
  have hD (B : Op (Register Report)) : D'.pull B = waitMap x t (D.pull B) :=
    rotationPull _ _
  obtain ⟨C, hC⟩ := labFlagChannel_exists J R D'
  let Φ := postChannel U.output C
  exact ⟨E, R, Φ, ⟨D', fun B => (hD B).symm⟩, ⟨Φ, fun _ => rfl⟩,
    fun B F => by rw [show Φ.pull _ = U.output.pull (C.pull _) by rfl, hC, hD]; rfl⟩

/-- The same channel law specializes to the actual original opening. -/
theorem labOpening_fullFlags {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
    {A : OscFrame w ι} (o : Opening A) (D : Channel x.H (Register Report)) (dt : ℝ) :
    ∃ (E : Hilbert) (R : Split (Register Report) (Register Flag) E)
      (Φ : Channel (Register ScalarModel.Lab.Letter) E),
      FullFlags o.supply o.split R (waitMap x (dt * c.length) ∘ D.pull) Φ.pull :=
  labSupply_fullFlags o.supply o.split D (dt * c.length)

end QG.Scalar.Laboratory
