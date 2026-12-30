import QG.Scalar.Laboratory.Controls.LabTerminalColumnComparison
import QG.Scalar.BlackHoles.Records.Memory.Units

/-! The signed physical wait acts on the field of the original joint
columns and leaves the entire retained flag leg in place. -/

noncomputable section

open ContinuousLinearMap
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Lab Witness Recognition QG.Scalar.Records
open private splitCoordinates from QG.Witness.TensorRecords
open private labFlagChannel_exists from QG.Scalar.Laboratory.Controls.LabOpeningFlagChannel
open private labSupplyIso labSupplyColumn labSupplyColumn_apply from QG.Scalar.Laboratory.Controls.LabOpeningSupply

variable {H R K : Hilbert}

/-- Lift a field unitary to the original supplied split. -/
theorem labFlagWait_exists (J : Split H R K) (U : Unitary H H) :
    ∃ V : Iso K K, ∀ u f, V (J.pair u f) = J.pair (U u) f := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ R.E
  let _ := Registration.countableBasisIndex b
  obtain ⟨E, hE⟩ := splitCoordinates b J
  let L : Iso (joint H ι) (joint H ι) :=
    ⟨(amplify ι U.toLinearIsometry.toContinuousLinearMap).toLinearMap, amplifyUnit U⟩
  refine ⟨E.symm.toLinearIsometry.comp (L.comp E.toLinearIsometry), fun u f => ?_⟩
  apply E.injective
  change E (E.symm (L (E (J.pair u f)))) = E (J.pair (U u) f)
  rw [E.apply_symm_apply, hE, hE]
  apply lp.ext
  funext i
  exact map_smul U.toLinearMap _ u

private theorem labFlagWait_sandwich (J : Split H R K) (U : Unitary H H)
    (V : Iso K K) (hV : ∀ u f, V (J.pair u f) = J.pair (U u) f)
    (B : Op H) (F : Op R) :
    sandwich V.toContinuousLinearMap (J.left.pull B * J.right.pull F) =
      J.left.pull (sandwich U.toLinearIsometry.toContinuousLinearMap B) * J.right.pull F := by
  apply onTotal (pairTotal J)
  rintro ⟨v, g⟩
  apply eqByTotal (pairTotal J)
  rintro ⟨u, f⟩
  change ⟪J.pair u f, (sandwich V.toContinuousLinearMap (J.left.pull B * J.right.pull F)) (J.pair v g)⟫_ℂ =
    ⟪J.pair u f, (J.left.pull _ * J.right.pull F) (J.pair v g)⟫_ℂ
  rw [sandwichEntry]
  change ⟪V (J.pair u f), (J.left.pull B * J.right.pull F) (V (J.pair v g))⟫_ℂ = _
  rw [hV, hV, mul_apply_eq_comp, J.second, J.first, J.inner,
    mul_apply_eq_comp, J.second, J.first, J.inner, sandwichEntry]
  rfl

private def labDatedSupply {α : Type} [Fintype α] (U : Supply α H K)
    (V : Iso K K) : Supply α H K :=
  labSupply_of_orthogonal (fun i => V.comp (U.enter i))
    (fun i j hij u v => (V.inner_map_map _ _).trans (U.distinct i j hij u v)) U.stock

private theorem labDatedSupply_pull {α : Type} [Fintype α] (U : Supply α H K)
    (V : Iso K K) (B : Op K) :
    (labDatedSupply U V).output.pull B = U.output.pull (sandwich V.toContinuousLinearMap B) := by
  apply op_ext_ket
  intro i j
  rw [(labDatedSupply U V).independent, U.independent]
  apply tsum_congr
  intro n
  simp only [comp_apply, adjoint_inner_right]
  exact (sandwichEntry V.toContinuousLinearMap B (U.enter i (U.stock.vec n))
    (U.enter j (U.stock.vec n))).symm

private theorem labWait_sandwich_eq {c : Constants} (x : Realized c) (t : ℝ) (B : Op x.H) :
    sandwich (x.wait t).toLinearIsometry.toContinuousLinearMap B = waitMap x t B := by
  let U := x.wait t
  change (unitaryOp U).adjoint.comp (B.comp (unitaryOp U)) = pullOp U B
  have hAdj : (unitaryOp U).adjoint = unitaryOp U.symm := U.adjoint_eq_symm
  rw [hAdj]
  rfl

/-- The actual dated local output has the original mixed-stock
purification, with the signed wait applied only to the field columns. -/
theorem labOpening_dated_localOutput {c : Constants} {x : Realized c}
    {w : Field x} {ι : Type} {A : OscFrame w ι} (o : Opening A) (dt : ℝ)
    (V : Iso o.joint o.joint)
    (hV : ∀ u f, V (o.split.pair u f) = o.split.pair (x.wait (dt * c.length) u) f) :
    let C := postChannel (firstChannel (LinearIsometryEquiv.refl ℂ (joint o.joint ℕ).E)) o.split.left
    ∃ Q : Iso (Register ScalarModel.Lab.Letter) (joint o.joint ℕ),
      (∀ B, (process C Q).pull B = o.localOutput dt B) ∧
      ∀ i n, Q (ket i) n = V (o.supply.enter i (o.supply.stock.vec n)) := by
  dsimp only
  let S := labDatedSupply o.supply V
  let Q := labSupplyIso S.enter S.distinct S.stock
  refine ⟨Q, fun B => ?_, fun i n => ?_⟩
  · change S.output.pull (o.split.left.pull B) =
      o.supply.output.pull (o.split.left.pull (waitMap x (dt * c.length) B))
    rw [labDatedSupply_pull]
    have hProduct := labFlagWait_sandwich o.split _ V hV B (1 : Op (Register Flag))
    rw [o.split.right.total, mul_one, mul_one, labWait_sandwich_eq] at hProduct
    rw [hProduct]
  · change labSupplyColumn S.enter (S.stock.vec n) (ket i) = _
    rw [labSupplyColumn_apply]
    rfl

/-- Compare the complete dated output of any original flagged supply
against a second supply on its same terminal split. This applies to
both main inputs and the original nested calibration record inputs. -/
theorem labSupply_fullFlags_of_dated_columns {α η : Type} [Fintype α] [Fintype η]
    {c : Constants} {x : Realized c} {K : Hilbert} (U U' : Supply α x.H K)
    (J : Split x.H (Register η) K) (D : Channel x.H (Register Report))
    (t δ : ℝ) (P : Set (State (Register α))) (V : Iso K K)
    (hV : ∀ u f, V (J.pair u f) = J.pair (x.wait t u) f)
    (hδ : 2 * Real.sqrt (∑ i : α, ∑' n,
      ‖V (U.enter i (U.stock.vec n)) - U'.enter i (U'.stock.vec n)‖ ^ 2) ≤ δ) :
    ∃ (E : Hilbert) (S : Split (Register Report) (Register η) E)
      (Φ Ψ : Channel (Register α) E),
      FullFlags U J S (waitMap x t ∘ D.pull) Φ.pull ∧
      FullFlags U' J S D.pull Ψ.pull ∧ ErrorLE Φ.pull Ψ.pull δ P := by
  obtain ⟨E, ⟨S⟩⟩ := hasSplit (Register Report) (Register η)
  obtain ⟨C, hC⟩ := labFlagChannel_exists J S D
  let UB := labDatedSupply U V
  let Φ := postChannel UB.output C
  let Ψ := postChannel U'.output C
  have hAfter (B F) : Φ.pull (S.left.pull B * S.right.pull F) =
      U.output.pull (J.left.pull (waitMap x t (D.pull B)) * J.right.pull F) := by
    rw [postChannel_pull, hC, labDatedSupply_pull, labFlagWait_sandwich J _ V hV,
      labWait_sandwich_eq]
  refine ⟨E, S, Φ, Ψ, ⟨?_, ⟨Φ, fun _ => rfl⟩, hAfter⟩, ⟨⟨D, fun _ => rfl⟩,
    ⟨Ψ, fun _ => rfl⟩, ?_⟩, ?_⟩
  · exact ⟨postChannel (rotation (x.wait t)) D, fun B => (rotationPull _ _).symm⟩
  · intro B F
    rw [postChannel_pull, hC]
  · exact ⟨Φ, Ψ, fun _ => ⟨rfl, rfl⟩,
      (labSupply_postError_of_columnSquares C UB U' P).trans hδ⟩

/-- Compare the actual signed and dated columns to a specified terminal
supply on the same field-flag split. The read is common to both sides.
The ideal side is identified by its full product-test law. -/
theorem labOpening_flags_of_dated_columns {c : Constants} {x : Realized c}
    {w : Field x} {ι : Type} {A : OscFrame w ι} (o : Opening A) (s : Program) (k : Use)
    (D : Channel x.H (Register Report)) (dt δ : ℝ)
    (U : Supply ScalarModel.Lab.Letter x.H o.joint)
    (hU : ∀ B F, U.output.pull (o.split.left.pull (D.pull B) * o.split.right.pull F) =
      if s.accept then ev (ket none) F • ideal s k B
      else ev (ket (0, 0)) (idealWord s k B) •
        ∑ i, ∑ j, ⟪ket (some i), F (ket (some j))⟫_ℂ • mu i j)
    (V : Iso o.joint o.joint)
    (hV : ∀ u f, V (o.split.pair u f) = o.split.pair (x.wait (dt * c.length) u) f)
    (hδ : 2 * Real.sqrt (∑ i : ScalarModel.Lab.Letter, ∑' n,
      ‖V (o.supply.enter i (o.supply.stock.vec n)) - U.enter i (U.stock.vec n)‖ ^ 2) ≤ δ) :
    o.flags s k D dt δ := by
  obtain ⟨E, S, Φ, Ψ, hActual, hIdeal, hError⟩ :=
    labSupply_fullFlags_of_dated_columns o.supply U o.split D (dt * c.length) δ allowed V hV hδ
  refine ⟨E, S, Φ.pull, Ψ.pull, hActual, ?_, hError⟩
  intro B F
  exact (hIdeal.2.2 B F).trans (hU B F)

end QG.Scalar.Laboratory
