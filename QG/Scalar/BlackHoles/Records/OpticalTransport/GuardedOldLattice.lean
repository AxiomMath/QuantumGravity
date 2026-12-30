import QG.Scalar.BlackHoles.Records.Release.OldLatticeTransfer
import QG.Scalar.BlackHoles.Records.Histories.GuideRead
import QG.Scalar.BlackHoles.Records.Memory.ChannelEntries
import QG.Scalar.BlackHoles.Records.Memory.MarginalDigitLayout

/-! The installed detector on old-memory columns and the literal mounted lattice cut. -/

noncomputable section
open scoped Classical InnerProductSpace
open Set

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

/-- Old observables have the same compression on the installed memory and
on its tape code, independently of the fresh guide path. -/
theorem memory_old_pull (V : Run Q r) {q : ℝ} (hq : loadTime R + 2 ≤ q)
    (π : Path Q.timing) {T : Op Q.tape.H} (hT : T ∈ Q.tape.algebra Q.radiation.old) :
    isometry (V.oldReceipt.memory q) ((V.line.detector q).pull T) =
      isometry (guideEmbed Q.radiation π) T := by
  apply op_ext_ket (ι := OldString Q.radiation)
  intro a b
  change
    ⟪ket a, sandwich (V.oldReceipt.memory q).toContinuousLinearMap
      ((V.line.detector q).pull T) (ket b)⟫_ℂ =
    ⟪ket a, sandwich (guideEmbed Q.radiation π).toContinuousLinearMap T (ket b)⟫_ℂ
  rw [sandwichEntry, sandwichEntry]
  change
    ⟪V.oldReceipt.memory q (ket a), (V.line.detector q).pull T
      (V.oldReceipt.memory q (ket b))⟫_ℂ =
    ⟪guideEmbed Q.radiation π (ket a), T (guideEmbed Q.radiation π (ket b))⟫_ℂ
  rw [guideEmbed_ket, guideEmbed_ket, V.oldReceipt.routed q hq T hT]
  have hf : identical Q.tape Q.radiation.oldᶜ
      (guideString Q.radiation π a) (guideString Q.radiation π b) := by
    intro j hj
    simp only [guideString, dite_eq_right (Finset.mem_compl.mp hj)]
  rw [ite_eq_left hf, oldPart_guideString, oldPart_guideString]

/-- On a mounted old subcut the installed detector has the canonical digit
entries, including the off-diagonal entries, on the old-memory code. -/
theorem memory_old_subcut_entry (V : Run Q r) {q : ℝ} (hq : loadTime R + 2 ≤ q)
    (π : Path Q.timing) {S : Q.tape.Part} (hS : S ⊆ Q.radiation.old)
    (T : Op (Register (CutString S))) (a b : OldString Q.radiation) :
    ⟪V.oldReceipt.memory q (ket a), (V.line.detector q).pull
      (V.read.d.read S (isometry (V.occupiedRead.coords.layout S).symm.toLinearIsometry T))
      (V.oldReceipt.memory q (ket b))⟫_ℂ =
      if identical Q.tape Sᶜ (guideString Q.radiation π a) (guideString Q.radiation π b) then
        ⟪ket (fun j : ↥S => a ⟨j.val, hS j.property⟩),
          T (ket (fun j : ↥S => b ⟨j.val, hS j.property⟩))⟫_ℂ else 0 := by
  let X := V.read.d.read S (isometry (V.occupiedRead.coords.layout S).symm.toLinearIsometry T)
  have hXold : X ∈ Q.tape.algebra Q.radiation.old := by
    have hcoord : X = (canonicalMarginals Q.tape).read S T := by
      apply op_ext_ket
      intro u v
      rw [V.occupiedRead.coords.action, read_entry]
      rfl
    rw [hcoord, ← (canonicalMarginals Q.tape).left Q.radiation.old]
    exact ⟨(restriction hS).pull T, (read_restriction hS T).symm⟩
  refine (sandwichEntry (V.oldReceipt.memory q).toContinuousLinearMap
    ((V.line.detector q).pull X) (ket a) (ket b)).symm.trans ?_
  change ⟪ket a, isometry (V.oldReceipt.memory q) ((V.line.detector q).pull X) (ket b)⟫_ℂ = _
  rw [memory_old_pull V hq π hXold]
  refine (sandwichEntry (guideEmbed Q.radiation π).toContinuousLinearMap X (ket a) (ket b)).trans ?_
  change ⟪guideEmbed Q.radiation π (ket a), X (guideEmbed Q.radiation π (ket b))⟫_ℂ = _
  rw [guideEmbed_ket, guideEmbed_ket]
  dsimp only [X]
  rw [V.occupiedRead.coords.action]
  have hcut (z : OldString Q.radiation) :
      Canonical.BodyLaunch.cut S (guideString Q.radiation π z) =
        fun j : ↥S => z ⟨j.val, hS j.property⟩ := by
    funext j
    simp only [Canonical.BodyLaunch.cut, guideString, dite_eq_left (hS j.property)]
  rw [hcut a, hcut b]

/-- On old-memory product columns the engine pull leaves the other guides,
rotor, field and clock in their respective spectator inner products. -/
theorem memory_old_subcut_product_entry (V : Run Q r) {q : ℝ} (hq : loadTime R + 2 ≤ q)
    (π : Path Q.timing) {S : Q.tape.Part} (hS : S ⊆ Q.radiation.old)
    (T : Op (Register (CutString S))) (a b : OldString Q.radiation)
    (o o' : V.line.other.E) (k k' : Q.base.frame.body.E) (u u' : x.H.E)
    (d₀ d₁ : V.engine.dial.H.E) :
    let v := fun a o k u d => V.engine.parts.pair
      (Q.base.kit.split.pair u (Q.base.extras.pair (V.line.system.pair (V.oldReceipt.memory q (ket a)) o) k)) d
    let X := V.read.d.read S (isometry (V.occupiedRead.coords.layout S).symm.toLinearIsometry T)
    ⟪v a o k u d₀, V.line.deliver q X (v b o' k' u' d₁)⟫_ℂ =
      ⟪u,u'⟫_ℂ * (((
        if identical Q.tape Sᶜ (guideString Q.radiation π a) (guideString Q.radiation π b) then
          ⟪ket (fun j : ↥S => a ⟨j.val, hS j.property⟩),
            T (ket (fun j : ↥S => b ⟨j.val, hS j.property⟩))⟫_ℂ else 0) *
        ⟪o,o'⟫_ℂ) * ⟪k,k'⟫_ℂ) * ⟪d₀,d₁⟫_ℂ := by
  intro v X
  simp only [v, Lines.deliver, Engine.stock, Function.comp_apply,
    V.engine.parts.first, Q.base.kit.split.second, Q.base.extras.first, V.line.system.first,
    V.engine.parts.inner, Q.base.kit.split.inner, Q.base.extras.inner, V.line.system.inner]
  rw [memory_old_subcut_entry V hq π hS T a b]

/-- The occupied read fixes the same cut projector on the guarded reached
and final admitted columns. -/
theorem old_subcut_occupied (V : Run Q r) {q : ℝ} (hq : loadTime R + 2 ≤ q)
    (S : Q.tape.Part) (hS : S ⊆ Q.radiation.old) :
    let W := occupiedIso V.occupiedRead.coords (V.occupiedLabels S)
    V.line.reached Q.incoming q (V.read.d.read S (projector W)) = 1 ∧
      V.read.record.pull (V.read.d.read S (projector W)) = 1 := by
  intro W
  have hW : V.read.d.read S (projector W) = V.occupiedEffect S :=
    (occupiedEffect_eq V.occupiedRead.coords (V.occupiedLabels S)).symm
  rw [hW]
  refine ⟨?_, V.recordOccupied S⟩
  apply ContinuousLinearMap.ext
  intro u
  let I := (V.engine.atTime q).comp Q.incoming
  change I.toContinuousLinearMap.adjoint (V.line.deliver q (V.occupiedEffect S) (I u)) = u
  rw [show V.line.deliver q (V.occupiedEffect S) (I u) = I u from
    V.occupiedAt q hq S (fun j hj => Finset.mem_union_right _ (hS hj))
      (Q.incoming u) (.inl ⟨u, rfl⟩), adjointIso]

/-- Literal mounting of train sites into the installed tape. -/
def oldLatticePlace (Q : Plan M A i h d ε C δ) : Fin Q.oldTrain.tape.n ↪ Fin Q.tape.n :=
  Q.oldList.fromLattice.trans ⟨Subtype.val, Subtype.val_injective⟩

theorem oldLatticePlace_old (j : Fin Q.oldTrain.tape.n) :
    oldLatticePlace Q j ∈ Q.radiation.old :=
  (Q.oldList.fromLattice j).property

/-- Matching capacities identifies the complete digit alphabets, including
the maximal train digit used by its overflow convention. -/
def oldLatticeDigits (Q : Plan M A i h d ε C δ) (P : Q.oldTrain.tape.Part)
    (hd : ∀ j : ↥P, Q.oldTrain.tape.digits j.val = Q.tape.digits (oldLatticePlace Q j.val)) :
    CutString P ≃ CutString (P.map (oldLatticePlace Q)) :=
  (P.equivMap (oldLatticePlace Q)).piCongr fun j => finCongr (hd j)

theorem oldLatticeDigits_val (P : Q.oldTrain.tape.Part)
    (hd : ∀ j : ↥P, Q.oldTrain.tape.digits j.val = Q.tape.digits (oldLatticePlace Q j.val))
    (a : CutString P) (j : ↥P) :
    (oldLatticeDigits Q P hd a (P.equivMap (oldLatticePlace Q) j)).val = (a j).val := by
  rw [oldLatticeDigits, Equiv.piCongr_apply_apply]
  rfl

/-- Matching capacities also preserves the maximal digit test at each
site. Its physical interpretation requires the detector comparison. -/
theorem oldLatticeDigits_maximal_iff (P : Q.oldTrain.tape.Part)
    (hd : ∀ j : ↥P, Q.oldTrain.tape.digits j.val = Q.tape.digits (oldLatticePlace Q j.val))
    (a : CutString P) (j : ↥P) :
    (oldLatticeDigits Q P hd a (P.equivMap (oldLatticePlace Q) j)).val + 1 =
        Q.tape.digits (oldLatticePlace Q j.val) ↔
      (a j).val + 1 = Q.oldTrain.tape.digits j.val := by
  rw [oldLatticeDigits_val]
  exact ⟨fun hm => hm.trans (hd j).symm, fun hm => hm.trans (hd j)⟩

/-- Match cut Hilbert spaces through their respective digit layouts and
the literal mounted digit bijection. -/
def oldLatticeUnitary (V : Run Q r) (P : Q.oldTrain.tape.Part)
    (hd : ∀ j : ↥P, Q.oldTrain.tape.digits j.val = Q.tape.digits (oldLatticePlace Q j.val)) :
    Unitary (Q.oldTrain.cuts.H P) (V.read.d.H (P.map (oldLatticePlace Q))) :=
  ((marginalCutRead Q.oldTrain.tape Q.oldTrain.cuts).layout P).symm.trans
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (oldLatticeDigits Q P hd)).trans
      (V.occupiedRead.coords.layout (P.map (oldLatticePlace Q))))

/-- The mounted cut unitary sends the train's digit kets to the installed
digit kets with those same values. -/
theorem oldLatticeUnitary_ket (V : Run Q r) (P : Q.oldTrain.tape.Part)
    (hd : ∀ j : ↥P, Q.oldTrain.tape.digits j.val = Q.tape.digits (oldLatticePlace Q j.val))
    (a : CutString P) :
    oldLatticeUnitary V P hd ((marginalCutRead Q.oldTrain.tape Q.oldTrain.cuts).layout P (ket a)) =
      V.occupiedRead.coords.layout (P.map (oldLatticePlace Q)) (ket (oldLatticeDigits Q P hd a)) := by
  change V.occupiedRead.coords.layout (P.map (oldLatticePlace Q))
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (oldLatticeDigits Q P hd))
      (((marginalCutRead Q.oldTrain.tape Q.oldTrain.cuts).layout P).symm ((marginalCutRead Q.oldTrain.tape Q.oldTrain.cuts).layout P (ket a)))) = _
  rw [LinearIsometryEquiv.symm_apply_apply, ket, EuclideanSpace.basisFun_apply,
    EuclideanSpace.piLpCongrLeft_single]
  rw [ket, EuclideanSpace.basisFun_apply]

private def reachedSubcut (V : Run Q r) (q : ℝ) (S : Q.tape.Part) :
    Channel Letters (V.read.d.H S) :=
  process
    (postChannel V.engine.parts.left
      (postChannel Q.base.kit.split.right (postChannel Q.base.extras.left
        (postChannel V.line.system.left (postChannel (V.line.detector q) (V.read.d.split S).left)))))
    ((V.engine.atTime q).comp Q.incoming)

private theorem reachedSubcut_pull (V : Run Q r) (q : ℝ) (S : Q.tape.Part)
    (T : Op (V.read.d.H S)) :
    (reachedSubcut V q S).pull T = V.line.reached Q.incoming q (V.read.d.read S T) := by
  rfl

private def transportedOldTrain (V : Run Q r) (U : Iso Letters x.H)
    (P : Q.oldTrain.tape.Part) {S : Q.tape.Part} (I : Iso (Q.oldTrain.cuts.H P) (V.read.d.H S)) :
    Channel Letters (V.read.d.H S) :=
  process (postChannel Q.oldTrain.external
    (postChannel (Q.oldTrain.cuts.split P).left (inclusionChannel I))) U

private theorem transportedOldTrain_pull (V : Run Q r) (U : Iso Letters x.H)
    (P : Q.oldTrain.tape.Part) {S : Q.tape.Part} (I : Iso (Q.oldTrain.cuts.H P) (V.read.d.H S))
    (T : Op (V.read.d.H S)) :
    (transportedOldTrain V U P I).pull T =
      isometry U (Q.oldTrain.external.pull (Q.oldTrain.cuts.read P (isometry I T))) := by
  change isometry U ((postChannel Q.oldTrain.external
    (postChannel (Q.oldTrain.cuts.split P).left (inclusionChannel I))).pull T) = _
  rw [postChannel_pull, postChannel_pull, inclusion_pull]
  rfl

/-- Agreement on the actual evolved input and the external train on all
logical basis pairs and digit matrix units, including maximal digits. -/
def OldLatticeMatrixAgreement (V : Run Q r) (U : Iso Letters x.H) (q : ℝ)
    (P : Q.oldTrain.tape.Part)
    (hd : ∀ j : ↥P, Q.oldTrain.tape.digits j.val = Q.tape.digits (oldLatticePlace Q j.val)) :
    Prop :=
  let S := P.map (oldLatticePlace Q)
  let I := (oldLatticeUnitary V P hd).toLinearIsometry
  ∀ (a b : CutString S) (v w : Fin 3),
    let T := isometry (V.occupiedRead.coords.layout S).symm.toLinearIsometry (mu a b)
    ⟪V.state (ket v) q, V.line.deliver q (V.read.d.read S T) (V.state (ket w) q)⟫_ℂ =
    ⟪U (ket v), Q.oldTrain.external.pull (Q.oldTrain.cuts.read P (isometry I T))
      (U (ket w))⟫_ℂ

/-- The finite tests extend to the entire bounded pull. -/
theorem oldLattice_reached_eq_of_matrix_entries (V : Run Q r) (U : Iso Letters x.H)
    (q : ℝ) (P : Q.oldTrain.tape.Part)
    (hd : ∀ j : ↥P, Q.oldTrain.tape.digits j.val = Q.tape.digits (oldLatticePlace Q j.val))
    (hentry : OldLatticeMatrixAgreement V U q P hd) :
    let S := P.map (oldLatticePlace Q)
    let I := (oldLatticeUnitary V P hd).toLinearIsometry
    V.line.reached Q.incoming q ∘ V.read.d.read S =
      isometry U ∘ Q.oldTrain.external.pull ∘ Q.oldTrain.cuts.read P ∘ isometry I := by
  intro S I
  let K := V.occupiedRead.coords.layout S
  let D := inclusionChannel K.symm.toLinearIsometry
  let X := postChannel (reachedSubcut V q S) D
  let Y := postChannel (transportedOldTrain V U P I) D
  have hXY : X.pull = Y.pull := by
    apply linear_pull_eq_of_digit_matrixUnits
    intro a b
    apply op_ext_ket
    intro v w
    simp only [X, Y, postChannel_pull, D, inclusion_pull,
      reachedSubcut_pull, transportedOldTrain_pull]
    change
      ⟪ket v, sandwich ((V.engine.atTime q).comp Q.incoming).toContinuousLinearMap
        (V.line.deliver q (V.read.d.read S (isometry K.symm.toLinearIsometry (mu a b))))
        (ket w)⟫_ℂ =
      ⟪ket v, sandwich U.toContinuousLinearMap
        (Q.oldTrain.external.pull (Q.oldTrain.cuts.read P (isometry I
          (isometry K.symm.toLinearIsometry (mu a b))))) (ket w)⟫_ℂ
    rw [sandwichEntry, sandwichEntry]
    exact hentry a b v w
  funext T
  have he := DFunLike.congr_fun hXY (isometry K.toLinearIsometry T)
  simp only [X, Y, postChannel_pull, D, inclusion_pull] at he
  rw [unitary_cancel K, reachedSubcut_pull, transportedOldTrain_pull] at he
  exact he

private theorem reachedSubcut_error_self (V : Run Q r) (q : ℝ) (S : Q.tape.Part)
    {Φ : Pull Letters (V.read.d.H S)}
    (hΦ : V.line.reached Q.incoming q ∘ V.read.d.read S = Φ) :
    ErrorLE (V.line.reached Q.incoming q ∘ V.read.d.read S) Φ 0 := by
  let D := reachedSubcut V q S
  refine ⟨D, D, fun T => ⟨(reachedSubcut_pull V q S T).symm,
    (congrFun hΦ T).symm.trans (reachedSubcut_pull V q S T).symm⟩, ?_⟩
  apply Real.sSup_le _ le_rfl
  rintro _ ⟨κ, hκ, ρ, _, _, _, α, β, hα, hβ, rfl⟩
  let : Countable κ := hκ
  have he := sameReadings.mp (fun i j T => (hα i j T).trans (hβ i j T).symm)
  apply csSup_le (Set.nonempty_of_mem (zeroReading α β))
  rintro _ ⟨T, _, _, rfl⟩
  rw [he T, sub_self, norm_zero]

/-- Uniform operator tests of the nine logical entries bound the complete
error independently of the number of digits in the cut. -/
theorem oldLattice_error_of_logical_entries (V : Run Q r) (U : Iso Letters x.H)
    (q : ℝ) (P : Q.oldTrain.tape.Part) {S : Q.tape.Part}
    (I : Iso (Q.oldTrain.cuts.H P) (V.read.d.H S)) {e : ℝ}
    (hentry : ∀ (v w : Fin 3) (T : Op (V.read.d.H S)), ‖T‖ ≤ 1 →
      ‖⟪V.state (ket v) q, V.line.deliver q (V.read.d.read S T) (V.state (ket w) q)⟫_ℂ -
        ⟪U (ket v), Q.oldTrain.external.pull (Q.oldTrain.cuts.read P (isometry I T))
          (U (ket w))⟫_ℂ‖ ≤ e) :
    ErrorLE (V.line.reached Q.incoming q ∘ V.read.d.read S)
      (isometry U ∘ Q.oldTrain.external.pull ∘ Q.oldTrain.cuts.read P ∘ isometry I) (9 * e) := by
  refine ⟨reachedSubcut V q S, transportedOldTrain V U P I,
    fun T => ⟨(reachedSubcut_pull V q S T).symm, (transportedOldTrain_pull V U P I T).symm⟩, ?_⟩
  have he := completeError_le_entries (ι := Fin 3) (reachedSubcut V q S)
    (transportedOldTrain V U P I) (e := e) (by
      intro v w T hT
      rw [sub_apply, inner_sub_right, reachedSubcut_pull, transportedOldTrain_pull]
      change ‖⟪ket v, sandwich ((V.engine.atTime q).comp Q.incoming).toContinuousLinearMap
        (V.line.deliver q (V.read.d.read S T)) (ket w)⟫_ℂ -
        ⟪ket v, sandwich U.toContinuousLinearMap
          (Q.oldTrain.external.pull (Q.oldTrain.cuts.read P (isometry I T))) (ket w)⟫_ℂ‖ ≤ e
      rw [sandwichEntry, sandwichEntry]
      exact hentry v w T hT)
  simpa only [Fintype.card_fin, show ((3 : ℕ) : ℝ) ^ 2 = 9 by norm_num] using he

/-- A physical comparison to the train's reset read transfers to its
external read with the latter's complete transfer budget. -/
theorem oldLattice_error_of_reset (V : Run Q r) (U : Iso Letters x.H)
    (q : ℝ) (P : Q.oldTrain.tape.Part) {S : Q.tape.Part}
    (I : Iso (Q.oldTrain.cuts.H P) (V.read.d.H S))
    (reset : Channel x.H Q.oldTrain.tape.H) {e η : ℝ}
    (hreset : ErrorLE (V.line.reached Q.incoming q ∘ V.read.d.read S)
      (isometry U ∘ reset.pull ∘ Q.oldTrain.cuts.read P ∘ isometry I) e)
    (htransfer : ErrorLE (isometry U ∘ Q.oldTrain.external.pull) (isometry U ∘ reset.pull) η) :
    ErrorLE (V.line.reached Q.incoming q ∘ V.read.d.read S)
      (isometry U ∘ Q.oldTrain.external.pull ∘ Q.oldTrain.cuts.read P ∘ isometry I) (e + η) := by
  let post := postChannel (Q.oldTrain.cuts.split P).left (inclusionChannel I)
  have hpost : post.pull = Q.oldTrain.cuts.read P ∘ isometry I := by
    funext T
    simp only [post, postChannel_pull, inclusion_pull, Function.comp_apply]
    rfl
  have hnear := ErrorLE_post post (ErrorLE_symm htransfer)
  rw [hpost] at hnear
  exact ErrorLE_triangle hreset hnear

/-- If both physical columns are furnished on one detector dilation, the
uniform Hilbert-norm difference bounds the full guarded cut error. The
comparison read can be the framed reset or the train external read. -/
theorem oldLattice_error_of_columns (V : Run Q r) (U : Iso Letters x.H)
    (q : ℝ) (P : Q.oldTrain.tape.Part) {S : Q.tape.Part}
    (I : Iso (Q.oldTrain.cuts.H P) (V.read.d.H S))
    (comparison : Channel x.H Q.oldTrain.tape.H) {G H : Hilbert}
    (D : Split (V.read.d.H S) G H) (X Y : Iso Letters H)
    (hX : ∀ T, isometry X (D.left.pull T) = V.line.reached Q.incoming q (V.read.d.read S T))
    (hY : ∀ T, isometry Y (D.left.pull T) =
      isometry U (comparison.pull (Q.oldTrain.cuts.read P (isometry I T))))
    {e : ℝ} (he : 0 ≤ e)
    (hd : ∀ v : Letters.E, ‖v‖ = 1 → ‖X v - Y v‖ ≤ e) :
    ErrorLE (V.line.reached Q.incoming q ∘ V.read.d.read S)
      (isometry U ∘ comparison.pull ∘ Q.oldTrain.cuts.read P ∘ isometry I) (2 * e) := by
  refine ⟨process D.left X, process D.left Y, fun T => ⟨(hX T).symm, (hY T).symm⟩, ?_⟩
  exact (processedDistance D.left X Y Set.univ).trans (mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.opNorm_le_of_unit_norm he hd) zero_le_two)

/-- Exact comparison with the transported train supplies zero complete
error and a common finite projector on the two outputs of interest. -/
theorem oldLattice_exact_transport (V : Run Q r) (U : Iso Letters x.H)
    {q : ℝ} (hq : loadTime R + 2 ≤ q) (P : Q.oldTrain.tape.Part) {S : Q.tape.Part}
    (hS : S ⊆ Q.radiation.old) (I : Iso (Q.oldTrain.cuts.H P) (V.read.d.H S))
    (hmatch : V.line.reached Q.incoming q ∘ V.read.d.read S =
      isometry U ∘ Q.oldTrain.external.pull ∘ Q.oldTrain.cuts.read P ∘ isometry I) :
    let W := occupiedIso V.occupiedRead.coords (V.occupiedLabels S)
    let old := isometry U ∘ Q.oldTrain.external.pull ∘ Q.oldTrain.cuts.read P ∘ isometry I
    ErrorLE (V.line.reached Q.incoming q ∘ V.read.d.read S) old 0 ∧
      V.read.record.pull (V.read.d.read S (projector W)) = 1 ∧ old (projector W) = 1 := by
  intro W old
  obtain ⟨hr, hf⟩ := old_subcut_occupied V hq S hS
  refine ⟨reachedSubcut_error_self V q S hmatch, hf, ?_⟩
  exact (congrFun hmatch (projector W)).symm.trans hr

/-- The occupied train entropy bound follows from the exact comparison
at the physical guard date and the continuity budget on the cut labels. -/
theorem centralOldLattice_entropy_upper_of_exact_transport (V : Run Q r) (hc : V.charge ε)
    (ρ : State Letters) (ν : State Q.tape.H) (hν : Reduced V.read.record.pull ρ ν)
    {U : Iso Letters x.H} {η γ latticeError y : ℝ} (hy : y ∈ Ico 0 120)
    (he : R ^ (-17/8 + ε) ≤ 1) (hpage : 120 < QG.Canonical.BH.Page.pageDate B.pair F i)
    (hocc : Q.oldTrain.occupied U 1 η γ)
    (htransport :
      let P := Q.oldTrain.tape.through 120 \ Q.oldTrain.tape.through y
      let S := P.map (oldLatticePlace Q)
      let q := loadTime R + 2 + 2 * width R
      ∃ I : Iso (Q.oldTrain.cuts.H P) (V.read.d.H S),
        V.line.reached Q.incoming q ∘ V.read.d.read S =
          isometry U ∘ Q.oldTrain.external.pull ∘ Q.oldTrain.cuts.read P ∘ isometry I)
    (hbudget :
      let S := (Q.oldTrain.tape.through 120 \ Q.oldTrain.tape.through y).map (oldLatticePlace Q)
      let e := R ^ (-17/8 + ε)
      e * (2 + Real.log (V.occupiedLabels S).card - Real.log e) / R ^ 2 ≤ latticeError - η) :
    ∃ L, V.read.d.size ν
        ((Q.oldTrain.tape.through 120 \ Q.oldTrain.tape.through y).map (oldLatticePlace Q)) L ∧
      L / R ^ 2 ≤ QG.Canonical.BH.Page.curve B.pair F i 120 -
        QG.Canonical.BH.Page.curve B.pair F i y + latticeError := by
  apply centralOldLattice_entropy_upper_of_reached_train V hc ρ ν hν (e := 0) hy
    (by simpa only [zero_add] using he) hpage hocc
  let P := Q.oldTrain.tape.through 120 \ Q.oldTrain.tape.through y
  let S := P.map (oldLatticePlace Q)
  let q := loadTime R + 2 + 2 * width R
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  have hq : loadTime R + 2 ≤ q := by
    dsimp only [q]
    exact le_add_of_nonneg_right (mul_nonneg zero_le_two (Real.rpow_nonneg hR.le _))
  have hS : S ⊆ Q.radiation.old := by
    intro j hj
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hj
    exact oldLatticePlace_old k
  obtain ⟨I, hmatch⟩ := htransport
  let W := occupiedIso V.occupiedRead.coords (V.occupiedLabels S)
  obtain ⟨hnear, hactual, htrain⟩ := oldLattice_exact_transport V U hq P hS I hmatch
  refine ⟨I, Register ↥(V.occupiedLabels S), W, inferInstance, hnear, hactual, htrain, ?_⟩
  change (0 + R ^ (-17/8 + ε)) * (2 +
    Real.log (Module.finrank ℂ (EuclideanSpace ℂ ↥(V.occupiedLabels S))) -
    Real.log (0 + R ^ (-17/8 + ε))) / R ^ 2 ≤ latticeError - η
  simpa only [zero_add, finrank_euclideanSpace, Fintype.card_coe] using hbudget

/-- Finite matrix tests on the literal suffix supply the exact physical
comparison used by the entropy bound. -/
theorem centralOldLattice_entropy_upper_of_matrix_entries (V : Run Q r) (hc : V.charge ε)
    (ρ : State Letters) (ν : State Q.tape.H) (hν : Reduced V.read.record.pull ρ ν)
    {U : Iso Letters x.H} {η γ latticeError y : ℝ} (hy : y ∈ Ico 0 120)
    (he : R ^ (-17/8 + ε) ≤ 1) (hpage : 120 < QG.Canonical.BH.Page.pageDate B.pair F i)
    (hocc : Q.oldTrain.occupied U 1 η γ)
    (hd : ∀ j : ↥(Q.oldTrain.tape.through 120 \ Q.oldTrain.tape.through y),
      Q.oldTrain.tape.digits j.val = Q.tape.digits (oldLatticePlace Q j.val))
    (hentry : OldLatticeMatrixAgreement V U (loadTime R + 2 + 2 * width R)
      (Q.oldTrain.tape.through 120 \ Q.oldTrain.tape.through y) hd)
    (hbudget :
      let S := (Q.oldTrain.tape.through 120 \ Q.oldTrain.tape.through y).map (oldLatticePlace Q)
      let e := R ^ (-17/8 + ε)
      e * (2 + Real.log (V.occupiedLabels S).card - Real.log e) / R ^ 2 ≤ latticeError - η) :
    ∃ L, V.read.d.size ν
        ((Q.oldTrain.tape.through 120 \ Q.oldTrain.tape.through y).map (oldLatticePlace Q)) L ∧
      L / R ^ 2 ≤ QG.Canonical.BH.Page.curve B.pair F i 120 -
        QG.Canonical.BH.Page.curve B.pair F i y + latticeError := by
  apply centralOldLattice_entropy_upper_of_exact_transport V hc ρ ν hν hy he hpage hocc
    ?_ hbudget
  exact ⟨(oldLatticeUnitary V (Q.oldTrain.tape.through 120 \ Q.oldTrain.tape.through y)
    hd).toLinearIsometry, oldLattice_reached_eq_of_matrix_entries V U _ _ hd hentry⟩

end QG.Scalar.Records
