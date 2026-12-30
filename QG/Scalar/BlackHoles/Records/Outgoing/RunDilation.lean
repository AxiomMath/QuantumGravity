import QG.Scalar.BlackHoles.Records.Memory.DetectorDilation

/-! Keep the field, rotor, unobserved stock and actual dial of the final engine. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Recognition Witness
open Canonical.BH.Driven

private theorem tape_full_algebra (P : Tape) (T : Op P.H) : T ∈ P.algebra Finset.univ := by
  have hblock (i j : P.String) : blockUnit P Finset.univ i j = mu i j := by
    apply op_ext_ket
    intro a b
    rw [blockEntry, ketEntry]
    simp [identical, funext_iff]
  intro S hS
  rw [expand_mu T]
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ => ?_
  exact (hS _ (Or.inl ⟨i, j, (hblock i j).symm⟩)).symm.smul_left _

section Extend

variable {H H' S M N : Hilbert}

/-- Extend a first-leg isometry by the identity on a specific spectator split. -/
private theorem extend_first_isometry (A : Split H S M) (B : Split H' S N) (U : Iso H H') :
    ∃ L : Iso M N,
      (∀ x y, L (A.pair x y) = B.pair (U x) y) ∧
      (∀ T, isometry L (B.left.pull T) = A.left.pull (isometry U T)) ∧
      (∀ T, isometry L (B.right.pull T) = A.right.pull T) := by
  let a (p : H.E × S.E) := A.pair p.1 p.2
  let b (p : H.E × S.E) := B.pair (U p.1) p.2
  have hgram : Matrix.gram ℂ b = Matrix.gram ℂ a := by
    ext p q
    rw [Matrix.gram_apply, Matrix.gram_apply]
    change ⟪B.pair (U p.1) p.2, B.pair (U q.1) q.2⟫_ℂ = ⟪A.pair p.1 p.2, A.pair q.1 q.2⟫_ℂ
    rw [B.inner, A.inner, U.inner_map_map]
  let L := (Finsupp.linearCombination ℂ b).extendOfIsometry (pairTotal A)
    (QG.Registration.combination_norm hgram)
  have hL (x : H.E) (y : S.E) : L (A.pair x y) = B.pair (U x) y := by
    have he := LinearMap.extendOfIsometry_eq (Finsupp.linearCombination ℂ b) (pairTotal A)
      (QG.Registration.combination_norm hgram) (Finsupp.single (x, y) 1)
    simpa only [Finsupp.linearCombination_single, one_smul] using he
  have hentry (T : Op N) (x y : M.E) : ⟪x, isometry L T y⟫_ℂ = ⟪L x, T (L y)⟫_ℂ :=
    sandwichEntry L.toContinuousLinearMap T x y
  refine ⟨L, hL, fun T => ?_, fun T => ?_⟩
  · apply onTotal (pairTotal A)
    rintro ⟨x, y⟩
    apply eqByTotal (pairTotal A)
    rintro ⟨z, w⟩
    change ⟪A.pair z w, isometry L (B.left.pull T) (A.pair x y)⟫_ℂ =
      ⟪A.pair z w, A.left.pull (isometry U T) (A.pair x y)⟫_ℂ
    rw [hentry, hL, hL, B.first, B.inner, A.first, A.inner]
    exact congrArg (fun s : ℂ => s * ⟪w, y⟫_ℂ) (sandwichEntry U.toContinuousLinearMap T z x).symm
  · apply onTotal (pairTotal A)
    rintro ⟨x, y⟩
    apply eqByTotal (pairTotal A)
    rintro ⟨z, w⟩
    change ⟪A.pair z w, isometry L (B.right.pull T) (A.pair x y)⟫_ℂ =
      ⟪A.pair z w, A.right.pull T (A.pair x y)⟫_ℂ
    rw [hentry, hL, hL, B.second, B.inner, A.second, A.inner, U.inner_map_map]

private theorem isometry_comp_pull {A B C : Hilbert} (U : Iso A B) (V : Iso B C) (T : Op C) :
    isometry (V.comp U) T = isometry U (isometry V T) := by
  apply operatorDiag
  intro x
  change ⟪x, sandwich (V.comp U).toContinuousLinearMap T x⟫_ℂ =
    ⟪x, sandwich U.toContinuousLinearMap (sandwich V.toContinuousLinearMap T) x⟫_ℂ
  rw [sandwichEntry, sandwichEntry, sandwichEntry]
  rfl

end Extend

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {body : Body.Calibration b}
variable {M : Body.Assignment f body} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

/-- Every tape operator is calibrated at the engine stop. -/
theorem final_detector_calibrated (V : Run Q r) (T : Op Q.tape.H) :
    isometry (V.fullRead.embed V.engine.stop) ((V.line.detector V.engine.stop).pull T) = T :=
  V.fullRead.detector V.engine.stop (by linarith [V.engine.after.1])
    Finset.univ V.finalCompleted T (tape_full_algebra Q.tape T)

/-- The spectator split is built from the actual unobserved stock, rotor,
field and dial. The additional detector environment is a separate factor. -/
structure FinalRunDilation (V : Run Q r) where
  stockRotor : Hilbert
  stockField : Hilbert
  spectator : Hilbert
  environment : Hilbert
  carrier : Hilbert
  rotor : Split V.line.other Q.base.frame.body stockRotor
  field : Split stockRotor x.H stockField
  dial : Split stockField V.engine.dial.H spectator
  detector : Split DetectorEnvironment spectator environment
  input : Split V.line.guides spectator V.engine.H
  output : Split Q.tape.H environment carrier
  lift : Iso V.engine.H carrier
  ready : DetectorEnvironment.E
  ready_unit : ‖ready‖ = 1
  input_pair : ∀ g u k v a,
    input.pair g (dial.pair (field.pair (rotor.pair u k) v) a) =
      V.engine.parts.pair (Q.base.kit.split.pair v
        (Q.base.extras.pair (V.line.system.pair g u) k)) a
  calibrated_pair : ∀ v a, lift (input.pair (V.fullRead.embed V.engine.stop v) a) =
    output.pair v (detector.pair ready a)
  tape_pull : ∀ T, isometry lift (output.left.pull T) = V.line.deliver V.engine.stop T
  spectator_pull : ∀ T, isometry lift (output.right.pull (detector.right.pull T)) = input.right.pull T
  field_pull : ∀ T, input.right.pull (dial.left.pull (field.right.pull T)) = V.engine.field T
  dial_pull : ∀ T, input.right.pull (dial.right.pull T) = V.engine.parts.right.pull T
  stock_pull : ∀ T, input.right.pull (dial.left.pull (field.left.pull (rotor.left.pull T))) =
    V.engine.stock (V.line.system.right.pull T)
  rotor_pull : ∀ T, input.right.pull (dial.left.pull (field.left.pull (rotor.right.pull T))) =
    V.engine.parts.left.pull (Q.base.kit.split.right.pull (Q.base.extras.right.pull T))

/-- Reassociate the installed engine splits and dilate its final detector in place. -/
theorem final_run_dilation (V : Run Q r) : Nonempty (FinalRunDilation V) := by
  let : Nonempty Q.tape.String := ⟨fun j => ⟨0, Q.tape.positive j⟩⟩
  obtain ⟨U, e, hU, he, hcal⟩ := calibrated_detector_dilation
    (V.line.detector V.engine.stop) (V.fullRead.embed V.engine.stop) (final_detector_calibrated V)
  obtain ⟨S₁, ⟨B₁⟩⟩ := hasSplit V.line.other Q.base.frame.body
  obtain ⟨I₁, hp₁, hl₁, hs₁, hr₁⟩ := reassociateSplit_exists V.line.system Q.base.extras B₁
  obtain ⟨S₂, ⟨B₂⟩⟩ := hasSplit S₁ x.H
  obtain ⟨I₂, hp₂, hl₂, hs₂, hf₂⟩ := reassociateSplit_exists I₁ (swapLegs Q.base.kit.split) B₂
  obtain ⟨S, ⟨B₃⟩⟩ := hasSplit S₂ V.engine.dial.H
  obtain ⟨I, hp₃, hl₃, hs₃, hd₃⟩ := reassociateSplit_exists I₂ V.engine.parts B₃
  obtain ⟨N, ⟨P⟩⟩ := hasSplit (joint Q.tape.H ℕ) S
  obtain ⟨K, ⟨E⟩⟩ := hasSplit DetectorEnvironment S
  obtain ⟨D, hp, hl, _, hs⟩ := reassociateSplit_exists (detectorSplit Q.tape.String) P E
  obtain ⟨L, hLp, hLl, hLr⟩ := extend_first_isometry I P U
  refine ⟨⟨S₁, S₂, S, K, N, B₁, B₂, B₃, E, I, D, L, e, he,
    ?_, ?_, ?_, ?_, ?_, hd₃, ?_, ?_⟩⟩
  · intro g u k v a
    rw [hp₃, hp₂, hp₁]
    rfl
  · intro v a
    rw [hLp, hcal, hp]
  · intro T
    rw [hl, hLl, ← hU, hl₃, hl₂, hl₁]
    rfl
  · intro T
    rw [hs, hLr]
  · intro T
    rw [hs₃, hf₂]
    rfl
  · intro T
    rw [hs₃, hs₂, hs₁]
    rfl
  · intro T
    rw [hs₃, hs₂, hr₁]
    rfl

namespace FinalRunDilation

variable {V : Run Q r} (D : FinalRunDilation V)

/-- The pure dilation follows the actual input and evolution to the actual stop. -/
def column : Iso Letters D.carrier :=
  D.lift.comp ((V.engine.atTime V.engine.stop).comp Q.incoming)

theorem record_pull (T : Op Q.tape.H) : V.read.record.pull T = isometry D.column (D.output.left.pull T) := by
  rw [column, isometry_comp_pull, D.tape_pull]
  exact V.field T

theorem field_operator (T : Op x.H) :
    isometry D.lift (D.output.right.pull (D.detector.right.pull
      (D.dial.left.pull (D.field.right.pull T)))) = V.engine.field T :=
  (D.spectator_pull _).trans (D.field_pull T)

theorem dial_operator (T : Op V.engine.dial.H) :
    isometry D.lift (D.output.right.pull (D.detector.right.pull (D.dial.right.pull T))) =
      V.engine.parts.right.pull T :=
  (D.spectator_pull _).trans (D.dial_pull T)

theorem field_vacuum_read (u : Letters.E) :
    ev (D.column u) (D.output.right.pull (D.detector.right.pull
      (D.dial.left.pull (D.field.right.pull (outer x.o x.o))))) =
      ev (V.state u V.engine.stop) (V.engine.field (outer x.o x.o)) := by
  have h := D.field_operator (outer x.o x.o)
  have he := sandwichEntry D.lift.toContinuousLinearMap
    (D.output.right.pull (D.detector.right.pull (D.dial.left.pull (D.field.right.pull (outer x.o x.o)))))
    (V.state u V.engine.stop) (V.state u V.engine.stop)
  exact he.symm.trans (congrArg (ev (V.state u V.engine.stop)) h)

theorem dial_read (u : Letters.E) (T : Op V.engine.dial.H) :
    ev (D.column u) (D.output.right.pull (D.detector.right.pull (D.dial.right.pull T))) =
      ev (V.state u V.engine.stop) (V.engine.parts.right.pull T) := by
  have he := sandwichEntry D.lift.toContinuousLinearMap
    (D.output.right.pull (D.detector.right.pull (D.dial.right.pull T)))
    (V.state u V.engine.stop) (V.state u V.engine.stop)
  exact he.symm.trans (congrArg (ev (V.state u V.engine.stop)) (D.dial_operator T))

/-- The physical field-vacuum premise transfers to the same field factor in the dilation. -/
theorem field_vacuum_bound {η : ℝ} (h : V.readings η) (u : Letters.E) (hu : ‖u‖ = 1) :
    1 - R ^ (-17 / 4 + η) ≤ (ev (D.column u) (D.output.right.pull (D.detector.right.pull
      (D.dial.left.pull (D.field.right.pull (outer x.o x.o)))))).re := by
  rw [D.field_vacuum_read]
  exact (h u hu).2.2.2

end FinalRunDilation

end QG.Scalar.Records
