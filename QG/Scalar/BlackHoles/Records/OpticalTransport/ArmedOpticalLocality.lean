import QG.Scalar.BlackHoles.Records.OpticalTransport.CompactOpticalMatrix

/-! The same capped and armed generator belongs to the installed flight algebra. -/

noncomputable section
open scoped Classical InnerProductSpace
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness
open QG.Canonical.BH.Driven QG.Canonical.RelayBank
open QG.Canonical.AppliedControls (Frame)

open private onPlacedColumns from QG.Scalar.BlackHoles.Records.OpticalTransport.FreshCountExactPulses

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}

private theorem frame_attach_eq_tensorPull (P : Frame E) (S : Op E.unsituated) :
    P.attach S = (transportSplit P.tensor E.placed.symm).left.pull S := by
  let J := transportSplit P.tensor E.placed.symm
  apply onTotal (pairTotal J)
  rintro ⟨u,y⟩
  change P.attach S (E.placed (P.tensor.pair u y)) = J.left.pull S (J.pair u y)
  rw [P.attach_simple, J.first]
  rfl

private theorem fullSpace_total (K : Hilbert) : Total (id : K.E → K.E) :=
  (totalSpan _).mpr (by simp : Dense (Submodule.span ℂ (Set.range (id : K.E → K.E)) : Set K.E))

/-- Associating the field and stock before attaching the rotor gives the
same placed field leg as associating the stock and rotor first. -/
theorem frame_attach_field (P : Frame E) (S : Op x.H) :
    P.attach (E.localFrame.left.pull S) =
      (transportSplit E.kit.split E.placed.symm).left.pull S := by
  let J := transportSplit E.kit.split E.placed.symm
  apply onPlacedColumns E (fullSpace_total x.H) (fullSpace_total E.internal)
  intro v w y
  change P.attach (E.localFrame.left.pull S) (placed E v w y) =
    J.left.pull S (J.pair v (E.extras.pair w y))
  rw [J.first]
  change P.attach (E.localFrame.left.pull S) (placed E v w y) = placed E (S v) w y
  have h (a : x.H.E) : E.placed (P.tensor.pair (E.localFrame.pair a w) y) = placed E a w y :=
    congrArg E.placed (P.simple a w y)
  rw [← h v, P.attach_simple, E.localFrame.first, h]

/-- The whole stock leg, independent of every field and rotor vector, has
the same placement under either grouping of the three tensor factors. -/
theorem frame_attach_stock (P : Frame E) (A : Op E.internal) :
    P.attach (E.localFrame.right.pull A) =
      (transportSplit E.kit.split E.placed.symm).right.pull (E.extras.left.pull A) := by
  let J := transportSplit E.kit.split E.placed.symm
  apply onPlacedColumns E (fullSpace_total x.H) (fullSpace_total E.internal)
  intro v w y
  change P.attach (E.localFrame.right.pull A) (placed E v w y) =
    J.right.pull (E.extras.left.pull A) (J.pair v (E.extras.pair w y))
  rw [J.second, E.extras.first]
  change P.attach (E.localFrame.right.pull A) (placed E v w y) = placed E v (A w) y
  have h (b : E.internal.E) : E.placed (P.tensor.pair (E.localFrame.pair v b) y) = placed E v b y :=
    congrArg E.placed (P.simple v b y)
  rw [← h w, P.attach_simple, E.localFrame.second, h]

private theorem frame_attach_mul (P : Frame E) (A B : Op E.unsituated) :
    P.attach (A * B) = P.attach A * P.attach B := by
  let J := transportSplit P.tensor E.placed.symm
  apply onTotal (pairTotal J)
  rintro ⟨u,y⟩
  change P.attach (A * B) (E.placed (P.tensor.pair u y)) =
      P.attach A (P.attach B (E.placed (P.tensor.pair u y)))
  rw [P.attach_simple, P.attach_simple, P.attach_simple]
  rfl

variable {F : Barrier} {s₀ : ℕ} {t : Schedule F d R s₀} {T : Ports E t}

private def relativeArmedOptical (Z : PortBank T) (S : Op x.H) (cost scale : ℝ) :
    Op E.unsituated :=
  let A := E.localFrame.right.pull (armedPortProjector Z)
  scale • (A * (E.localFrame.left.pull S + cost • (1 : Op E.unsituated)) * A)

private theorem relativeArmedOptical_attach (P : Frame E) (Z : PortBank T) (S : Op x.H)
    (cost scale : ℝ) :
    P.attach (relativeArmedOptical Z S cost scale) = armedOpticalLift Z S cost scale := by
  let J := transportSplit P.tensor E.placed.symm
  have hLinear : ∀ (A B : Op E.unsituated), P.attach (A + B) = P.attach A + P.attach B := by
    intro A B
    simp only [frame_attach_eq_tensorPull, map_add]
  have hScalar : ∀ (r : ℝ) (A : Op E.unsituated), P.attach (r • A) = r • P.attach A := by
    intro r A
    rw [frame_attach_eq_tensorPull, frame_attach_eq_tensorPull]
    exact map_smul (J.left.pull.restrictScalars ℝ) r A
  have hOne : P.attach 1 = 1 := by rw [frame_attach_eq_tensorPull, J.left.total]
  simp only [relativeArmedOptical, hScalar, frame_attach_mul, hLinear, hOne, frame_attach_field,
    frame_attach_stock, canonicalArmingOperator, armedOpticalLift]

/-- An exact placed field correction with a full-stock arming shift
satisfies the canonical compact-access predicate whenever the field
operator belongs to the specified region. -/
theorem armedOpticalLift_compact (P : Frame E) (Z : PortBank T) (G : Algebra x.H)
    (S : ℝ → Op x.H) (cost ramp : ℝ → ℝ) (hS : ∀ q, S q ∈ G) :
    P.compact G (fun q => armedOpticalLift Z (S q) (cost q) (ramp q)) := by
  refine ⟨fun q => relativeArmedOptical Z (S q) (cost q) (ramp q),
    fun q => ⟨(relativeArmedOptical_attach P Z (S q) (cost q) (ramp q)).symm, ?_⟩⟩
  intro U hU
  let A := E.localFrame.right.pull (armedPortProjector Z)
  have hA : Commute A U := (hU A (Or.inl (Or.inr ⟨armedPortProjector Z, rfl⟩))).symm
  have hX : Commute (E.localFrame.left.pull (S q)) U :=
    (hU _ (Or.inl (Or.inl ⟨S q, hS q, rfl⟩))).symm
  have hI : Commute ((cost q) • (1 : Op E.unsituated)) U :=
    (Commute.one_left U).smul_left _
  exact ((hA.mul_left (hX.add_left hI)).mul_left hA).smul_left _

variable {L : Route t} {H : ScalarModel.Null.Harmonics} {δ : ℝ}

/-- This is the optical conjunct of `Run.flightAccess` for the same
generator that satisfies `Belt.onStock`. -/
theorem armedBeltGenerator_compact (P : Frame E) (B : Belt x H L δ) (Z : PortBank T)
    (scalar : ℝ) (ramp : ℝ → ℝ) :
    P.compact (supportedLabels x {p | Lw d R*c.length/4 ≤ ‖p‖ ∧ ‖p‖ ≤ 8*Lw d R*c.length})
      (armedBeltGenerator B Z scalar ramp) :=
  armedOpticalLift_compact P Z _ (cappedBeltGenerator B)
    (fun _ => scalar * QG.Canonical.RelayBank.guard d R * bandwidth R)
    ramp (cappedBeltGenerator_mem_supportedLabels B)

end QG.Scalar.Records
