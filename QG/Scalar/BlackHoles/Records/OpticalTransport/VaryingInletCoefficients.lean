import QG.Scalar.BlackHoles.Records.OpticalTransport.GuardedReachedCoefficients
import QG.Scalar.BlackHoles.Records.OpticalTransport.ReachedFlightCalendar

/-! The full bounded written stock chart, with the body level held separately. -/

noncomputable section

set_option maxHeartbeats 1300000

open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven QG.Canonical.RelayBank

open private reachedLabel_ext involutive_flightBlend_norm from
  QG.Scalar.BlackHoles.Records.OpticalTransport.GuardedReachedCoefficients
open private axisOccupation_at from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightOccupationError
open private axisOccupation_sum from QG.Scalar.BlackHoles.Records.OpticalTransport.ScheduledActiveOpening

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t} {ι : Type}
variable {E : Base x d R} {T : Ports E t} {Tape₀ : Tape} {D₀ : Receiver t L Tape₀}
variable {Y : Engine E} {Z : PortBank T} {U : Lines Y D₀} {counter : Spectrum U.other}
variable {digit : ℕ → U.other.E} {guide : t.Port → ℝ → ℕ → U.guides.E}
variable {J : Registers Z U counter digit} {H : Harmonics} {δ : ℝ}

/-- Allow every written stock slot to vary, subject to the literal total cap. -/
abbrev VaryingInletLabel (t : Schedule F d R s₀) (ι : Type) (cap : ℕ) :=
  {z : ReachedPacketLabel t ι // z.total ≤ cap}

instance [Fintype ι] (cap : ℕ) : Fintype (VaryingInletLabel t ι cap) := by
  let I := Fin (cap + 1)
  let coords := fun z : VaryingInletLabel t ι cap =>
    ((fun i => (⟨z.val.word i, Nat.lt_succ_of_le
        ((z.val.component_le_word i).trans (z.val.word_le_total.trans z.property))⟩ : I)),
      (fun u j => (⟨z.val.stock u j, Nat.lt_succ_of_le ((z.val.stock_le_total u j).trans z.property)⟩ : I)),
      (fun u => (⟨z.val.guideCount u, Nat.lt_succ_of_le
        ((Nat.le_add_right _ _).trans ((z.val.guide_le_total u).trans z.property))⟩ : I)),
      (fun u => (⟨z.val.guideTail u, Nat.lt_succ_of_le
        ((Nat.le_add_left _ _).trans ((z.val.guide_le_total u).trans z.property))⟩ : I)),
      z.val.digit)
  have hcoords : Function.Injective coords := by
    intro v w h
    apply Subtype.ext
    refine reachedLabel_ext ?_ ?_ ?_ ?_ ?_
    · ext i
      exact congrArg (fun p => (p.1 i).val) h
    · funext u j
      exact congrArg (fun p => (p.2.1 u j).val) h
    · funext u
      exact congrArg (fun p => (p.2.2.1 u).val) h
    · funext u
      exact congrArg (fun p => (p.2.2.2.1 u).val) h
    · exact congrArg (fun p => p.2.2.2.2) h
  letI := Finite.of_injective coords hcoords
  exact Fintype.ofFinite _

/-- The retained chart at any port is the slice with that written inlet.
All slices fit into the varying chart, with their label values unchanged. -/
def fixedInletEmbedding (u : t.Port) (k cap : ℕ) :
    GuardedReachedLabel t ι u k cap ↪ VaryingInletLabel t ι cap where
  toFun z := ⟨z.val, z.property.2⟩
  inj' _ _ h := Subtype.ext (congrArg (fun z : VaryingInletLabel t ι cap => z.val) h)

/-- Partition the varying chart by the actual occupation of one inlet. -/
def varyingInletPartition (u : t.Port) (cap : ℕ) :
    VaryingInletLabel t ι cap ≃ Σ k : Fin (cap + 1), GuardedReachedLabel t ι u k.val cap where
  toFun z := ⟨⟨z.val.stock u 0, Nat.lt_succ_of_le ((z.val.stock_le_total u 0).trans z.property)⟩,
    ⟨z.val, rfl, z.property⟩⟩
  invFun z := fixedInletEmbedding u z.1.val cap z.2
  left_inv _ := rfl
  right_inv z := by
    rcases z with ⟨⟨k, hk⟩, ⟨z, hz, hcap⟩⟩
    change z.stock u 0 = k at hz
    subst k
    rfl

/-- Embed coherent coefficients from a fixed retained row by the written labels. -/
def fixedInletCoefficientIsometry [Fintype ι] (u : t.Port) (k cap : ℕ) :
    Iso (Register (GuardedReachedLabel t ι u k cap)) (Register (VaryingInletLabel t ι cap)) := by
  let B := EuclideanSpace.basisFun (GuardedReachedLabel t ι u k cap) ℂ
  let C := EuclideanSpace.basisFun (VaryingInletLabel t ι cap) ℂ
  let e := fixedInletEmbedding (ι := ι) u k cap
  let D := B.toBasis.constr ℂ (C ∘ e)
  refine D.isometryOfOrthonormal (v := B.toBasis) B.orthonormal ?_
  have he : D ∘ B.toBasis = C ∘ e := funext (B.toBasis.constr_basis ℂ (C ∘ e))
  rw [he]
  exact C.orthonormal.comp e e.injective

theorem fixedInletCoefficientIsometry_basis [Fintype ι] (u : t.Port) (k cap : ℕ)
    (z : GuardedReachedLabel t ι u k cap) :
    let B := EuclideanSpace.basisFun (GuardedReachedLabel t ι u k cap) ℂ
    let C := EuclideanSpace.basisFun (VaryingInletLabel t ι cap) ℂ
    fixedInletCoefficientIsometry (ι := ι) u k cap (B z) = C (fixedInletEmbedding u k cap z) := by
  exact (EuclideanSpace.basisFun (GuardedReachedLabel t ι u k cap) ℂ).toBasis.constr_basis ℂ _ z

/-- A selected move from the literal pulse array, including launch and
rail stages at the current inlet. -/
inductive VaryingInletMove (A : ScheduledFlightOpenings L J H δ guide) (hR : 0 < R) (ι : Type) where
  | launch (v : t.Port) (q : ℝ) (hq : q ∈ Icc (relayLaunchFirst t v) (portTime t v)) (i : ι)
  | rail (v : t.Port) (j : Fin (relays d R)) (q : ℝ)
      (hq : q ∈ Icc
        (relayChain Z (relayLaunchFirst t) (fun w => (relayLaunch_margin t hR w).1) v j).first
        (relayChain Z (relayLaunchFirst t) (fun w => (relayLaunch_margin t hR w).1) v j).last)
  | read (v : t.Port) (q : ℝ) (hq : q ∈ Icc (relayReadFirst L v) (L.recv v)) (i : ι)

namespace VaryingInletMove

variable {A : ScheduledFlightOpenings L J H δ guide} {hR : 0 < R}

def date : VaryingInletMove A hR ι → ℝ
  | .launch _ q _ _ => q
  | .rail _ _ q _ => q
  | .read _ q _ _ => q

def stage : VaryingInletMove A hR ι → ReachedFlightStage t
  | .launch v _ _ _ => (v, Sum.inr false)
  | .rail v j _ _ => (v, Sum.inl j)
  | .read v _ _ _ => (v, Sum.inr true)

theorem date_mem_window (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q) (move : VaryingInletMove A hR ι) :
    move.date ∈ Icc (reachedFlightPulse A pose hR hm move.stage).first
      (reachedFlightPulse A pose hR hm move.stage).last := by
  cases move with
  | launch _ _ hq _ | rail _ _ _ hq | read _ _ hq _ => exact hq

/-- Read a selected comparison move from a stage in its closed window. -/
def ofStage (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q)
    (launchLetter readLetter : t.Port → ι) (i : ReachedFlightStage t) (q : ℝ)
    (hq : q ∈ Icc (reachedFlightPulse A pose hR hm i).first (reachedFlightPulse A pose hR hm i).last) :
    VaryingInletMove A hR ι := by
  rcases i with ⟨v, j | launchOrRead⟩
  · exact .rail v j q hq
  · cases launchOrRead
    · exact .launch v q hq (launchLetter v)
    · exact .read v q hq (readLetter v)

theorem stage_date_ofStage (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q)
    (launchLetter readLetter : t.Port → ι) (i : ReachedFlightStage t) (q : ℝ)
    (hq : q ∈ Icc (reachedFlightPulse A pose hR hm i).first (reachedFlightPulse A pose hR hm i).last) :
    let move := ofStage (A := A) (hR := hR) pose hm launchLetter readLetter i q hq
    (move.stage, move.date) = (i, q) := by
  rcases i with ⟨v, j | launchOrRead⟩
  · rfl
  · cases launchOrRead <;> rfl

/-- The label update uses the installed guarded branch on the written stock. -/
def target (z : ReachedPacketLabel t ι) : VaryingInletMove A hR ι → ReachedPacketLabel t ι
  | .launch v q hq i => z.launch (A.launch v q hq) i
  | .rail v j _ _ => z.relay v j
  | .read v q hq i => z.read (A.read v q hq) i

theorem target_total [Fintype ι] (move : VaryingInletMove A hR ι) (z : ReachedPacketLabel t ι) :
    (move.target z).total = z.total := by
  cases move with
  | launch v q hq i => exact z.launch_total (A.launch v q hq) i
  | rail v j _ _ => exact z.relay_total v j
  | read v q hq i => exact z.read_total (A.read v q hq) i

theorem target_involutive (move : VaryingInletMove A hR ι) : Function.Involutive move.target := by
  cases move with
  | launch v q hq i => exact ReachedPacketLabel.launch_involutive (A.launch v q hq) i
  | rail v j _ _ => exact ReachedPacketLabel.relay_involutive v j
  | read v q hq i => exact ReachedPacketLabel.read_involutive (A.read v q hq) i

def guardedTarget [Fintype ι] (move : VaryingInletMove A hR ι) (cap : ℕ) :
    Equiv.Perm (VaryingInletLabel t ι cap) :=
  Function.Involutive.toPerm (f := fun z => ⟨move.target z.val,
    (move.target_total z.val).trans_le z.property⟩)
    (fun z => Subtype.ext (move.target_involutive z.val))

def exchange [Fintype ι] (move : VaryingInletMove A hR ι) (cap : ℕ) :
    Unitary (Register (VaryingInletLabel t ι cap)) (Register (VaryingInletLabel t ι cap)) :=
  let b := EuclideanSpace.basisFun (VaryingInletLabel t ι cap) ℂ
  b.equiv b (move.guardedTarget cap)

theorem exchange_basis [Fintype ι] (move : VaryingInletMove A hR ι) (cap : ℕ)
    (z : VaryingInletLabel t ι cap) :
    let b := EuclideanSpace.basisFun (VaryingInletLabel t ι cap) ℂ
    move.exchange cap (b z) = b (move.guardedTarget cap z) :=
  OrthonormalBasis.equiv_apply_basis ..

theorem exchange_involutive [Fintype ι] (move : VaryingInletMove A hR ι) (cap : ℕ) :
    Function.Involutive (move.exchange cap) := by
  let b := EuclideanSpace.basisFun (VaryingInletLabel t ι cap) ℂ
  let U := move.exchange cap
  have h : U.trans U = LinearIsometryEquiv.refl ℂ _ := by
    apply b.toBasis.ext_linearIsometryEquiv
    intro z
    change U (U (b z)) = b z
    rw [show U = move.exchange cap from rfl, exchange_basis, exchange_basis]
    exact congrArg b (Subtype.ext (move.target_involutive z.val))
  exact fun v => DFunLike.congr_fun h v

theorem exchange_adjoint [Fintype ι] (move : VaryingInletMove A hR ι) (cap : ℕ) :
    (unitaryOp (move.exchange cap)).adjoint = unitaryOp (move.exchange cap) := by
  let U := move.exchange cap
  rw [show (unitaryOp U).adjoint = unitaryOp U.symm from U.adjoint_eq_symm]
  apply ContinuousLinearMap.ext
  intro v
  exact U.symm_apply_eq.mpr ((move.exchange_involutive cap v).symm)

theorem rotation_norm [Fintype ι] (move : VaryingInletMove A hR ι) (cap : ℕ) (τ : ℝ)
    (v : (Register (VaryingInletLabel t ι cap)).E) :
    ‖flightBlend τ v (move.exchange cap v)‖ = ‖v‖ :=
  involutive_flightBlend_norm _ (move.exchange_involutive cap) τ v

end VaryingInletMove

namespace ReachedPacketLabel

variable {v : t.Port} {q : ℝ}

/-- At launch the written last relay and the active opening occupation
exchange precisely when their combined occupation is within the opening guard. -/
theorem launch_live_at (z : ReachedPacketLabel t ι) (A : Opening x H L v q 1 δ) (i : ι)
    (hlive : z.word i + z.stock v (Fin.last (relays d R)) ≤ guard d R) :
    (z.launch A i).word i = z.stock v (Fin.last (relays d R)) ∧
      (z.launch A i).stock v (Fin.last (relays d R)) = z.word i := by
  simp only [launch, contactLaunchTarget, axisOccupation_sum, ite_eq_left hlive,
    changeNumber, Function.update_self, updatePacketOccupation_at, PortOccupations.write_here,
    axisOccupation_at, and_self]

theorem launch_overflow_at (z : ReachedPacketLabel t ι) (A : Opening x H L v q 1 δ) (i : ι)
    (hover : guard d R < z.word i + z.stock v (Fin.last (relays d R))) : z.launch A i = z := by
  simp only [launch, contactLaunchTarget, axisOccupation_sum, ite_eq_right hover.not_ge,
    axisOccupation_at, updatePacketOccupation_self]

theorem launch_eq_across_dates (z : ReachedPacketLabel t ι) (A : Opening x H L v q 1 δ)
    {q' : ℝ} (A' : Opening x H L v q' 1 δ) (i : ι) : z.launch A i = z.launch A' i := by
  simp only [launch, contactLaunchTarget, axisOccupation_sum]
  split_ifs
  · simp only [changeNumber, Function.update_self, axisOccupation_at]
  · simp only [axisOccupation_at]

private theorem read_nonactive_count (A : Opening x H L v q 4 δ) (k : ℕ) :
    (∑ j ∈ Finset.univ.erase A.active, axisOccupation A.active k j) = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  simp [axisOccupation, Finset.ne_of_mem_erase hj]

theorem read_live_at (z : ReachedPacketLabel t ι) (A : Opening x H L v q 4 δ) (i : ι)
    (hlive : z.guideTail v + z.word i + z.guideCount v ≤ guard d R) :
    let r := receive (t.freq v) s₀ (guard d R) (z.word i, z.guideCount v, z.digit.val)
    ((z.read A i).word i, (z.read A i).guideCount v, (z.read A i).digit.val) = r := by
  simp only [read, contactReadTarget, read_nonactive_count, add_zero, axisOccupation_at, receiveAll, ite_eq_left hlive,
    changeNumber, Function.update_self, updatePacketOccupation_at]

theorem read_overflow_at (z : ReachedPacketLabel t ι) (A : Opening x H L v q 4 δ) (i : ι)
    (hover : guard d R < z.guideTail v + z.word i + z.guideCount v) : z.read A i = z := by
  simp only [read, contactReadTarget, read_nonactive_count, add_zero, axisOccupation_at, overflow hover, changeNumber,
    Function.update_self, updatePacketOccupation_self, Function.update_eq_self]

theorem read_eq_across_dates (z : ReachedPacketLabel t ι) (A : Opening x H L v q 4 δ)
    {q' : ℝ} (A' : Opening x H L v q' 4 δ) (i : ι) : z.read A i = z.read A' i := by
  simp only [read, contactReadTarget, read_nonactive_count, add_zero, axisOccupation_at,
    changeNumber, Function.update_self]

end ReachedPacketLabel

namespace VaryingInletMove

variable {A : ScheduledFlightOpenings L J H δ guide} {hR : 0 < R}

/-- With the packet letters fixed, a stage acts by a constant written
permutation as the physical opening axes move. -/
theorem exchange_ofStage_eq [Fintype ι] (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q)
    (launchLetter readLetter : t.Port → ι) (i : ReachedFlightStage t) (cap : ℕ) {q q' : ℝ}
    (hq : q ∈ Icc (reachedFlightPulse A pose hR hm i).first (reachedFlightPulse A pose hR hm i).last)
    (hq' : q' ∈ Icc (reachedFlightPulse A pose hR hm i).first (reachedFlightPulse A pose hR hm i).last) :
    (ofStage (A := A) (hR := hR) pose hm launchLetter readLetter i q hq).exchange cap =
      (ofStage (A := A) (hR := hR) pose hm launchLetter readLetter i q' hq').exchange cap := by
  let B := EuclideanSpace.basisFun (VaryingInletLabel t ι cap) ℂ
  let m := ofStage (A := A) (hR := hR) pose hm launchLetter readLetter i q hq
  let m' := ofStage (A := A) (hR := hR) pose hm launchLetter readLetter i q' hq'
  apply B.toBasis.ext_linearIsometryEquiv
  intro z
  change m.exchange cap (B z) = m'.exchange cap (B z)
  rw [exchange_basis, exchange_basis]
  apply congrArg B
  apply Subtype.ext
  rcases i with ⟨v, j | launchOrRead⟩
  · rfl
  · cases launchOrRead
    · exact z.val.launch_eq_across_dates (A.launch v q hq) (A.launch v q' hq') (launchLetter v)
    · exact z.val.read_eq_across_dates (A.read v q hq) (A.read v q' hq') (readLetter v)

end VaryingInletMove

/-- The literal rail guard follows from the total cap on every inlet slice. -/
theorem varyingInlet_rail_live (hR : 2 ≤ R) (z : VaryingInletLabel t ι (2 * guard d R))
    (v : t.Port) (j : Fin (relays d R)) :
    z.val.stock v j.castSucc ≤ ⌊R ^ 6⌋₊ ∧ z.val.stock v j.succ ≤ ⌊R ^ 6⌋₊ := by
  let w : GuardedReachedLabel t ι v (z.val.stock v 0) (2 * guard d R) := ⟨z.val, rfl, z.property⟩
  exact guardedReachedLabel_rail_live hR w v j

end QG.Scalar.Records
