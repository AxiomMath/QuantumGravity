import QG.Scalar.Laboratory.Paths.PathPhysicalRotation

/-! Construction of the charged reset from its actual prefix-price and native
endpoint-admission inputs. -/

noncomputable section
open scoped Topology InnerProductSpace
namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths QG.Canonical QG.Canonical.Admission QG.Canonical.PathAccess Records

variable {c : Constants} {x : Realized c} {l : Layout} {r L : ℝ}
  (w : Field x) (R : Reset l r c) {S Y : Hilbert}
  (F : Split pathMemory S x.H) (J : Split x.H pathMemory Y)
  (D : Split pathMemory pathMemory (Approximation.oscillatorSpace (4+4)))
  (he : ∀ a b, F.left.pull (unitaryOp (pathMemoryWeyl a b)) = unitaryOp (displacement w R L a b))
  (hD : ∀ q p u v : Coord 4,
    D.left.pull (unitaryOp (Oscillator.weylCoord 1 q p)) *
      D.right.pull (unitaryOp (Oscillator.weylCoord 1 u v)) =
    unitaryOp (Oscillator.weylCoord 1 (joinCoord q u) (joinCoord p v)))
  (hV : D.pair (coordinateVacuum 4) (coordinateVacuum 4) = coordinateVacuum (4+4))

/-- The exact occupied reset uses the actual marginal at each prefix and
the native grant at the common stored endpoint. -/
def pathResetAt_of_price_and_grant {rule : Admission.Rule x} {B : ℝ}
    (price : ∀ θ ∈ Gate.resetAngles, ∀ ρ : State x.H,
      Reduced (pullOp (pathPhysicalRotation F J D θ) ∘ J.left.pull) (pathResetStart R J) ρ →
        MeanBound ρ x.D.energy (B/L))
    (grant : ∀ stock : State x.H,
      Reduced J.left.pull (pathStored_of_field_split w R F J he).blank stock →
      rule.call (resetCommand R L) (ground x)
        ((Witness.partialExpectation J (pathPacketState R)).pull ∘
          pullOp (pathPhysicalRotation F J D Gate.resetEndpoint))
        (resetPeak (pathStored_of_field_split w R F J he) (pathResetStart R J)
          (pathPhysicalRotation F J D)).toReal
        (stateMean stock x.D.energy - stateMean (ground x) x.D.energy)) :
    ResetAt rule (pathStored_of_field_split w R F J he) B := by
  let s := pathStored_of_field_split w R F J he
  let start := pathResetStart R J
  let U := pathPhysicalRotation F J D
  let vacuum := Witness.partialExpectation J (pathPacketState R)
  let reached (C : Channel Y x.H) (σ : State Y) := Witness.channelState C σ
  let stock := (reached J.left s.blank).choose
  have hstock : Reduced J.left.pull s.blank stock := fun A =>
    ((reached J.left s.blank).choose_spec A).symm
  refine
    { regular := pathStored_regularMemory w R F J he
      fresh := pathPacketState R
      start := start
      prepare := vacuum.pull
      rotations := U
      packet := pathPacketState_read R
      freshInput := pathResetStart_fresh R J
      startLaw := pathResetStart_reduced R J
      continuous := fun v => (pathPhysicalRotation_continuous F J D v).continuousOn
      zero := pathPhysicalRotation_zero F J D
      commutant := pathPhysicalRotation_fixes w R F J D he
      weyl := pathPhysicalRotation_weyl w R F J D he hD
      endpoint := pathPhysicalRotation_endpoint w R F J D he hD hV
      angles := ?_
      stock := stock
      stockLaw := hstock
      grant := grant stock hstock }
  intro θ hθ
  let rot := Witness.rotation (U θ)
  let Q := postChannel rot J.left
  obtain ⟨ρ,hρ⟩ := Witness.channelState Q start
  have h : Reduced (pullOp (U θ) ∘ J.left.pull) start ρ := by
    intro A
    rw [← hρ, postChannel_pull, Witness.rotationPull]
    rfl
  exact ⟨ρ, h, price θ hθ ρ h⟩

end QG.Scalar.Laboratory
