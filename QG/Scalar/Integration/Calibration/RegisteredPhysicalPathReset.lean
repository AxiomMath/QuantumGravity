import QG.Scalar.Integration.Operations.RegisteredPathResetMean
import QG.Scalar.Laboratory.Resets.PathResetReads
import QG.Scalar.Laboratory.Resets.PathResetGrant

/-! The actual transported reset rotation and its charged endpoint on the
registered final cut. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.Paths Witness Boson QG.Approximation Canonical Canonical.Admission
open QG.Scalar.Laboratory


variable {c : Constants} {x : Realized c}
    (w : Field x) {l : Paths.Layout} {r L : ℝ} (R : Paths.Reset l r c)

variable {S Y : Hilbert} (F : Split pathMemory S x.H)
    (J : Split x.H pathMemory Y)
    (D : Split pathMemory pathMemory (oscillatorSpace (4+4)))
    (he : ∀ a b, F.left.pull (unitaryOp (pathMemoryWeyl a b)) =
      unitaryOp (displacement w R L a b))
    (hD : ∀ q p u v : Coord 4,
      D.left.pull (unitaryOp (Oscillator.weylCoord 1 q p)) *
        D.right.pull (unitaryOp (Oscillator.weylCoord 1 u v)) =
        unitaryOp (Oscillator.weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (hV : D.pair (coordinateVacuum 4) (coordinateVacuum 4) = coordinateVacuum (4+4))

local notation "stored₀" => pathStored_of_field_split w R F J he
local notation "start₀" => pathResetStart (x := x) R J
local notation "U₀" => pathPhysicalRotation (x := x) F J D

private abbrev physicalMarginal (θ : Paths.Slot → ℝ) (ρ : State x.H) : Prop :=
  Reduced (pullOp (U₀ θ) ∘ J.left.pull) start₀ ρ

local notation "marginal₀" => physicalMarginal (x := x) R F J D

variable (sectors : Sectors x.H) (hF : x.F = sectors.fock c.hbar)
    {B C : ℝ} (hL : 0 < L) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (form : ∀ v : x.H.E, (∫⁻ e, ENNReal.ofReal e ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal C * (∫⁻ e, ENNReal.ofReal e ∂x.F.energy.law v))
    (cut : ∀ θ ∈ Gate.resetAngles, ∀ ρ : State x.H,
      physicalMarginal (x := x) R F J D θ ρ →
        (inFrame (x.J.symm.trans (x.F.scaling L).symm) ρ).mean x.F.energy ≤ ENNReal.ofReal B)

set_option backward.isDefEq.respectTransparency false in
include he hD sectors hF hL hB hC form cut in
/-- Each field marginal of the physical four-slot rotation has both its
charged mean and the full characteristic reading on the reset commutant. -/
theorem registeredPhysicalReset_marginal (θ : Paths.Slot → ℝ) (hθ : θ ∈ Gate.resetAngles)
    (ρ : State x.H) (hρ : marginal₀ θ ρ) :
    MeanBound ρ x.D.energy (C * B / L) ∧
      ∀ T : Op x.H, (∀ a b, Commute T (unitaryOp (displacement w R L a b))) →
        ∀ a b : Paths.Slot → ℝ,
          ρ.read (unitaryOp (displacement w R L a b) * T) =
            ev x.o (unitaryOp (displacement w R L
              (fun i => Real.cos (θ i) * a i) (fun i => Real.cos (θ i) * b i)) * T) *
              resetValue R (fun i => -(Real.sin (θ i) * a i)) (fun i => -(Real.sin (θ i) * b i)) := by
  have budget := cut θ hθ ρ hρ
  have mean := physicalMeanBound_of_cut (x := x) (L := L) (B := B) (C := C)
    sectors hF hL hB hC form ρ budget
  refine ⟨mean, ?_⟩
  intro T hT a b
  have reading := pathResetMarginal_characteristic w R F J D he hD θ hθ ρ hρ T hT a b
  change _ = ev x.o (unitaryOp (displacement w R L
    (fun i => Real.cos (θ i) * a i + Real.sin (θ i) * 0)
    (fun i => Real.cos (θ i) * b i + Real.sin (θ i) * 0)) * T) *
      resetValue R (fun i => Real.cos (θ i) * 0 - Real.sin (θ i) * a i)
        (fun i => Real.cos (θ i) * 0 - Real.sin (θ i) * b i) at reading
  simpa only [mul_zero, add_zero, zero_sub] using reading

variable {rule : Rule x}
    (native : ∀ stock : State x.H,
      Reduced J.left.pull (pathStored_of_field_split w R F J he).blank stock →
      rule.call (PathAccess.resetCommand R L) (ground x)
        ((partialExpectation J (pathPacketState R)).pull ∘
          pullOp (pathPhysicalRotation (x := x) F J D Gate.resetEndpoint))
        (PathAccess.resetPeak (pathStored_of_field_split w R F J he) (pathResetStart (x := x) R J)
          (pathPhysicalRotation (x := x) F J D)).toReal
        (stateMean stock x.D.energy - stateMean (ground x) x.D.energy))

set_option backward.isDefEq.respectTransparency false in
/-- The physical rotation uses the cut mean bound and the native endpoint call with its own
reduced stock, reset peak and work. -/
def registeredPhysicalResetAt : PathAccess.ResetAt rule stored₀ (C * B) := by
  refine pathResetAt_of_price_and_grant w R F J D he hD hV (B := C * B) ?_ native
  intro θ hθ ρ hρ
  change marginal₀ θ ρ at hρ
  have budget := cut θ hθ ρ hρ
  exact physicalMeanBound_of_cut (x := x) (L := L) (B := B) (C := C)
    sectors hF hL hB hC form ρ budget

local notation "A₀" =>
  registeredPhysicalResetAt w R F J D he hD hV sectors hF hL hB hC form cut native

set_option maxHeartbeats 400000 in
include sectors hF hL hB hC form cut native hD hV in
/-- The native reset's own endpoint event has its original blank and field
stock. Its stock has the same mean bound as the physical prefix family. -/
theorem registeredPhysicalReset_reached (installed : OperatedLimits.Installed rule) :
    ∃ (channel : Channel x.H (stored₀).H) (clock : Spectrum (stored₀).H),
      let req := fieldRequest (ground x) channel clock []
        (PathAccess.resetPeak stored₀ (A₀).start (A₀).rotations).toReal
        (stateMean (A₀).stock x.D.energy - stateMean (ground x) x.D.energy)
      ReachedAccess rule (PathAccess.resetCommand R L) req 0 (ground x) 0 ∧
        Reduced (req.proposed.event 0 Set.univ).pull (ground x) (stored₀).blank ∧
        Reduced ((req.proposed.event 0 Set.univ).pull ∘ (stored₀).J.left.pull) (ground x) (A₀).stock ∧
        MeanBound (A₀).stock x.D.energy (C * B / L) := by
  let A := A₀
  obtain ⟨V, clock, hAccess, hBlank⟩ := pathReset_reachedAccess A installed
  refine ⟨V, clock, hAccess, ?_, ?_, ?_⟩
  · intro T
    exact (hBlank T).trans (congrArg (ground x).read
      (channelPull (fun _ : Record => V) (fun _ _ => measurable_const) 0 T).symm)
  · intro T
    exact ((A.stockLaw T).trans (hBlank _)).trans (congrArg (ground x).read
      (channelPull (fun _ : Record => V) (fun _ _ => measurable_const) 0 _).symm)
  · refine physicalMeanBound_of_cut (x := x) (L := L) (B := B) (C := C)
      sectors hF hL hB hC form A.stock ?_
    have hEndpoint : Gate.resetEndpoint ∈ Gate.resetAngles := by
      intro i
      change 0 ≤ Real.pi / 2 ∧ Real.pi / 2 ≤ Real.pi / 2
      exact ⟨by positivity, le_rfl⟩
    exact cut _ hEndpoint _ (fun T => (A.stockLaw T).trans (A.endpoint _))

end QG.Scalar.Integration
