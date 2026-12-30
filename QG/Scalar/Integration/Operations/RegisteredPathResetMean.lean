import QG.Scalar.Integration.Operations.PathResetLimits
import QG.Scalar.Laboratory.Paths.ComovingPhysicalMean

/-! Charge the field marginal of the native path reset by its cut-chart mean. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration

open ScalarModel Witness Boson Canonical Canonical.Admission

variable {c : Constants} {x : Realized c} {l : Paths.Layout} {r L : ℝ}
  {w : Field x} {R : Paths.Reset l r c} {s : Canonical.Paths.Stored w R L}
  {rule : Rule x}

/-- The physical reset and its exact endpoint request, ahead of the marginal
energy estimate. The channel and clock are those granted by the native rule. -/
structure CutPathReset (rule : Rule x) (s : Canonical.Paths.Stored w R L) where
  regular : Gate.RegularMemoryWeyl s
  fresh : State s.memory
  start : State s.H
  prepare : Pull x.H s.H
  rotations : (Paths.Slot → ℝ) → Unitary s.H s.H
  packet : ∀ a b, fresh.read (unitaryOp (s.old a b)) = Paths.resetValue R a b
  freshInput : Fresh s.J fresh prepare
  startLaw : Reduced prepare (ground x) start
  continuous : ∀ v : s.H.E, ContinuousOn (fun θ => rotations θ v) Gate.resetAngles
  zero : rotations 0 = LinearIsometryEquiv.refl ℂ s.H.E
  commutant : Gate.FixesResetCommutant s rotations
  weyl : Gate.RotatesResetWeyl s rotations
  endpoint : Reduced (pullOp (rotations Gate.resetEndpoint)) start s.blank
  stock : State x.H
  stockLaw : Reduced s.J.left.pull s.blank stock
  channel : Channel x.H s.H
  clock : Spectrum s.H
  channelLaw : ∀ T, channel.pull T = prepare (pullOp (rotations Gate.resetEndpoint) T)
  grant : rule.grant (PathAccess.resetCommand R L)
    (fieldRequest (ground x) channel clock [] (PathAccess.resetPeak s start rotations).toReal
      (stateMean stock x.D.energy - stateMean (ground x) x.D.energy))

namespace CutPathReset

variable (A : CutPathReset rule s)

/-- Uniform energy in the comoving cut chart of the actual rotated field
marginal. The inverse field identification precedes inverse dilation. -/
def CutBudget (B : ℝ) : Prop :=
  ∀ θ ∈ Gate.resetAngles, ∃ ρ : State x.H,
    Reduced (pullOp (A.rotations θ) ∘ s.J.left.pull) A.start ρ ∧
      (inFrame (x.J.symm.trans (x.F.scaling L).symm) ρ).mean x.F.energy ≤ ENNReal.ofReal B

/-- The actual endpoint request with its original peak, work and clock. -/
def request : Request x.H :=
  fieldRequest (ground x) A.channel A.clock [] (PathAccess.resetPeak s A.start A.rotations).toReal
    (stateMean A.stock x.D.energy - stateMean (ground x) x.D.energy)

variable (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {B C : ℝ}
  (hL : 0 < L) (hB : 0 ≤ B) (hC : 0 ≤ C)
  (form : ∀ v : x.H.E, (∫⁻ e, ENNReal.ofReal e ∂x.D.energy.law (x.J v)) ≤
    ENNReal.ofReal C * (∫⁻ e, ENNReal.ofReal e ∂x.F.energy.law v))
  (budget : A.CutBudget B)

/-- The conversion supplies all the physical angle means in the existing reset interface,
for the same field marginals and the supplied endpoint. -/
def toResetAt : PathAccess.ResetAt rule s (C * B) where
  regular := A.regular
  fresh := A.fresh
  start := A.start
  prepare := A.prepare
  rotations := A.rotations
  packet := A.packet
  freshInput := A.freshInput
  startLaw := A.startLaw
  continuous := A.continuous
  zero := A.zero
  commutant := A.commutant
  weyl := A.weyl
  endpoint := A.endpoint
  angles := fun θ hθ => by
    obtain ⟨ρ, hρ, hBudget⟩ := budget θ hθ
    exact ⟨ρ, hρ, QG.Scalar.Laboratory.physicalMeanBound_of_cut S hF hL hB hC form ρ hBudget⟩
  stock := A.stock
  stockLaw := A.stockLaw
  grant := ⟨A.channel, A.channelLaw, A.clock, A.grant⟩

include S hF hL hB hC form budget in
/-- The granted open event produces the original joint blank and its
specified field stock. The same uniform cut bound also prices that stock. -/
theorem reached (installed : OperatedLimits.Installed rule) :
    ReachedAccess rule (PathAccess.resetCommand R L) A.request 0 (ground x) 0 ∧
      Reduced (A.request.proposed.event 0 Set.univ).pull (ground x) s.blank ∧
      Reduced ((A.request.proposed.event 0 Set.univ).pull ∘ s.J.left.pull) (ground x) A.stock ∧
      MeanBound A.stock x.D.energy (C * B / L) := by
  have hPull (T : Op s.H) : (A.request.proposed.event 0 Set.univ).pull T =
      A.prepare (pullOp (A.rotations Gate.resetEndpoint) T) :=
    (channelPull (fun _ : Record => A.channel) (fun _ _ => measurable_const) 0 T).trans (A.channelLaw T)
  have hBlank : Reduced (A.request.proposed.event 0 Set.univ).pull (ground x) s.blank :=
    fun T => (A.endpoint T).trans ((A.startLaw _).trans (congrArg (ground x).read (hPull T).symm))
  refine ⟨ReachedAccess.ofAnswer A.grant installed, hBlank,
    fun T => (A.stockLaw T).trans (hBlank _), ?_⟩
  have hEndpoint : Gate.resetEndpoint ∈ Gate.resetAngles := by
    intro i
    change 0 ≤ Real.pi / 2 ∧ Real.pi / 2 ≤ Real.pi / 2
    exact ⟨by positivity, le_rfl⟩
  have hStock : Reduced (pullOp (A.rotations Gate.resetEndpoint) ∘ s.J.left.pull) A.start A.stock :=
    fun T => (A.stockLaw T).trans (A.endpoint _)
  obtain ⟨ρ, hρ, hPrice⟩ := (A.toResetAt S hF hL hB hC form budget).angles _ hEndpoint
  exact ⟨((PathAccess.fieldMean_eq hStock).symm.trans (PathAccess.fieldMean_eq hρ)).trans_le hPrice.1,
    hPrice.2⟩

end CutPathReset
end QG.Scalar.Integration
