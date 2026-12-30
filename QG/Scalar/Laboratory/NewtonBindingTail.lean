import QG.Scalar.Integration.Experiments.RegisteredNewtonRays
import QG.Scalar.Integration.Splitting.RegisteredOuterGraphs
import QG.Scalar.Scattering.Transport.FieldBindingEscape
import QG.Scalar.Scattering.PairComparison.PairFamily

/-! The local cut for a Newton word followed by marked binding. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH ScalarModel.Paths Witness Boson Fields QG.Scalar.Integration Scattering
open RegisteredNearby RegisteredSplitting
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The marked binding alone supplies a field tail for the physical Newton
word, with the other four positions filled by the identity. -/
theorem newton_binding_tail {c : Constants} {A : CollisionData} {S : RadialRegistration.Selection c A}
    {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
    {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (word : PhysicalWord S Y motion s first d d' shell)
    {N : ℕ} {τ : ℝ}
    {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    (T : QG.Scalar.Binding.PrivateBinding.Table sched N) :
    let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
    ∃ I : FactorMap (elementaryBoundary c),
      I.map = LinearIsometryEquiv.refl ℂ completedHilbert.E ∧
      RadialRegistration.FieldTail Q I (QG.Scalar.Binding.PrivateBinding.bind T) I I I := by
  intro Q
  let I : FactorMap (elementaryBoundary c) :=
    { map := LinearIsometryEquiv.refl ℂ _
      symmetry := ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
      forward := identityControl _
      backward := identityControl _ }
  refine ⟨I, rfl, ?_, fun _ _ => rfl, outer_fixes_one Q word.bands.particle,
    ?_, word.free, fun out => (word.split out).1⟩
  · intro U hU v
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl | rfl | rfl
    · exact (QG.Scalar.Binding.PrivateBinding.low T v).1
    · rfl
    · rfl
    · rfl
  · change FieldCutEscape (base c) (QG.Scalar.Binding.PrivateBinding.bind T).map
    exact FieldCutEscape.of_displacement
      (FieldCutAction.physicalBinding T.fixed T.symmetries T.headApart)

end QG.Scalar.Laboratory
