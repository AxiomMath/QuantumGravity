import QG.Scalar.Fields.Newton.Cubic.NewtonArcTurns
import QG.Scalar.Laboratory.Newton.Shear.NewtonOrderProfiles

/-! The physical two-colour solution at the common input and output
weight of the seven Newton experiments. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredNearby
open QG.Scalar.Laboratory (NewtonOrderProfiles)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Both pairs act at the same fixed high order. The neighbourhood
is chosen before tolerance, the incident label and the orientation. -/
theorem newton_order_profiles_high {n : ℕ} (c : Constants) (cube : WickVertexCubeFamily n) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {visible : ℕ} {η Ec δ a : ℝ}
      {Z : Choice c cube 25 η j₀ W} (Y : NewtonRows Z visible Ec δ a),
      0 < δ → 0 < a → ∀ rate, ∀ k ≥ 321, NewtonOrderProfiles c (Y.A true) W rate 320 k := by
  filter_upwards [newton_arc_turns_high c cube] with j₀ arcs
  intro W visible η Ec δ a Z Y hδ ha rate k hk z hz hp R hR
  have target : ∀ q ∈ ({z} : Set Amp), X 2 q ∧ 0 < normAmp q := by
    rintro q (rfl : q = _)
    exact ⟨hz,hp⟩
  obtain ⟨ρ,hρ,C,hC,run⟩ := arcs Y hδ ha target
    (isCompact_singleton.image_of_continuousOn (continuousOn_singleton _ _)) hR
    (show 160 ≤ (160:ℕ) from le_rfl) hk
  refine ⟨ρ,hρ,fun ε hε => ⟨C,hC,?_⟩⟩
  filter_upwards [run ε hε] with L solve x hx hw hN hNear reverse
  exact solve hx hw hN ⟨z,mem_singleton _,hNear⟩ reverse rate

/-- The order needed by the momentum column alone. -/
theorem newton_order_profiles {n : ℕ} (c : Constants) (cube : WickVertexCubeFamily n) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {visible : ℕ} {η Ec δ a : ℝ}
      {Z : Choice c cube 25 η j₀ W} (Y : NewtonRows Z visible Ec δ a),
      0 < δ → 0 < a → ∀ rate, NewtonOrderProfiles c (Y.A true) W rate 320 321 := by
  filter_upwards [newton_order_profiles_high c cube] with j₀ supply
  intro W visible η Ec δ a Z Y hδ ha rate
  exact supply Y hδ ha rate 321 le_rfl

end QG.Scalar.Fields
