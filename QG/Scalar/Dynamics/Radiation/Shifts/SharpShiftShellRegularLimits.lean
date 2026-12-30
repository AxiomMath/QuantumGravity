import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellOuterCompose
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellHardColour
import QG.Scalar.Integration.Splitting.RegisteredSplittingSelection

/-! Both physical colour steps on the literal witnesses of a registered rotation. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private impulse_housing_eq from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalSpin
open private splitting_timeOne_inverse from QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs

def ShiftRegularFillingPropagation (c : Constants) (H : ℝ)
    (U : Unitary completedHilbert completedHilbert) : Prop :=
  ∀ {C ρ θ θ' α β η : ℝ},
    1 ≤ C → 0 ≤ ρ → ρ < θ/10 → 0 < θ → θ < θ' → θ' < 1/10000 →
    24/100 ≤ α → α+η ≤ 247/1000 → 143/1000 ≤ β-η → β ≤ 15/100 → 0 < η →
    ∃ C' ≥ C, ∀ {N : ℝ}, 0 ≤ N → ∃ K ≥ (0 : ℝ), ∀ᶠ d : ℝ in atTop, ∀ sign : Bool,
      ShiftOuterStep c H (if sign then U else U.symm) (K*d^(-N))
        (ShiftOuterFilling c C C d ρ θ' α β)
        (ShiftOuterFilling c C' C' d ρ θ (α+η) (β-η))

theorem ShiftRegularFillingPropagation.threshold {c : Constants} {H H' : ℝ}
    {U : Unitary completedHilbert completedHilbert}
    (h : ShiftRegularFillingPropagation c H U) (hH : H ≤ H') :
    ShiftRegularFillingPropagation c H' U := by
  intro C ρ θ θ' α β η hC hρ hρθ hθ hGap hθ' hα₁ hα₂ hβ₁ hβ₂ hη
  obtain ⟨C', hC', hw⟩ := h hC hρ hρθ hθ hGap hθ' hα₁ hα₂ hβ₁ hβ₂ hη
  refine ⟨C', hC', ?_⟩
  intro N hN
  obtain ⟨K, hK, hb⟩ := hw hN
  exact ⟨K, hK, hb.mono fun _ hd sign => (hd sign).threshold hH⟩

theorem sharp_shift_shell_inner_colour {c : Constants} {N j₀ : ℕ} {ε : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} (Z : Choice c cube 25 ε j₀ W) {H : ℝ}
    (hH : c.length*(6/(2 : ℝ)^Z.window.d) ≤ H) :
    ∃ V : Fin 2 → ℝ → Unitary completedHilbert completedHilbert,
      Z.inner.map = (V 0 1).trans (V 1 1) ∧
      ∀ i : Fin 2, ShiftRegularFillingPropagation c H (V i 1) ∧ ShiftOuterHardPropagation c H (V i 1) := by
  obtain ⟨U, Y, V, hU, hY, hV, hRotation⟩ := Z.rotation
  have hHousing : housingSectors (base c) = completedSectors :=
    impulse_housing_eq (base c) completedSectors rfl
  have hcap (j : ℕ) :
      Z.window.cap j ≤ 2*⌊((2 : ℝ)^(Z.window.d+j))^2*(Z.window.J j)^(-1/8 : ℝ)⌋₊ := by
    exact le_of_eq (Z.scheduled.cap j)
  have hInv (i : Fin 2) :=
    splitting_timeOne_inverse cube (ramp c) (profile_spec c).1 (profile_edges c).1 (profile_edges c).2
      Z.window Z.start completedSectors i (U i) (Y i) (V i) (hU i) (hY i) (hV i)
  have hFill := @sharp_shift_shell_first_colour_of_limits c (base c) N cube (ramp c) (profile c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 Z.window Z.start hcap U Y V
    (by
      intro i j n u v
      rw [hHousing]
      exact hU i j n u v)
    (by
      intro i M t v
      dsimp only
      rw [hHousing]
      exact hY i M t v) (fun i v => hV i v)
  have hHard := @sharp_shift_shell_hard_colour_of_limits c (base c) N cube (ramp c) (profile c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 Z.window Z.start hcap U Y V
    (by
      intro i j n u v
      rw [hHousing]
      exact hU i j n u v)
    (by
      intro i M t v
      dsimp only
      rw [hHousing]
      exact hY i M t v) (fun i v => hV i v)
  refine ⟨V, hRotation, fun i => ⟨?_, ?_⟩⟩
  · intro C ρ θ θ' α β η hC hρ hρθ hθ hGap hθ' hα₁ hα₂ hβ₁ hβ₂ hη
    obtain ⟨C', hC', h⟩ := hFill hC hρ hρθ hθ hGap hθ'
      (show α < 1 by linarith) (show β ≤ α by linarith) hη
      (show 14/100 ≤ β-η by linarith)
    refine ⟨C', hC', ?_⟩
    intro N hN
    obtain ⟨K, hK, h⟩ := h N
    refine ⟨K, hK, h.mono fun d hd sign v hv => ?_⟩
    let t : ℝ := if sign then 1 else -1
    have ht : t = 1 ∨ t = -1 := by cases sign <;> simp [t]
    obtain ⟨y, hn, he, hy, hTT⟩ := hd i t ht v hv
    let y' : completedHilbert.E := y
    refine ⟨y', hn, ?_, hy, fun hI hSub p => hTT hI (fun _ he => hH.trans_lt (hSub he)) p⟩
    cases sign
    · change ‖(V i 1).symm v-y'‖ ≤ _
      rw [hInv i]
      exact he
    · exact he
  · intro C C₀ θ θ' N hC hC₀ hθ hGap hθ' hN
    obtain ⟨K, hK, h⟩ := hHard (C' := C) hC₀ hθ hGap hθ' hN
    refine ⟨K, hK, h.mono fun d hd sign v hv => ?_⟩
    let t : ℝ := if sign then 1 else -1
    have ht : t = 1 ∨ t = -1 := by cases sign <;> simp [t]
    obtain ⟨y, hn, he, hy, hTT⟩ := hd i t ht v hv
    let y' : completedHilbert.E := y
    refine ⟨y', hn, ?_, hy, fun hI hSub p => hTT hI (fun _ he => hH.trans_lt (hSub he)) p⟩
    cases sign
    · change ‖(V i 1).symm v-y'‖ ≤ _
      rw [hInv i]
      exact he
    · exact he

end QG.Scalar.Dynamics.Radiation
