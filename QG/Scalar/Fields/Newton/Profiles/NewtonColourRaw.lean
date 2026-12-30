import QG.Scalar.Fields.Newton.Profiles.NewtonColourGlobalPrice
import QG.Scalar.Fields.Newton.Profiles.NewtonColourMiddleTransfer
import QG.Scalar.Fields.Newton.Profiles.NewtonColourRaySum
import QG.Scalar.Integration.Splitting.RegisteredConversionStarts

/-! The common, local and global fields on the selected trial windows. -/

noncomputable section

open Filter Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

variable {N : ℕ} {c : Constants} {cube : WickVertexCubeFamily N} {W : Windows}
    {w : SplittingWindows N c}

private theorem raw_at_start {δ a Ec : ℝ} {B : ℕ → ℕ → Op completedHilbert}
    {U : ℝ → ℕ → Op completedHilbert}
    (hU : NewtonColourWindows cube (ramp c) (profile c) w U)
    (hProfile : NewtonColourProfiles w W Ec δ a B)
    (hB : ∀ j i, NewtonColourMask c (B j i)) (hδ : 0 < δ) (ha : 0 < a)
    (visible first : ℕ) (stage : ℕ → ℕ)
    (hFirst : visible + 7 ≤ first)
    (hSelect : ∀ j ≥ first, ∀ v : completedHilbert.E,
      let z := QG.Scalar.Integration.RegisteredSubtraction.middle c visible stage j v
      ∑ t ∈ Finset.Icc (j - 7) (j + 4),
        outerVisibleCarrierProjection completedSectors c visible t stage z = z)
    (b : Bool) (K A G : ℕ → ℕ → Op completedHilbert)
    (hK : ∀ j, NewtonColourAt w U (fun _ => 1) (newtonHiddenKeep w.d b j) (fun n => K n j))
    (hA : ∀ j, NewtonColourAt w U (fun _ => 1) (newtonRawKeep w.d b j) (fun n => A n j))
    (hG : ∀ j, NewtonColourAt w U (B j) (newtonRawKeep w.d b j) (fun n => G n j)) :
    Raw c visible first stage K A 1 ∧ Raw c visible first stage K G 1 := by
  have diff (j : ℕ) (hj : first ≤ j) :=
    hU.local_middle visible stage j (hFirst.trans hj) (hSelect j hj) b K A
      (fun t _ => hK t) (hA j)
  refine ⟨⟨fun j _ => (hA j).symmetric, fun j _ => (hA j).step, fun j _ => (hA j).motion, ?_⟩,
    ⟨fun j _ => (hG j).symmetric, fun j _ => (hG j).step, fun j _ => (hG j).motion, ?_⟩⟩
  · intro j hj
    obtain ⟨X,hX⟩ := diff j hj
    refine ⟨‖X‖,norm_nonneg _,?_⟩
    intro n v hv
    rw [hX n v hv]
    exact X.le_opNorm v
  · intro j hj
    obtain ⟨X,hX⟩ := diff j hj
    obtain ⟨L,hL,hDiff⟩ := hU.global_change hProfile hB hδ ha j _ (hA j) (hG j)
    exact ⟨L+‖X‖,add_nonneg hL (norm_nonneg _),
      newton_colour_middle_transfer c visible stage j K A G X hX hL hDiff⟩

/-- Fix the visible floor before the carrier threshold and the trial stage
floor before the choice of windows. The very same series give the clipped
ray sum on the local side and the occupation-masked rows on the global
side. Both have count price one and use a common hidden subtraction. -/
theorem newton_colour_choice (c : Constants) (cube : WickVertexCubeFamily N) :
    ∀ᶠ visible : ℕ in atTop, ∀ᶠ j₀ : ℕ in atTop,
    ∀ {q : ℕ} {ε : ℝ} {W : Windows}, (∀ R, W.stage (2 * R) ≤ W.stage R + 1) →
    ∀ (Z : Choice c cube q ε j₀ W) (Ec : ℝ) {δ a : ℝ}, 0 < δ → 0 < a →
    ∃ (U : ℝ → ℕ → Op completedHilbert) (B : ℕ → ℕ → Op completedHilbert)
      (K : Bool → ℕ → ℕ → Op completedHilbert)
      (H : Bool → Bool → ℕ → ℕ → Op completedHilbert),
      NewtonColourWindows cube (ramp c) (profile c) Z.window U ∧
      (∀ j i, NewtonColourMask c (B j i)) ∧ NewtonColourProfiles Z.window W Ec δ a B ∧
      (∀ b j, NewtonColourAt Z.window U (fun _ => 1) (newtonHiddenKeep Z.window.d b j)
        (fun n => K b n j)) ∧
      (∀ b j, NewtonColourAt Z.window U (fun _ => 1) (newtonRawKeep Z.window.d b j)
        (fun n => H false b n j)) ∧
      (∀ b j, NewtonColourAt Z.window U (B j) (newtonRawKeep Z.window.d b j)
        (fun n => H true b n j)) ∧
      QG.Scalar.Laboratory.NewtonRaySum Z (H false) ∧
      (∀ b, Hidden c visible (K b) 1) ∧
      (∀ b, NewtonColourClips c (K b)) ∧ (∀ t b, NewtonColourClips c (H t b)) ∧
      ∀ᶠ first : ℕ in atTop, ∀ t b,
        Raw c visible first (fun j => W.stage (r j)) (K b) (H t b) 1 := by
  filter_upwards [newton_colour_hidden c] with visible hHidden
  have hρ := (profile_spec c).1
  obtain ⟨hρ₀,hρ₁⟩ := profile_edges c
  filter_upwards [newton_colour_family cube c (ramp c) hρ hρ₀ hρ₁] with j₀ hRows
  intro q ε W step Z Ec δ a hδ ha
  obtain ⟨U,hU⟩ := newton_colour_windows cube (ramp c) hρ hρ₀ hρ₁ Z.window
  obtain ⟨B,hB,hProfile⟩ := newton_colour_profiles Z.window W Ec δ a
  choose K A G hK hA hG hKC hAC hGC using hRows Z.scheduled Z.start hU B hB
  let H (t : Bool) := if t then G else A
  refine ⟨U,B,K,H,hU,hB,hProfile,hK,hA,hG,
    newton_colour_ray_sum Z hU A (.of_forall fun j b => hA b j),
    fun b => hHidden hU b (hK b),hKC,?_,?_⟩
  · rintro (_ | _)
    · exact hAC
    · exact hGC
  · filter_upwards [QG.Scalar.Integration.registeredConversionStarts c W step visible j₀,
      eventually_ge_atTop (visible+7)] with first starts hFirst
    intro t b
    have raw := raw_at_start hU hProfile hB hδ ha visible first (fun j => W.stage (r j))
      hFirst (fun j hj => (starts j hj).2.2.2.2) b (K b) (A b) (G b) (hK b) (hA b) (hG b)
    cases t
    · exact raw.1
    · exact raw.2

end QG.Scalar.Fields
