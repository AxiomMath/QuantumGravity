import QG.Scalar.Laboratory.Newton.Probes.NewtonHitCommon
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitDistance
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitDressed
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitMasks

/-! Simultaneous position accuracy on the two energy placements, their local rows and their
visible subtractions. `sp:II:dy:two-tests` and `sp:II:dy:subtract`. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Bump)
open QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {c : Constants} {visible j n : ℕ} {K : ℕ → ℕ → Op completedHilbert}

private theorem hit_columns_near {ι : Type} (g : Bump) {V : Set Space3}
    (hV : V ⊆ nearBand c j) (hn : n ≤ ⌊(r j)^5⌋₊) {X : ι → Op completedHilbert}
    (hX : NewtonHitColumns V n 15 X) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ u : ℝ in atTop, ∀ i, ‖(1 - nearbyLift c (nearBand_measurable c j) g u) * X i‖ ≤ δ := by
  obtain ⟨B,hB,bound⟩ := hX.bounded
  exact newton_hit_distance c g hV hn hX.uniform hB bound hX.count hδ

/-- All energies which meet this dyad use the same nearby operator.
The two rows are evaluated separately on the same selected replacement. -/
def NewtonHitAccurate (c : Constants) (s : Schedule) (visible : ℕ) (stage : ℕ → ℕ)
    (K : ℕ → ℕ → Op completedHilbert) (D : NewtonLocalGroup c)
    (j n : ℕ) (R near : Op completedHilbert) (δ : ℝ) : Prop :=
  ∀ d : ℝ, d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d →
    ∀ b : Bool, let X := newtonHitPlacement c s j b d * (R * newtonHitQ n)
      ‖(1-near)*X‖ ≤ δ ∧ ‖(1-near)*(D.row n * X)‖ ≤ δ ∧
      ‖(1-near)*(newtonColourVisible c visible stage K d n * X)‖ ≤ δ

theorem newton_hit_accurate (g : Bump) (s : Schedule) (stage : ℕ → ℕ)
    {C : ℝ} (hidden : Hidden c visible K C)
    (acts : ∀ i ≥ visible, ∀ m, ActsOnHidden c (outerHiddenBand_measurable c i) m (K m i)) :
    ∀ᶠ j : ℕ in atTop, ∀ n : ℕ, 16 ≤ n → n+1 ≤ ⌊(r j)^5⌋₊ →
      ∀ (D : NewtonLocalGroup c) {V : Set Space3}, V ⊆ nearBand c j →
      NewtonHitContractions D V → ∀ R, NewtonHitSelected V 16 R → ∀ δ > (0 : ℝ),
      ∀ᶠ u : ℝ in atTop, NewtonHitAccurate c s visible stage K D j n R
        (nearbyLift c (nearBand_measurable c j) g u) δ := by
  filter_upwards [newton_hit_common c visible stage] with j common
  obtain ⟨I,hI,eq⟩ := common
  intro n hn hCap D V hV hD R hR δ hδ
  let T := visibleSum c visible stage K I n
  let X (b : Bool) (d : ℝ) := newtonHitPlacement c s j b d * (R * newtonHitQ n)
  have replace (b : Bool) (d : ℝ) (hd : d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d) :
      newtonColourVisible c visible stage K d n * X b d = T * X b d := by
    apply ContinuousLinearMap.ext
    intro v
    apply eq K n d hd (X b d v)
    let E : Spectrum completedHilbert := (base c).F.energy
    have hFix : E.P (newtonColourBand d 3) * newtonHitPlacement c s j b d =
        newtonHitPlacement c s j b d := (newton_hit_residual_placements c s j n d b).2.2
    exact DFunLike.congr_fun hFix ((R * newtonHitQ n) v)
  let near (u : ℝ) := nearbyLift c (nearBand_measurable c j) g u
  have all : ∀ᶠ u : ℝ in atTop, ∀ b d,
      ‖(1-near u)*X b d‖ ≤ δ ∧ ‖(1-near u)*(D.row n * X b d)‖ ≤ δ ∧
        ‖(1-near u)*(T * X b d)‖ ≤ δ := by
    apply eventually_all.mpr
    intro b
    have hX : NewtonHitColumns V n (15+1) (X b) := hR.placement c s j n b
    have hF := hX.row hD (by omega)
    have hT := hX.lower.dressed stage hidden acts hV I hI
    filter_upwards [hit_columns_near g hV (Nat.le_of_succ_le hCap) hX.lower hδ,
      hit_columns_near g hV hCap hF hδ, hit_columns_near g hV hCap hT hδ] with u hx hf ht d
    exact ⟨hx d,hf d,ht d⟩
  filter_upwards [all] with u hu d hd b
  change ‖(1-near u)*X b d‖ ≤ δ ∧ ‖(1-near u)*(D.row n * X b d)‖ ≤ δ ∧
    ‖(1-near u)*(newtonColourVisible c visible stage K d n * X b d)‖ ≤ δ
  rw [replace b d hd]
  exact hu b d

end QG.Scalar.Laboratory
