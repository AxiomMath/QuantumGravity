import QG.Scalar.Fields.Newton.Cubic.NewtonArcTurns
import QG.Scalar.Laboratory.Newton.Shear.NewtonProfileOpening

/-! Use the actual two turns at the momentum opening and on both
sides of the signed flight. The order at entry is retained at exit. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredNearby
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost NewtonProfileArcs NewtonMomentumProfiles NewtonColourPair
  newton_lower_label newton_arc_triangle)
open QG.Scalar.Geometry (xNorm_zero)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

/-- The two actual masked colour equations at every small nonzero
momentum pulse. The order is fixed before the tolerance. -/
theorem newton_momentum_profiles {n : ℕ} (c : Constants) (cube : WickVertexCubeFamily n) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {visible : ℕ} {η Ec δ a : ℝ}
      {Z : Choice c cube 25 η j₀ W} (Y : NewtonRows Z visible Ec δ a),
      0 < δ → 0 < a → ∀ rate, NewtonMomentumProfiles c (Y.A true) W rate := by
  filter_upwards [newton_arc_turns c cube] with j₀ arcs
  intro W visible η Ec δ a Z Y hδ ha rate p _ hp
  filter_upwards [newton_momentum_small c zero_lt_one hp] with α small
  let pulse := α • momentumPulse p
  let x := amplitude c.hbar pulse
  let q := energyData c pulse
  let R := normAmp (weightAmp (labelWeight 321) x) + 1
  have hR : 0 < R := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos
  have target (y : Amp) (hy : y ∈ ({q} : Set Amp)) : X 2 y ∧ 0 < normAmp y := by
    rw [mem_singleton_iff.mp hy]
    exact ⟨Canonical.CarrierLabels.smoothLabels c pulse 2,small.2.2.1⟩
  obtain ⟨ρ,hρ,M,hM,run⟩ := arcs Y hδ ha target
    (isCompact_singleton.image_of_continuousOn (continuousOn_singleton _ _)) hR
    (show 160 ≤ (160:ℕ) from le_rfl)
  have initial : xNorm 2 (toEnergy c x - q) ≤ ρ := by
    change xNorm 2 (q-q) ≤ ρ
    rw [sub_self,xNorm_zero]
    exact hρ.le
  refine ⟨320,le_rfl,fun ε hε => ⟨M,hM,?_⟩⟩
  filter_upwards [run ε hε] with L get
  obtain ⟨y,pair,_⟩ := get (amplitude_valid c.quantum pulse)
    (fun k => weighted_amplitude_valid k c.quantum pulse) (le_add_of_nonneg_right zero_le_one)
    ⟨q,mem_singleton _,initial⟩ false rate
  exact ⟨y,pair⟩

/-- The installed pair, uniformly on a compact family of nonzero
references. The label bound R+2 is fixed before the accuracy, so it
can be used at the entrance to the middle flight or the inverse shear. -/
theorem newton_arc_pair {n : ℕ} (c : Constants) (cube : WickVertexCubeFamily n) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {visible : ℕ} {η Ec δ a : ℝ}
      {Z : Choice c cube 25 η j₀ W} (Y : NewtonRows Z visible Ec δ a),
      0 < δ → 0 < a →
    ∀ {s : Schedule} {stage : ℕ → ℕ} {near : ℕ → Op completedHilbert}
      {E : QG.Scalar.Integration.ScheduleInputs} {cost rate : ℕ → ℝ} {first : ℕ},
      NewtonProfileArcs c s visible stage Y.K (Y.A true) near →
      WindowTests E (newtonWindowCost cost rate) W first →
    ∀ {P : Set Amp}, (∀ q ∈ P, X 2 q ∧ 0 < normAmp q) → IsCompact (ampLp '' P) →
    ∀ {R : ℝ}, 0 < R → ∀ {m : ℕ}, 160 ≤ m → ∀ ε > (0:ℝ),
      ∃ ρ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ q ∈ P, ∀ {x : Amp},
        Amplitude x → (∀ k, Amplitude (weightAmp (labelWeight k) x)) →
        normAmp (weightAmp (labelWeight (m+m+1)) x) ≤ R → xNorm 2 (toEnergy c x - q) ≤ ρ →
        ∀ reverse, ∃ y : Amp, Amplitude y ∧ (∀ k, Amplitude (weightAmp (labelWeight k) y)) ∧
          normAmp (weightAmp (labelWeight (m+m+1)) y) ≤ R+2 ∧ xNorm 2 (toEnergy c y - q) ≤ ε ∧
          ∀ {A : ℝ}, 0 ≤ A → A * L^(1/64:ℝ) ≤ L^(1/4:ℝ) →
            NewtonColourPair c s visible stage Y.K (Y.A true) near reverse 0 L ((m+m:ℕ):ℝ)
              A (A*L^(1/64:ℝ)) x y := by
  filter_upwards [newton_arc_turns c cube] with j₀ turns
  intro W visible η Ec δ a Z Y hδ ha s stage near E cost rate first arcs windows P hP hc R hR m hm ε hε
  obtain ⟨b,hb,M,hM,solve⟩ := turns Y hδ ha hP hc hR hm
  obtain ⟨r,hr,pair⟩ := arcs.turns windows hP hc hR
  obtain ⟨κ,hκ,applyPair⟩ := pair (ε/2) (half_pos hε)
  refine ⟨min b (min r (ε/2)),lt_min hb (lt_min hr (half_pos hε)),?_⟩
  filter_upwards [solve κ hκ,applyPair hM] with L run ready q hq x hx hw hN hNear reverse
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hNear
  obtain ⟨y,result,bound⟩ := run hx hw hN ⟨q,hq,h₁⟩ reverse rate
  have h70 := (newton_lower_label (by omega : 70 ≤ m+m+1) hx (hw _)).2.trans hN
  have hp : 46 ≤ ((m+m:ℕ):ℝ) := by exact_mod_cast (show 46 ≤ m+m by omega)
  obtain ⟨hy,hyW,hX,hY,dist,_,use⟩ :=
    ready hp h70 ⟨q,hq,h₂.trans (min_le_left _ _)⟩ result
  refine ⟨y,hy,hyW,bound,?_,fun hA budget => use hA le_rfl budget⟩
  exact (newton_arc_triangle hY hX (hP q hq).1).trans
    ((add_le_add dist (h₂.trans (min_le_right _ _))).trans_eq (add_halves _))

end QG.Scalar.Fields
