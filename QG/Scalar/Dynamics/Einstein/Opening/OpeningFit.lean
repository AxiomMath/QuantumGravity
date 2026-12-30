import QG.Scalar.Dynamics.Einstein.Opening.OpeningSoft
import QG.Scalar.Dynamics.Einstein.Opening.BroadParticle
import QG.Scalar.Dynamics.Einstein.Opening.RelativeRay
import QG.Scalar.Dynamics.Einstein.Opening.OpeningPlacement

/-! Strength-relative motion of the opening charges above the tiny
regime. The two clock comparisons are made on the same launch. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Boson Witness Fields QG.Approximation QG.Geometry

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c}

/-- The large branch uses only the unit-strength particle price on the
unplaced column and the classical differential of the fitted energy. -/
def OpeningBroad (e : Canonical.Background x) (F : Factors x) (S : Sectors x.H)
    (win : Canonical.RadialDelay.Windows) (L b : ℕ → ℝ) (u : ℕ → Label) (v : ℕ → x.H.E) : Prop :=
  ∀ ρ > (0 : ℝ), ∃ (p grad : ℕ → Amp) (a : ℕ → ℝ → ℝ) (A : ℕ → ℝ), subpower atTop L A 0 ∧
    (∀ᶠ k in atTop, openingRadius win ρ (L k) < b k →
      ParticleColumn F S (L k) 1 (p k) (grad k) (a k (b k)) (v k) (A k)) ∧
    ∀ δ > (0 : ℝ), ∀ᶠ k in atTop, openingRadius win ρ (L k) < b k →
      a k 0 = 0 ∧ ∀ t ∈ Icc (0 : ℝ) (b k), ∃ d, HasDerivAt (a k) d t ∧
        |d - 2 * (pairAmp (e.grad (t • energyData c (u k))) (energyData c (u k))).re| ≤ δ * b k

def OpeningFit (w : Field x) (e : Canonical.Background x) (F : Factors x) (S : Sectors x.H)
    (win : Canonical.RadialDelay.Windows) : Prop :=
  ∀ (m : ℕ) (z : Fin m → Label) (L b : ℕ → ℝ) (u : ℕ → Label),
    Tendsto L atTop atTop → (∀ k, 0 < L k) → Tendsto b atTop (𝓝 0) →
    (∀ k, u k ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u k) = 1 ∧
      0 < b k ∧ smallData x.Q.cutoff.chart.radius (b k • u k)) →
    let v (k : ℕ) := unplacedFrame w F (L k) (energyData c (b k • u k)) x.o
    OpeningSoft F S win L b u v ∧ OpeningBroad e F S win L b u v

variable {r₀ cap horizon : ℝ}
    (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

local notation "X₀" => D.final F p o
local notation "W" => D.field F p o
local notation "E" => D.background F p o

set_option backward.isDefEq.respectTransparency false in
/-- Varying strengths may alternate between the two comparison
intervals. The subpower price and the scalar accuracy are simultaneous. -/
theorem opening_particle_fit {win : Canonical.RadialDelay.Windows}
    (hRadial : SoftParticlePrice (D.factors F p o) completedSectors win.stage)
    (h : OpeningFit W E (D.factors F p o) completedSectors win)
    {n : ℕ} (z : Fin n → Label) (L b : ℕ → ℝ) (u : ℕ → Label)
    (hL : Tendsto L atTop atTop) (hp : ∀ k, 0 < L k) (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ k, u k ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u k) = 1 ∧
      0 < b k ∧ smallData D.s (b k • u k)) :
    let v (k : ℕ) := unplacedFrame W (D.factors F p o) (L k) (energyData c (b k • u k)) (X₀).o
    ∃ (y grad : ℕ → Amp) (a A : ℕ → ℝ), subpower atTop L A 0 ∧
      (∀ᶠ k in atTop, (L k)⁻¹ ≤ b k →
        ParticleColumn (D.factors F p o) completedSectors (L k) (b k) (y k) (grad k) (a k)
          (v k) (A k)) ∧
      ∀ δ > (0 : ℝ), ∀ᶠ k in atTop,
        |a k - (X₀).Q.cutoff.chart.energy (b k • u k)| ≤ δ * (b k)^2 := by
  intro v
  obtain ⟨hs,hw⟩ := h n z L b u hL hp hb hu
  obtain ⟨ρ,y,A,hρ,hA,hSmall,hScalar⟩ := OpeningSoft.price z hL hb
    (fun k => ⟨(hu k).1,(hu k).2.1,(hu k).2.2.1⟩) hs hRadial
  obtain ⟨y',grad',a',B,hB,hParticle,hDeriv⟩ := hw ρ hρ
  let r (k : ℕ) := openingRadius win ρ (L k)
  obtain ⟨C,hC,hLarge⟩ := particle_broad (D.factors F p o) completedSectors
    (r := r) (u := v) (a := fun k => a' k (b k)) hL hb
    (.of_forall fun k => opening_radius_pos win hρ (L k)) (opening_radius_slow win hρ hL) hB hParticle
  refine ⟨fun k => if b k ≤ r k then y k else y' k,
    fun k => if b k ≤ r k then y k else grad' k,
    fun k => if b k ≤ r k then normAmp (y k)^2 else a' k (b k),
    fun k => if b k ≤ r k then A k else C k,?_,?_,?_⟩
  · intro ξ hξ
    filter_upwards [hA ξ hξ,hC ξ hξ] with k ha hc
    split <;> assumption
  · filter_upwards [hSmall,hLarge] with k hs hl hFloor
    by_cases hk : b k ≤ r k
    · simpa only [ite_eq_left hk] using hs hFloor hk
    · simpa only [ite_eq_right hk] using hl (lt_of_not_ge hk)
  · intro δ hδ
    filter_upwards [hScalar δ hδ,hDeriv δ hδ] with k hs hd
    by_cases hk : b k ≤ r k
    · rw [ite_eq_left hk]
      exact hs
    rw [ite_eq_right hk]
    obtain ⟨hZero,hRay⟩ := hd (lt_of_not_ge hk)
    have hData := (hu k).2.2.2
    exact relative_fit_on_ray (x := X₀) E (u k) (hu k).2.2.1 hδ.le hData
      (D.entrance _ hData).2.2.1 (a' k) hZero hRay

end QG.Scalar.Dynamics.Einstein
