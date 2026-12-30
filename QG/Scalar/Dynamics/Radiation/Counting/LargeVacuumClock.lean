import QG.Scalar.Dynamics.Radiation.Profiles.BroadFitted
import QG.Scalar.Dynamics.Radiation.Counting.LargeFittedCharge
import QG.Scalar.Dynamics.Radiation.Counting.LargeVacuumFitted

/-! The divergent-count vacuum law from an abstract fitted clock. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Approximation Fields

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- The inverse-subpower branch only requires a fitted comparison
along a further subsequence of a positive clock. -/
def PositiveClockPaths {c : Constants} {X : Realized c}
    (W : Canonical.RadialDelay.Windows) (e : Canonical.Background X)
    (f : Factors X) (T : Sectors X.H) : Prop :=
  ∀ {d r}, closing c d → Canonical.ReturnWave e d r → ∀ {L b}, SmallSignal L b →
    Tendsto (countScale L b) atTop atTop → subpower atTop L (fun n => |b n|⁻¹) 0 →
    (∃ ε > (0:ℝ), ∀ᶠ n in atTop, ε ≤ (b n)^2 * (1+(W.stage ((L n)^5):ℝ))) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      BroadFittedPath e f T (lateShear c) d (L ∘ φ) (b ∘ φ)

private theorem positive_path_on_subsequence {c : Constants} {X : Realized c}
    {W : Canonical.RadialDelay.Windows} {e : Canonical.Background X}
    {f : Factors X} {T : Sectors X.H} {d : History} {r : Amp}
    (closed : closing c d) (hReturn : Canonical.ReturnWave e d r)
    {L b : ℕ → ℝ} (hs : SmallSignal L b) (ht : Tendsto (countScale L b) atTop atTop)
    (regime : Tendsto (fun n => (b n)^2 * (1+(W.stage ((L n)^5):ℝ))) atTop (𝓝 0) ∨
      PositiveClockPaths W e f T) (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
    (hb : subpower atTop (L ∘ ψ) (fun n => |b (ψ n)|⁻¹) 0)
    (lower : ∃ ε > (0:ℝ), ∀ᶠ n in atTop,
      ε ≤ (b (ψ n))^2 * (1+(W.stage ((L (ψ n))^5):ℝ))) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧
      BroadFittedPath e f T (lateShear c) d (L ∘ ψ ∘ χ) (b ∘ ψ ∘ χ) := by
  have hTop := hψ.tendsto_atTop
  rcases regime with hZero | far
  · obtain ⟨ε,hε,hLower⟩ := lower
    have hZero' : Tendsto (fun n => (b (ψ n))^2 * (1+(W.stage ((L (ψ n))^5):ℝ)))
        atTop (𝓝 0) := hZero.comp hTop
    have hUpper : ∀ᶠ n in atTop, (b (ψ n))^2 * (1+(W.stage ((L (ψ n))^5):ℝ)) < ε :=
      (tendsto_order.mp hZero').2 ε hε
    obtain ⟨n,hn,hn'⟩ := (hLower.and hUpper).exists
    exact (not_lt_of_ge hn hn').elim
  have hs' : SmallSignal (L ∘ ψ) (b ∘ ψ) :=
    ⟨hs.1.comp hTop,hs.2.comp hTop⟩
  have hCount : countScale (L ∘ ψ) (b ∘ ψ) = countScale L b ∘ ψ := rfl
  have ht' : Tendsto (countScale (L ∘ ψ) (b ∘ ψ)) atTop atTop := by
    rw [hCount]
    exact ht.comp hTop
  obtain ⟨χ,hχ,hPath⟩ := far (d := d) (r := r) closed hReturn
    (L := L ∘ ψ) (b := b ∘ ψ) hs' ht' hb lower
  rw [Function.comp_assoc L ψ χ, Function.comp_assoc b ψ χ] at hPath
  exact ⟨χ,hχ,hPath⟩

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {d : History} {r : Amp} {L b : ℕ → ℝ}

/-- Extract the moment comparison at the signed clock crossings and pass
the divergent-count vacuum law to the original sequence. -/
theorem vacuumMany_of_clock (w : Field x) (f : Factors x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (hf : Assigned x f) (hFactors : Canonical.FactorBounds f)
    (hd : closing c d) (hr : Canonical.ReturnWave e d r)
    (hs : SmallSignal L b) (ht : Tendsto (countScale L b) atTop atTop)
    {W : Canonical.RadialDelay.Windows}
    (regime : Tendsto (fun n => (b n)^2 * (1+(W.stage ((L n)^5):ℝ))) atTop (𝓝 0) ∨
      PositiveClockPaths W e f S)
    (prices :
      (∀ φ : ℕ → ℕ, StrictMono φ → subpower atTop (L ∘ φ) (fun n => |b (φ n)|⁻¹) 0 →
        (∃ ε > (0:ℝ), ∀ᶠ n in atTop,
          ε ≤ (b (φ n))^2 * (1+(W.stage ((L (φ n))^5):ℝ))) →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
          BroadFittedPath e f S (lateShear c) d (L ∘ φ ∘ ψ) (b ∘ φ ∘ ψ)) →
      ∀ {P : ℕ → Prop}, (∃ᶠ n in atTop, P n) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n, P (φ n)) ∧ ∃ y grad fit,
          FittedEndpoint e d (L ∘ φ) (b ∘ φ) y grad fit ∧
          FittedChargePrices w f S d (L ∘ φ) (b ∘ φ) y grad fit ∧
          FittedMomentPrices w f S d (L ∘ φ) (b ∘ φ) y grad fit) :
    VacuumMany w d r L b := by
  refine vacuumMany_of_fitted w f A S B hx hF hf hFactors hd hr hs ht ?_
  intro P hP
  have paths := positive_path_on_subsequence hd hr hs ht regime
  obtain ⟨φ,hφ,hit,y,grad,fit,hEnd,_,hMoments⟩ := prices paths hP
  exact ⟨φ,hφ,hit,y,grad,fit,hEnd,hMoments⟩

end QG.Scalar.Dynamics.Radiation
