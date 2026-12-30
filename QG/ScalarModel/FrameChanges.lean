import QG.ScalarModel.AdaptiveRead

/-! Volume V · Composition on marked records, charge and time direction, including supplied
clocks and arbitrary reference. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace Transport

variable {H K : Hilbert} {c : Constants}
  {S Y : Type} [MeasurableSpace S] [MeasurableSpace Y]
  [StandardBorelSpace S] [StandardBorelSpace Y]

def marked (U : Unitary H H) (V : Unitary K K) (f : S ≃ᵐ S) (g : Y ≃ᵐ Y)
    (I J : Instrument H K S Y) :=
  ∀ s D, MeasurableSet D →
    let M := I.event s (g ⁻¹' D)
    let N := J.event (f s) D
    (∀ B, N.pull B = pulled U V M.pull B) ∧
    ∀ ρ σ, push U ρ σ → N.probability σ = M.probability ρ ∧
      ∀ τ, M.conditionalState ρ τ → ∃ υ, push V τ υ ∧ N.conditionalState σ υ

def movesRecords (U : Unitary H H) :=
  ∀ (K : Hilbert) (S Y : Type) [MeasurableSpace S] [MeasurableSpace Y]
    [StandardBorelSpace S] [StandardBorelSpace Y]
    (V : Unitary K K) (f : S ≃ᵐ S) (g : Y ≃ᵐ Y) (I : Instrument H K S Y),
    ∃ J, marked U V f g I J ∧
      ∀ U' V' f' g' L, marked U' V' f' g' J L →
        marked (U.trans U') (V.trans V') (f.trans f') (g.trans g') I L

def signedPrice (ρ : State H) (A : Spectrum H) :=
  ∑' j, ∫ e, e ∂A.law (ρ.vec j)

def absoluteMoment (ρ : State H) (A : Spectrum H) :=
  ∑' j, ∫⁻ e, ENNReal.ofReal |e| ∂A.law (ρ.vec j)

/-- The Hamiltonian is already expressed in the selected time direction.
Hold the state at its reached value when differentiating the source. -/
def workDensity (A : ℝ → Spectrum H) (ρ : ℝ → State H) (t : ℝ) :=
  |deriv (fun r => signedPrice (ρ t) (A r)) t|

def movesPrices (U : Unitary H H) :=
  ∀ A : ℝ → Spectrum H, ∃ B : ℝ → Spectrum H,
    (∀ t, transportedPrice U (A t) (B t) ∧
      ∀ u v r, (A t).form u v r ↔ (B t).form (U u) (U v) r) ∧
    ∀ ρ σ : ℝ → State H, (∀ t, push U (ρ t) (σ t)) →
      (∀ s t, absoluteMoment (ρ s) (A t) = absoluteMoment (σ s) (B t) ∧
        (absoluteMoment (ρ s) (A t) ≠ ⊤ → signedPrice (ρ s) (A t) = signedPrice (σ s) (B t))) ∧
      ((∀ t, ∀ᶠ r in 𝓝 t, absoluteMoment (ρ t) (A r) ≠ ⊤) →
        workDensity A ρ = workDensity B σ)

def carries (U : Unitary H H) :=
  movesRecords U ∧ movesPrices U ∧
  ∀ (R K : Hilbert) (J : Split H R K) (V : Unitary R R),
    ∃ W : Unitary K K, (∀ v z, W (J.pair v z) = J.pair (U v) (V z)) ∧
      movesRecords W ∧ movesPrices W

def continuousEnd (x : Realized c) :=
  ∀ (u : ℕ → Four) (g : ℕ → Lorentz) (a : Four) (b : Lorentz),
    Tendsto u atTop (𝓝 a) → (∀ p, Tendsto (fun n => (g n).L p) atTop (𝓝 (b.L p))) →
    ∀ v, Tendsto (fun n => endMove x (u n) (g n) v) atTop (𝓝 (endMove x a b v))

def transported (x : Realized c) :=
  continuousEnd x ∧ (∀ a g, carries (endMove x a g)) ∧
  carries (LinearIsometryEquiv.refl ℂ x.H.E : Unitary x.H x.H)

theorem recordLaw {U : Unitary H H} {V : Unitary K K} {f : S ≃ᵐ S} {g : Y ≃ᵐ Y}
    {I J : Instrument H K S Y} (h : marked U V f g I J)
    {ρ σ} (a : push U ρ σ) (s : S) {D} (hd : MeasurableSet D) :
    (J.event (f s) D).probability σ = (I.event s (g ⁻¹' D)).probability ρ :=
  ((h s D hd).2 ρ σ a).1

end Transport

end QG.ScalarModel
