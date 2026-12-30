import QG.Cutoffs.ApplySeries
import QG.Cutoffs.Comparison
import QG.Geometry.Hamiltonian.Compatible

/-! Assemble the actual total jets and the graph of their sum. The
representation of each layer is free, so the coefficient estimate can
be checked after collecting monomials. -/

noncomputable section
namespace QG.Cutoffs
open ScalarModel Oscillator QG.Geometry

variable {c : Constants} {g s n : ℕ} {b : Series} {C : Chart c} {B : Resolution g s}

/-- Includes the higher terms of every earlier arity. -/
def restriction (C : Chart c) (b : Series) (B : Resolution g s) (d : ℕ) : SymbolPoly (g+s) :=
  homogeneous (fun y => b.germ C d (liftLabel B y)) d

variable {q : Approximation.Degrees}

def restricted (h : PriceTests q (restriction C b B)) : Expansion (g+s) where
  layer := restriction C b B
  degree _ _ ha := homogeneous_degree _ ha
  costs := h.summable

theorem restrictedJet (h : PriceTests q (restriction C b B))
    (hp : PlaneBounds C (liftLinear B)) (d : ℕ) :
    (restricted h).jet d = jetList C b B d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [jetList_succ hp, ← ih]
    rfl

theorem restrictedSpec (h : PriceTests q (restriction C b B))
    (hp : PlaneBounds C (liftLinear B)) (ha : AnalyticData C b B) (d : ℕ) :
    Jet C b B d ((restricted h).jet d) := by
  rw [restrictedJet h hp]
  exact jetList_spec ha d

variable {H : Hilbert} {hbar : ℝ}

def HermiteClosure (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    (L : CorePoly n →ₗ[ℂ] H.E) (T : PartialOp H) : Prop :=
  ∀ v w, Graph T v w ↔ (v,w) ∈ closure (Set.range fun p => (core hh U p, L p))

namespace Expansion

variable {r : Regulator c} {a : Site} (P : Expansion (a.g+a.s))
    (hj : ∀ d, Jet r.chart r.series (r.basis a) d (P.jet d))
    (hg : HermiteClosure c.quantum (r.coordinates a)
      (P.action c.quantum (r.coordinates a)) (r.law a none).raw)

include hj hg in
theorem entire : EntireSymbol r a P.series.sum :=
  ⟨P.analytic, P.jet, hj, P.uniform, appliedCore c.quantum (r.coordinates a)
    (P.jetLimit _ _) hg⟩

include hj hg in
theorem infinite {z : ℂ} {R : Op (r.H a)}
    (hi : Spectral.InverseAt (r.law a none).raw z R) (hc : IsCompactOperator R) :
    InfiniteLaw r a :=
  ⟨⟨_, P.entire hj hg⟩, Spectral.oscillatorCompact _ hi hc⟩

end Expansion
end QG.Cutoffs
