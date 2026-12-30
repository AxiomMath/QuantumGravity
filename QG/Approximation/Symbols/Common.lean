import QG.Approximation.Symbols.Weighted
import QG.Geometry.Hamiltonian.Compatible
import QG.Geometry.Constraints.Planes

/-! Weighted axes are fixed before the series. Instantiate a plan with the solved plane bounds. The pre-wall Taylor values agree even for incomparable counts. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel Construction QG.Geometry

structure WeightedAxes where
  direction : Direction
  modes : Modes
  split : SplitOrtho modes
  bound : direction.action.EighthMomentBound modes split

namespace WeightedAxes

theorem exists_for (D : Direction) : ∃ P : WeightedAxes, P.direction = D := by
  obtain ⟨m,h,hb⟩ := weighted_axes D
  exact ⟨⟨D,m,h,hb⟩,rfl⟩

theorem exists_perturbed (D : Direction) {m b : Modes} (hm : Localized m)
    (hg : Perturbation tensorSlot m.tensor b.tensor)
    (hs : Perturbation scalarSlot m.scalar b.scalar) :
    ∃ P : WeightedAxes, P.direction = D ∧ ∀ g s, P.modes.span g s = b.span g s := by
  obtain ⟨p,hp,he⟩ := normalizeModes b
  exact ⟨⟨D,p,hp,D.weighted_projection p hp (perturbation_bound hm hg hs hp he)⟩,rfl,he⟩

variable (P : WeightedAxes) {c : Constants}

def basis (a : Site) := P.direction.action.atSite P.modes P.split a

def plan (C : Chart c) (b : Series) (H : ∀ a, PlaneBounds C (liftLinear (P.basis a))) :
    Plan c :=
  P.direction.action.plan P.modes P.split C b P.bound (fun a => analytic_data (H a) b)

def frame (g s : ℕ) (t : Parameter × Parameter) :=
  P.direction.action.basis P.modes P.split g s t

theorem common_labels {g s g₁ s₁ g₂ s₂ : ℕ} (t : Parameter × Parameter)
    (hg₁ : g ≤ g₁) (hs₁ : s ≤ s₁) (hg₂ : g ≤ g₂) (hs₂ : s ≤ s₂)
    (x : Variable (g+s) → ℂ) :
    ∃ (y : Variable (g₁+s₁) → ℂ) (z : Variable (g₂+s₂) → ℂ),
      part (P.frame g s t) Complex.re x = part (P.frame g₁ s₁ t) Complex.re y ∧
      part (P.frame g s t) Complex.im x = part (P.frame g₁ s₁ t) Complex.im y ∧
      part (P.frame g₁ s₁ t) Complex.re y = part (P.frame g₂ s₂ t) Complex.re z ∧
      part (P.frame g₁ s₁ t) Complex.im y = part (P.frame g₂ s₂ t) Complex.im z ∧
      ∀ {c : Constants} {C : Chart c} {b : Series} {d : ℕ}
        {p : SymbolPoly (g₁+s₁)} {q : SymbolPoly (g₂+s₂)},
        Jet C b (P.frame g₁ s₁ t) d p → Jet C b (P.frame g₂ s₂ t) d q →
        polynomialValue p y = polynomialValue q z := by
  obtain ⟨y,hy,hy',_⟩ := jets_extend (B := P.frame g s t) (B' := P.frame g₁ s₁ t)
    (modes_mono _ hg₁ hs₁) x
  obtain ⟨z,hz,hz',_⟩ := jets_extend (B := P.frame g s t) (B' := P.frame g₂ s₂ t)
    (modes_mono _ hg₂ hs₂) x
  have hr := hy.symm.trans hz
  have hi := hy'.symm.trans hz'
  exact ⟨y,z,hy,hy',hr,hi,fun hp hq => jet_restrict hp hq hr hi⟩

end WeightedAxes
end QG.Approximation
