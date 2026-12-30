import QG.Approximation.Regulators.TrialNeighborhood
import QG.Approximation.Regulators.BoxCutoff
import QG.Approximation.Regulators.Envelope

/-! Fix each count's band, gap, energy and slope before visiting it. The reference itself can vary with both shape parameters. Only continuity on each compact box is used. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {c : Constants} {A : Counts} {a b i k : ℕ}

abbrev SiteReference (c : Constants) (s : Site) :=
  Reference c.quantum (coordinates (s.g+s.s))

structure Permanent (c : Constants) where
  ref : ∀ s, SiteReference c s
  band : ∀ A : Counts, ∃ l, ∀ s, counts s = A →
    InBand c.quantum (coordinates _) l (ref s).r
  fixed : ∀ x y, counts x = counts y →
    (ref x).rate = (ref y).rate ∧ (ref x).κ = (ref y).κ ∧ (ref x).Δ = (ref y).Δ
  acts : ∀ (A : Counts) (a b) (T : CoreOp (A.g+A.s)),
    Continuous fun θ : Box a b => core c.quantum (coordinates (A.g+A.s)) (T (ref (A.box θ)).r)

namespace Permanent

variable (r : Permanent c)

def here (A : Counts) (θ : Box a b) : Reference c.quantum (coordinates (A.g+A.s)) :=
  r.ref (A.box θ)

theorem vector (A : Counts) (a b : ℕ) :
    Continuous (fun θ : Box a b => core c.quantum (coordinates (A.g+A.s)) (r.here A θ).r) :=
  r.acts A a b 1

theorem action {P : AtCounts a b A} (h : SymbolFamily P) :
    Continuous (fun θ => core c.quantum (coordinates (A.g+A.s))
      (weyl c.hbar (P θ) (r.here A θ).r)) := by
  induction h with
  | term p h =>
    simp only [map_smul,LinearMap.smul_apply]
    exact h.smul (r.acts A a b (weyl c.hbar p))
  | add _ _ ih ik =>
    simp only [map_add,LinearMap.add_apply]
    exact ih.add ik

def Valid (A : Counts) (P : AtCounts a b A) :=
  ∀ θ, (r.here A θ).Trial (weyl c.hbar (P θ))

theorem continuous_cap {P : AtCounts a b A} (h : SymbolFamily P) :
    Continuous fun θ => quadratic c.quantum (coordinates (A.g+A.s))
      (r.here A θ).r (weyl c.hbar (P θ)) :=
  Complex.continuous_re.comp ((r.vector A a b).inner (r.action h))

theorem local_trial {P : AtCounts a b A} (h : SymbolFamily P)
    (hd : ∀ y, (P y).totalDegree ≤ 2*k) (θ : Box a b) {σ : ℝ}
    (ht : (r.here A θ).StrictTrial (weyl c.hbar (P θ)) k σ) :
    ∀ᶠ η in 𝓝 θ, (r.here A η).Trial (weyl c.hbar (P η)) :=
  trial_neighborhood (hh := c.quantum) (U := coordinates (A.g+A.s)) (k := k) (r := fun y => r.here A y) h hd θ
    (fun y => (r.fixed (A.box y) (A.box θ) rfl).1)
    (fun y => (r.fixed (A.box y) (A.box θ) rfl).2.1)
    (fun y => (r.fixed (A.box y) (A.box θ) rfl).2.2)
    (r.vector A a b) (r.continuous_cap h) ht

theorem slack {P : AtCounts a b A} (h : SymbolFamily P) (hv : r.Valid A P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ θ,
      quadratic c.quantum (coordinates (A.g+A.s)) (r.here A θ).r (weyl c.hbar (P θ)) + ε ≤
        (r.here A θ).limit := by
  let f (θ) := quadratic c.quantum (coordinates (A.g+A.s)) (r.here A θ).r (weyl c.hbar (P θ))
  have h₀ : (univ : Set (Box a b)).Nonempty := ⟨(clip a 0,clip b 0),mem_univ _⟩
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn h₀ (r.continuous_cap (A := A) h).continuousOn
  refine ⟨(r.here A x).limit - f x,sub_pos.mpr (hv x).cap,fun θ => ?_⟩
  have he : (r.here A θ).limit = (r.here A x).limit := by
    obtain ⟨_,he,hg⟩ := r.fixed (A.box θ) (A.box x) rfl
    exact congrArg₂ (fun a b : ℝ => a + b/8) he hg
  change f θ + _ ≤ _
  rw [he]
  have hm : f θ ≤ f x := hx (mem_univ θ)
  linarith

end Permanent

theorem weyl_blend {n : ℕ} (hbar χ : ℝ) (P M : PhasePoly n) :
    weyl hbar (blendSymbol χ P M) = (1-χ) • weyl hbar P + χ • weyl hbar M := by
  rw [blendSymbol,map_add,map_smul,map_smul]
  apply LinearMap.ext
  intro p
  rw [LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,Complex.coe_smul,Complex.coe_smul]

end QG.Approximation
