import QG.ScalarModel.FaceInverse

/-! The background is regular at both tips. The observer gauge has a smooth polar
expansion, with a first jet bounded in a regular frame. Its directional limits need not be
Cartesian jets. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology Matrix.Norms.Frobenius
namespace QG.Canonical.Null
open ScalarModel ScalarModel.Null

def rimSphere (b : ℝ) : Set Four := {p | p.1 = 0 ∧ ‖p.2‖ = b}

def nullBoundary (g : Metric4) (I : Set ℝ) (p q : Four) :=
  Reaches g I p q ∧ q ∈ frontier {z | Reaches g I p z} ∧
    p ∈ frontier {z | Reaches g I z q}

/-- A spacetime neighbourhood common to the compact prior, with causal
convexity tested in the corresponding background. -/
def regularCollar (g : Metric4) (I : Set ℝ) (U : Set Four) : Prop :=
  U ⊆ Prod.fst ⁻¹' I ∧
    ∀ p ∈ U, ∀ q ∈ U, ∀ z, Reaches g I p z → Reaches g I z q → z ∈ U

structure UpperCone (g : Metric4) (I : Set ℝ) (b past future rim : ℝ)
    (q : QuotientPoint → QuotientPoint) (k V φ : QuotientPoint → ℝ)
    (patch : Set QuotientPoint) : Prop where
  centre : ∀ t ∈ Set.Icc past future, metricPair (g (t,0)) (1,0) (1,0) < 0
  arrivals : ∀ p ∈ rimSphere b, nullBoundary g I (past,0) p ∧ nullBoundary g I p (future,0)
  face : ∀ r ∈ Set.Ioc 0 rim, ∀ n : Space3, ‖n‖ = 1 →
    nullBoundary g I (radialMap q (0,r) n) (future,0)
  oriented : ∀ a ∈ patch, (q a).1 ∈ I ∧ 0 < (q a).2 ∧
    deriv (fun r => (q (a.1,r)).1) a.2 < 0
  injective : Set.InjOn q patch
  vertex : ∃ δ > (0:ℝ),
    Set.Ioo (-δ) δ ×ˢ Set.Ioo 0 δ ⊆ patch ∧
    (∀ m : ℕ, let U := Set.Ioo (-δ) δ ×ˢ Set.Ioo (-δ) δ
              ContDiffOn ℝ m q U ∧ ContDiffOn ℝ m k U ∧
              ContDiffOn ℝ m V U ∧ ContDiffOn ℝ m φ U) ∧
    ∀ u ∈ Set.Ioo (-δ) δ,
      let p := radialMap q (u,0) 0
      let v := deriv (fun s => radialMap q (s,0) 0) u
      (q (u,0)).2 = 0 ∧ p.1 ∈ I ∧ v.1 < 0 ∧ metricPair (g p) v v = -1 ∧
        k (u,0) = 1 ∧ V (u,0) = 0

/-- A smooth extension in (u,r,n), on the blown-up vertex sphere.
Agreement is required only on physical directions and positive radii. -/
def polarLimit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (δ : ℝ) (f : QuotientPoint → Space3 → E) : Prop :=
  ∃ F : QuotientPoint × Space3 → E,
    (∀ n : Space3, ‖n‖ = 1 → ∀ u ∈ Set.Ioo (-δ) δ, ∀ m : ℕ,
      ContDiffAt ℝ m F ((u,0),n)) ∧
    ∀ a ∈ Set.Ioo (-δ) δ ×ˢ Set.Ioo 0 δ, ∀ n : Space3, ‖n‖ = 1 → F (a,n) = f a n

def polarGauge (q : QuotientPoint → QuotientPoint) (patch : Set QuotientPoint)
    (ξ : Four → Four) (v : Source) : Prop :=
  (∀ a ∈ patch, ∀ n : Space3, ‖n‖ = 1 → ∀ m : ℕ, ContDiffAt ℝ m ξ (radialMap q a n)) ∧
  ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∃ shift : ℝ → Four,
    Set.Ioo (-δ) δ ×ˢ Set.Ioo 0 δ ⊆ patch ∧
    (∀ j : ℕ, ContDiffOn ℝ j shift (Set.Ioo (-δ) δ)) ∧
    polarLimit δ (fun a n => a.2⁻¹ • (ξ (radialMap q a n) - shift a.1)) ∧
    polarLimit δ (fun a n => v.1 (radialMap q a n)) ∧
    polarLimit δ (fun a n => v.2 (radialMap q a n)) ∧
    (∀ i j : Axis, polarLimit δ (fun a n =>
      metricPair (v.1 (radialMap q a n)) (polarFrame q a n 0 (axis i))
        (polarFrame q a n 0 (axis j)) / a.2^4)) ∧
    ∀ a ∈ Set.Ioo (-δ) δ ×ˢ Set.Ioo 0 δ, ∀ n : Space3, ‖n‖ = 1 →
      let p := radialMap q a n
      ‖ξ p - shift a.1‖ ≤ C*a.2 ∧ ‖fderiv ℝ ξ p‖ ≤ C

/-- Only a zero master trace needs a smooth Cartesian pure gauge on the
open diamond. Subtract the extended Killing field on the rim collar. -/
def pureGauge (g : Metric4) (φ : Function4) (D : Set Four) (b : ℝ) (h : Source) : Prop :=
  ∃ ξ : Four → Four, (∀ m : ℕ, ContDiffOn ℝ m ξ D) ∧
    (∃ U : Set Four, IsOpen U ∧ rimSphere b ⊆ U ∧ Set.EqOn ξ 0 (D ∩ U)) ∧
    ∀ p ∈ D, h.1 p = lie g ξ p ∧ h.2 p = fderiv ℝ φ p (ξ p)

end QG.Canonical.Null
