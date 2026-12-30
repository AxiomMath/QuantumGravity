import QG.ScalarModel.BlackHoles.Retarded

/-! Volume IV, `sp:IV:exterior:eq:Hr` and `sp:IV:exterior:proof:wave-ward`. The
characteristic singularity is removed on a whole punctured patch, using one signed world
function and the actual Abel covariance. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.Frobenius Classical
namespace QG.Canonical.PointSplit
open ScalarModel ScalarModel.BH

def Segment (g : Base) (U : Set Plane) (p q : Plane) (u : ℝ → Plane) : Prop :=
  u 0 = p ∧ u 1 = q ∧ Set.MapsTo u (Set.Icc 0 1) U ∧
    ∃ I : Set ℝ, IsOpen I ∧ Set.Icc 0 1 ⊆ I ∧
      ∀ t ∈ I, HasDerivAt u (deriv u t) t ∧
        let v := asDuo (deriv u t)
        HasDerivAt (deriv u) (asPlane fun i =>
          -∑ j, ∑ k, Γ₂ g (u t) i j k * v j * v k) t

def SignedWorld (g : Base) (U : Set Plane) (p q : Plane) (σ : ℝ) : Prop :=
  ∃ u, Segment g U p q u ∧ 2*σ = sqLength (g p) (deriv u 0) ∧
    ∀ v, Segment g U p q v → Set.EqOn v u (Set.Icc 0 1)

theorem geometric {g : Base} {U : Set Plane} {p q : Plane} {σ : ℝ}
    (h : SignedWorld g U p q σ) : world g U p q σ := by
  obtain ⟨u, ⟨a, b, sub, I, _, inside, smooth⟩, value, _⟩ := h
  exact ⟨u, a, b, fun t ht => (smooth t (inside ht)).2, sub, value⟩

def offNull (u v : Plane) := u.1 ≠ v.1 ∧ u.2 ≠ v.2

/-- The quotient fixes the value even when both null differences are tiny. -/
def signed (b : BH.Kernel) (u v : Plane) :=
  -((u.1-v.1)*(u.2-v.2)*b u v)/2

theorem offNull_ne {u v : Plane} {b : BH.Kernel} (h : offNull u v) (hb : 0 < b u v) :
    signed b u v ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr h.1) (sub_ne_zero.mpr h.2)) hb.ne')) (by norm_num)

def source (f : Plane → Plane) (Ω E : Radial) (R : BH.Kernel) (v : Plane) (a b : ℝ) :=
  Ω (a,b)^2 * E (f (a,b)) * R (a,b) v

structure Patch (g : Base) (r E : Radial) (U : Set Plane) where
  N : Set Plane
  f : Plane → Plane
  Ω : Radial
  b : BH.Kernel
  R : BH.Kernel
  op : IsOpen N
  image : IsOpen (f '' N)
  injective : Set.InjOn f N
  inside : Set.MapsTo f N U
  chart : ∀ n : ℕ, ContDiffOn ℝ n f N ∧ ContDiffOn ℝ n Ω N
  smooth : ∀ n : ℕ, ContDiffOn ℝ n (Function.uncurry b) (N ×ˢ N) ∧
    ContDiffOn ℝ n (Function.uncurry R) (N ×ˢ N)
  regular : ∀ u ∈ N, 0 < Ω u ∧ 0 < r (f u) ∧ b u u = Ω u ^ 2 ∧
    chartMetric g f u = !![0,-(Ω u)^2/2; -(Ω u)^2/2,0]
  convex : ∀ u ∈ N, ∀ v ∈ N, Set.uIcc u.1 v.1 ×ˢ Set.uIcc u.2 v.2 ⊆ N ∧
    0 < b u v ∧ SignedWorld g (f '' N) (f u) (f v) (signed b u v)
  characteristic : ∀ u ∈ N, ∀ v ∈ N,
    (∀ a ∈ Set.uIcc u.1 v.1, IntervalIntegrable (source f Ω E R v a) volume v.2 u.2) ∧
    IntervalIntegrable (fun a => ∫ y in v.2..u.2, source f Ω E R v a y) volume v.1 u.1 ∧
    R u v = 1 - (∫ a in v.1..u.1, ∫ y in v.2..u.2, source f Ω E R v a y)/4

variable {g : Base} {r E : Radial} {U : Set Plane}

def Subtracted (P : Patch g r E U) (valid : Plane → Plane → Prop) (W D : BH.Kernel) : Prop :=
  ∀ u ∈ P.N, ∀ v ∈ P.N, offNull u v →
    valid (P.f u) (P.f v) ∧
    D (P.f u) (P.f v) = W (P.f u) (P.f v) +
      P.R u v/(4*Real.pi) * Real.log (|2*signed P.b u v|/(r (P.f u)*r (P.f v)))

theorem difference {P : Patch g r E U} {V V' : Plane → Plane → Prop}
    {W D W' D' : BH.Kernel} (h : Subtracted P V W D) (h' : Subtracted P V' W' D')
    {u v : Plane} (hu : u ∈ P.N) (hv : v ∈ P.N) (away : offNull u v) :
    D' (P.f u) (P.f v) - D (P.f u) (P.f v) =
      W' (P.f u) (P.f v) - W (P.f u) (P.f v) := by
  rw [(h' u hu v hv away).2, (h u hu v hv away).2, add_sub_add_right_eq_sub]

def Remainder (g : Base) (r E : Radial) (valid : Plane → Plane → Prop)
    (W D : BH.Kernel) (U : Set Plane) : Prop :=
  (∀ n : ℕ, ContDiffOn ℝ n (Function.uncurry D) (U ×ˢ U)) ∧
  ∀ p ∈ U, ∃ P : Patch g r E U, p ∈ P.f '' P.N ∧ Subtracted P valid W D

theorem hadamard {valid : Plane → Plane → Prop} {W D : BH.Kernel}
    (h : Remainder g r E valid W D U) : BH.Hadamard g r E W D U := by
  refine ⟨h.1, ?_⟩
  intro p hp
  obtain ⟨P, contains, sub⟩ := h.2 p hp
  refine ⟨P.N, P.f, P.Ω, P.R, P.op, P.inside, contains, fun n => (P.chart n).1, ?_⟩
  intro u hu
  refine ⟨(P.regular u hu).1, (P.regular u hu).2.2.2, ?_⟩
  intro v hv
  obtain ⟨rect, _, arc⟩ := P.convex u hu v hv
  refine ⟨rect, (P.characteristic u hu v hv).2.2, _, geometric arc, ?_⟩
  intro hσ
  have away : offNull u v := by
    constructor
    · intro e
      exact hσ (by simp [signed, e])
    · intro e
      exact hσ (by simp [signed, e])
  exact (sub u hu v hv away).2

def covarianceLimit (f : ℝ → Plane → ℂ) (n : ℝ → ℝ) (p q : Plane) : Prop :=
  let density := fun ε k => Real.exp (-ε*k)*(1+2*n k)*(f k p * conj (f k q)).re
  (∀ᶠ ε in 𝓝[>] (0:ℝ), IntegrableOn (density ε) (Set.Ioi 0)) ∧
  Tendsto (fun ε => ∫ k in Set.Ioi (0:ℝ), density ε k)
    (𝓝[>] 0) (𝓝 (realCovariance f n p q))

/-- Varying a symmetric metric determines only the symmetric part. Choose the symmetric
contravariant representative before lowering. -/
def SymmetricAdjoint (A : Base) (N : Set Plane) : Prop :=
  ∀ p ∈ N, (A p).IsSymm

theorem excludesSkew {A : Base} {N : Set Plane} (h : SymmetricAdjoint A N)
    {k : ℝ} (h' : SymmetricAdjoint (fun p => A p + !![0,k; -k,0]) N)
    {p : Plane} (hp : p ∈ N) : k = 0 := by
  have hs := (h p hp).apply 0 1
  have both := (h' p hp).apply 0 1
  simp at both
  linarith

/-- Keep the entire coincidence and angular prescription on this same D. -/
def Pressure (ζ : ℝ → ℝ) (s : Null.Species) (l : ℕ)
    (g : Base) (r : Radial) (U : Set Plane) (valid : Plane → Plane → Prop)
    (W : BH.Kernel) (S : Plane → Stress) : Prop :=
  let E := potential ζ s l g r
  ∀ p ∈ U, ∃ N ∈ 𝓝 p, N ⊆ U ∧ IsOpen N ∧
    ∃ (D : BH.Kernel) (A : Base) (B : Radial),
      Remainder g r E valid W D N ∧ SymmetricAdjoint A N ∧
      jacobi ζ s l g r (fun q => D q q) N A B ∧
      (∀ j : ℕ, ContDiffOn ℝ j A N ∧ ContDiffOn ℝ j B N) ∧
      let C := (2*E p-R₂ g p/3)/(4*Real.pi)
      let h := (g p)⁻¹
      let q := h * mixed D p * h - ((BH.contraction h (mixed D p)+E p*D p p)/2) • h -
        A p - (C/4) • h
      let Y := -r p * B p/4 + E p/(8*Real.pi)
      S p = (((2*l:ℝ)+1)/(4*Real.pi*r p^2)) • (q * g p,Y)

theorem original {ζ : ℝ → ℝ} {s : Null.Species} {l : ℕ}
    {valid : Plane → Plane → Prop} {W : BH.Kernel} {S : Plane → Stress}
    (h : Pressure ζ s l g r U valid W S) : wavePressure ζ s l g r U W S := by
  intro p hp
  obtain ⟨N, hn, sub, op, D, A, B, point, _, rest⟩ := h p hp
  exact ⟨N, hn, sub, op, D, A, B, hadamard point, rest⟩

def staticLimits (d : Taper) (b : Bath) (i : Multiplet) (p q : Plane) :=
  ∀ hole : Bool, covarianceLimit (fun k => profileWave d i k hole)
    (fun k => if b = .hartle ∨ (b = .unruh ∧ hole) then thermal k else 0) p q

def StaticPressures {d : Taper} (S : Static d) : Prop :=
  ∀ b, ∃ T : Multiplet → Plane → Stress,
    (∀ i ∈ d.list, Pressure d.ζ i.1 i.2 staticMetric Prod.snd {p | 2 < p.2}
      (staticLimits d b i) (vacuumCovariance d b i) (T i)) ∧
    ∀ p : Plane, 2 < p.2 → S.radial b p.2 = ∑ i ∈ d.list, T i p

def MovingPressure {d : Taper} (S : Static d) (m : ℝ → ℝ)
    (patch : Set Plane) (Ψ : BH.Modes) (T : Plane → Stress) : Prop :=
  ∃ Y : Multiplet → Plane → Stress,
    (∀ i ∈ d.list, Pressure d.ζ i.1 i.2 (background S m) Prod.snd patch
      (covarianceLimit (Ψ i) 0) (realCovariance (Ψ i) 0) (Y i)) ∧
    ∀ p ∈ patch, T p = continued S.correction (background S m) Prod.snd p +
      ∑ i ∈ d.list, Y i p

end QG.Canonical.PointSplit
