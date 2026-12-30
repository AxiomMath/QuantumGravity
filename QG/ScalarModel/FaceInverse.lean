import QG.ScalarModel.NullFace

/-! Volume III · Real inverse on the source quotient, angular access and comparison on the
commuting promise. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
namespace Null
variable {c : Constants} {x : Realized c} {e : Background x}
variable {b : ℝ} {z : Label} {D : Diamond e b z}

def completeIn (D : Diamond e b z) (J : Source) :=
  CompleteSource D.g D.field D.slab J ∧ locus J ⊆ D.domain

def sourceZero (D : Diamond e b z) (J : Source) :=
  ∃ v : Source, MetricSource v.1 ∧ HasCompactSupport v.2 ∧
    (∀ n : ℕ, ContDiff ℝ n v.2) ∧ locus v ⊆ D.domain ∧
    ∀ p ∈ D.domain,
      HasDerivAt (fun t : ℝ => fieldEq c (D.g + t • v.1) (D.field + t • v.2) p)
        (J.1 p,J.2 p) 0

def initialDual (D : Diamond e b z) (J : Source) (f : Amp) :=
  ∀ v : Label, let t := fun a : ℝ => e.flow (energyData c (z + a • v))
               let h := fun p => deriv (fun a => metricPath c e.lift (t a) p) 0
               let φ := fun p => deriv (fun a => scalarPath (t a) p) 0
               sourcePair D.g J (h,φ) = 2*c.hbar*(pairAmp (amplitude c.hbar v) f).im

structure Inverse (H : Harmonics) (D : Diamond e b z) (positive : Bool) (C : ℝ) where
  strict : Strict D C positive
  read : Source → Profile
  f : Profile → Amp
  trace : ∀ J, completeIn D J → energyDomain positive D.B (read J) ∧
    (∃ R A, Green c D.g D.field D.slab J R true ∧ Green c D.g D.field D.slab J A false ∧
      NullData D H positive (A-R) (read J)) ∧ initialDual D J (f (read J))
  kernel : ∀ J, completeIn D J → (halfSq (read J) = 0 ↔ sourceZero D J)
  dense : ∀ F, energyDomain positive D.B F → ∀ ε > (0:ℝ),
    ∃ J, completeIn D J ∧ energyForm positive D.B (read J-F) < ENNReal.ofReal ε
  realLinear : ∀ F G, completed D.B F → completed D.B G → ∀ a : ℝ,
    f (a • F + G) =ᵐ[volume] a • f F + f G
  norm : ∀ F, completed D.B F → Amplitude (f F) ∧
    halfNorm F / C ≤ normAmp (f F) ∧ normAmp (f F) ≤ C*halfNorm F
  energy : ∀ F, energyDomain positive D.B F →
    let h := weightedAmp (f F) (fun k => Real.sqrt (b*‖k‖))
    let d := b*(energyForm positive D.B F).toReal
    Amplitude h ∧ d/C ≤ normAmp h ^ 2 ∧ normAmp h ^ 2 ≤ C*d
  form : ∀ F G, energyDomain positive D.B F → energyDomain positive D.B G →
    2*c.hbar*(pairAmp (f F) (f G)).im = c.hbar*faceSigma D.B F G

structure Disk where
  center : Space3
  unit : ‖center‖ = 1
  radius : ℝ
  small : radius ∈ Set.Ioo (0:ℝ) 2

def Disk.region (O : Disk) := Metric.ball O.center O.radius

def supportedPotential (I : Set ℝ) (O : Disk) (a : Species → Function4) : Prop :=
  ∀ i, (∀ m : ℕ, ContDiff ℝ m (a i)) ∧ HasCompactSupport (a i) ∧
    tsupport (a i) ⊆ I ×ˢ O.region

def angularRead (H : Harmonics) (D : Diamond e b z) (a : Species → Function4) : Profile :=
  fun j t =>
    let r := Function.invFunOn D.affine (Set.Icc 0 D.rim) t
    let n := angular j
    let d := n*(n-2)
    let p := d^2 * (polarM D n r).det^2
    if j.degree < 2 then 0 else
      readScalar H j (fun v => a j.type (t,v)) *
        match j.type with
        | .odd => Real.sqrt d
        | .polar => polarA c n * p
        | .scalar => p

def patch (H : Harmonics) (D : Diamond e b z) (I : Set ℝ) (O : Disk) : Set Profile :=
  {F | completed D.B F ∧ ∀ ε > (0:ℝ), ∃ a,
    supportedPotential I O a ∧ halfSq (angularRead H D a - F) < ENNReal.ofReal ε}

variable {H : Harmonics} {positive : Bool} {C : ℝ}
variable (w : Field x) (J : Inverse H D positive C)

def entrance (w : Field x) (z : Label) (L : ℝ) : Unitary x.H x.H :=
  ((x.F.scaling L).trans x.J).trans (w.W (L • dilate L (amplitude c.hbar z)))

def native (L : ℝ) (F : Profile) :=
  comoving x L (pullOp x.J (unitaryOp (w.W (dilate L (J.f F)))))

def observed (S : History → Tangent) (L t : ℝ) (F : Profile) :=
  unitaryOp (w.W (dilate L ((S [(z,t)]).direct (J.f F))))

def nativeAlgebra (L : ℝ) (A : Set Profile) : Algebra x.H := generated (native w J L '' A)
def whole (L : ℝ) := nativeAlgebra w J L {F | completed D.B F}
def atMark (S : History → Tangent) (L t : ℝ) (A : Set Profile) : Algebra x.H :=
  generated (observed w J S L t '' A)

def Promise (L W : ℝ) : Set (State x.H) :=
  {ρ | MeanBound ρ x.F.energy (c.hbar*W/b) ∧
    ∀ A ∈ commutant (whole w J L), ρ.read A = ev x.o A}

def realClosed (B : ℝ) (A : Set Profile) : Prop :=
  (∀ F ∈ A, completed B F) ∧ 0 ∈ A ∧ (∀ F ∈ A, ∀ G ∈ A, ∀ a : ℝ, a • F + G ∈ A) ∧
  ∀ F, completed B F → (∀ ε > (0:ℝ), ∃ G ∈ A, halfSq (F-G) < ENNReal.ofReal ε) → F ∈ A

/-- The channel in each direction is chosen before the finite instrument.
Testing all output maps includes quantum, classical and flagged outputs. -/
def Simulates (M N : Algebra x.H) (P : Set (State x.H)) (U V : Pull x.H x.H) (δ : ℝ) :=
  ∃ Φ : Channel x.H x.H, (∀ A ∈ N, Φ.pull A ∈ M) ∧
    ∀ K (D : Channel x.H K), Accessible N D.pull →
      ErrorLE (U ∘ Φ.pull ∘ D.pull) (V ∘ D.pull) δ P

def Equivalence (S : History → Tangent) :=
  ∀ A, realClosed D.B A → ∀ W > (0:ℝ), ∀ K, IsCompact K → K ⊆ D.slab →
    ∃ B > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ L in atTop, ∀ t ∈ K,
      let U := waitMap x (L*t)
      let Φ := pullOp (entrance w z L) ∘ U
      let M := nativeAlgebra w J L A
      let N := atMark w J S L t A
      let P := Promise w J L W
      Simulates M N P (identityOp x.H) Φ ε ∧ Simulates N M P Φ (identityOp x.H) ε ∧
      (∀ ρ ∈ P, ∃ σ, Reduced Φ ρ σ ∧ MeanBound σ x.D.energy (B*(L+c.hbar*W/(L*b)))) ∧
      (positive → ∃ σ, VacuumRestriction x Φ σ ∧ L/B ≤ stateMean σ x.D.energy)

def PatchCommutation (S : History → Tangent) :=
  ∀ I : Set ℝ, IsOpen I → closure I ⊆ Set.Ioo 0 D.B → ∀ O O' : Disk,
    Disjoint O.region O'.region → ∀ t ∈ D.slab, ∀ L > 0,
    commutes (atMark w J S L t (patch H D I O)) (atMark w J S L t (patch H D I O'))

def movingRadius (g : Metric4) (R : ℝ → ℝ → ℝ) (p : ℝ → ℝ → ℝ)
    (t r : ℝ) : Prop :=
  R 0 r = r ∧ ∀ s ∈ Set.uIcc 0 t,
    let h := g (s,R s r • axis 2)
    let v := lapseOf h / Real.sqrt (spatialBlock h 2 2)
    HasDerivWithinAt (fun u => R u r) ((if t < 0 then -v else v) - shiftOf h 2)
      (Set.uIcc 0 t) s ∧ p s r * deriv (R s) r = p 0 r

end Null
end QG.ScalarModel
