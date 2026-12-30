import QG.ScalarModel.WordFit

/-! Exposition, `eq:amplitude`, `eq:free` and `eq:maps`. Momentum coordinates and screen
actions. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
abbrev Component := (Axis × Axis) ⊕ Unit
abbrev Fibre := Component → ℂ
abbrev Amp := Space3 → Fibre
abbrev Shell (n : ℕ) := Fin n → Space3
abbrev Spins (n : ℕ) := Fin n → Component
abbrev Sector (n : ℕ) := Shell n → Spins n → ℂ

def sc : Component := .inr ()
def tt (i j : Axis) : Component := .inl (i,j)

def Screen (k : Space3) (v : Fibre) : Prop :=
  (∀ i j, v (tt i j) = v (tt j i)) ∧ (∑ i, v (tt i i)) = 0 ∧
    ∀ j, ∑ i, k i * v (tt i j) = 0

def Amplitude (f : Amp) : Prop :=
  (∀ a, MemLp (fun k => f k a) 2 volume) ∧ ∀ᵐ k ∂volume, Screen k (f k)

def pairAmp (f g : Amp) : ℂ := ∫ k, ∑ a, conj (f k a) * g k a
def normAmp (f : Amp) : ℝ := Real.sqrt (pairAmp f f).re

def fourierSlice (v : Slice) (k : Space3) : Fibre :=
  Sum.elim (fun i => transform (v.1.val i.1 i.2) k) (fun _ => transform v.2 k)

def amplitude (hbar : ℝ) (z : Label) (k : Space3) (i : Component) : ℂ :=
  (‖k‖ * fourierSlice z.1 k i + Complex.I * fourierSlice z.2 k i) /
    Real.sqrt (2 * hbar * ‖k‖)

def dilate (L : ℝ) (f : Amp) (k : Space3) (i : Component) : ℂ :=
  (L ^ (3/2 : ℝ) : ℝ) * f (L • k) i

def freeFlight (t : ℝ) (f : Amp) (k : Space3) (i : Component) : ℂ :=
  Complex.exp (-Complex.I * (t * ‖k‖ : ℝ)) * f k i

variable {n : ℕ} {H : Hilbert} {c : Constants}

def SymmetricSector (f : Sector n) : Prop :=
  (∀ i, MemLp (fun k => f k i) 2 volume) ∧
  (∀ σ : Equiv.Perm (Fin n), ∀ᵐ k ∂volume, ∀ i, f (k ∘ σ) (i ∘ σ) = f k i) ∧
  ∀ᵐ k ∂volume, ∀ i j, Screen (k j) fun a => f k (Function.update i j a)

def sectorInner (f g : Sector n) : ℂ := ∫ k, ∑ i, conj (f k i) * g k i

def freeTotal (hbar : ℝ) (k : Shell n) : Four := ∑ j, hbar • (‖k j‖, k j)

def nullVec (k : Space3) : Four := (‖k‖, k)

def minkowski (x y : Four) : ℝ := -x.1 * y.1 + ⟪x.2,y.2⟫_ℝ

structure Lorentz where
  L : Four ≃ₗ[ℝ] Four
  metric : ∀ x y, minkowski (L x) (L y) = minkowski x y
  proper : LinearMap.det L.toLinearMap = 1
  future : 0 < (L (1, 0)).1

/-- Project first to the incoming screen, transport in the null quotient
and choose the outgoing spatial representative. -/
def screenMap (A : Lorentz) (k : Space3) (j : Axis) : Space3 :=
  let v := axis j - (k j / ‖k‖ ^ 2) • k
  let y := A.L (0, v)
  let p := A.L (nullVec k)
  y.2 - (y.1 / p.1) • p.2

def transformAmp (A : Lorentz) (f : Amp) (k : Space3) (a : Component) : ℂ :=
  let k' := (A.L.symm (nullVec k)).2
  let M := screenMap A k'
  Real.sqrt (‖k'‖ / ‖k‖) * match a with
  | .inr _ => f k' sc
  | .inl (i,j) => ∑ r, ∑ s, (M r i * M s j : ℝ) * f k' (tt r s)

def exponentialSector (f : Amp) (n : ℕ) (k : Shell n) (a : Spins n) : ℂ :=
  (∏ i, f (k i) (a i)) / Real.sqrt n.factorial

/-- All occupations. The normalization on each symmetric sector has no
factorial weight. Equalities of sections use Lebesgue almost everywhere. -/
structure Fock (H : Hilbert) (hbar : ℝ) where
  wave : ∀ n, H.E → Sector n
  valid : ∀ n v, SymmetricSector (wave n v)
  inner : ∀ v w, HasSum (fun n => sectorInner (wave n v) (wave n w)) ⟪v,w⟫_ℂ
  full : ∀ f : ∀ n, Sector n, (∀ n, SymmetricSector (f n)) →
    Summable (fun n => (sectorInner (f n) (f n)).re) →
    ∃ v, ∀ n, wave n v =ᵐ[volume] f n
  expVec : Amp → H.E
  exponential : ∀ f, Amplitude f → ∀ n, wave n (expVec f) =ᵐ[volume] exponentialSector f n
  total : Dense (Submodule.span ℂ (expVec '' {f | Amplitude f}) : Set H.E)
  D : Amp → Unitary H H
  ordinary : ∀ f g, Amplitude f → Amplitude g →
    D f (expVec g) = Complex.exp (-pairAmp f f / 2 - pairAmp f g) • expVec (f + g)
  charge : Spectral H Four
  number : Spectrum H
  energy : Spectrum H
  particles : ∀ B, MeasurableSet B → ∀ n v, ∀ᵐ k ∂volume,
    wave n (charge.P B v) k = if freeTotal hbar k ∈ B then wave n v k else 0
  count : ∀ B, MeasurableSet B → ∀ n v, ∀ᵐ k ∂volume,
    wave n (number.P B v) k = if (n : ℝ) ∈ B then wave n v k else 0
  totalEnergy : ∀ B, MeasurableSet B → energy.P B = charge.P (Prod.fst ⁻¹' B)
  boost : Lorentz → Unitary H H
  helicity : ∀ A f, Amplitude f → boost A (expVec f) = expVec (transformAmp A f)
  scaling : ℝ → Unitary H H
  scalingLaw : ∀ L, 0 < L → ∀ f, Amplitude f → scaling L (expVec f) = expVec (dilate L f)

variable {hbar : ℝ}

def Fock.o (F : Fock H hbar) := F.expVec 0

def Fock.free (F : Fock H hbar) (t : ℝ) := F.energy.bounded (forward hbar t)

def signAmp (f : Amp) (k : Space3) (i : Component) : ℂ :=
  if i = sc then -f k i else f k i

def realMate (f : Amp) (k : Space3) (a : Component) : ℂ := conj (f (-k) a)

structure Symmetries (F : Fock H hbar) where
  sign : Unitary H H
  mate : H.E → H.E
  onSign : ∀ f, Amplitude f → sign (F.expVec f) = F.expVec (signAmp f)
  onMate : ∀ f, Amplitude f → mate (F.expVec f) = F.expVec (realMate f)
  involutive : Function.Involutive mate
  anti : ∀ v w, ⟪mate v, mate w⟫_ℂ = conj ⟪v,w⟫_ℂ

def Symmetries.equivariant {F : Fock H hbar} (s : Symmetries F) (U : Unitary H H) : Prop :=
  U F.o = F.o ∧ (∀ v, U (s.sign v) = s.sign (U v)) ∧
    (∀ v, U (s.mate v) = s.mate (U v)) ∧
    (∀ x v, U (F.charge.bounded (character hbar (0,x)) v) =
      F.charge.bounded (character hbar (0,x)) (U v)) ∧
    ∀ A : Lorentz, A.L (1,0) = (1,0) → ∀ v, U (F.boost A v) = F.boost A (U v)

def Transported {X : Type} [MeasurableSpace X] (A B : Spectral H X) (U : Unitary H H) : Prop :=
  ∀ s, MeasurableSet s → ∀ v, U (A.P s v) = B.P s (U v)

def GraphControl (A : Spectrum H) (U : Unitary H H) : Prop :=
  ∀ p : ℝ, 0 ≤ p → ∃ q C : ℝ, 0 ≤ q ∧ 0 < C ∧
    ∀ v : (A.power q).domain, A.graphBound p (U v) (C * ‖A.power q v‖)

end QG.ScalarModel
